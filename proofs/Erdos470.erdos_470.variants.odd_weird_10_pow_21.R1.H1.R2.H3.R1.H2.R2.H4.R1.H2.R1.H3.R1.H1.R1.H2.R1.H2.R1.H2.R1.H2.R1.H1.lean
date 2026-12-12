import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Since 7/6 bounds the abundancy index of any power of 7, the five primes
31,37,41,43,47 give an upper bound proving p < 31 for the first free prime.
At 3^9·7·p lift coverage with margin 46 through p, then 7, using residues
from 1,3,9 for the latter. There are 181 pairs (a,b) that can meet the
size bound and require checking the four remaining lifts and the ten small
exceptional excesses.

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
  | u, s, _, [] => s = 2 * (19683 * u) + D ∧ 19683 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (19683 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (19683 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (19683 * (u * T)) + D ∧ 19683 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (19683 * (u * q ^ e * T)) + D := hW
        _ = 2 * (19683 * (u * (q ^ e * T))) + D := by ring
    · calc 19683 * (u * (q ^ e * T)) = 19683 * (u * q ^ e * T) := by ring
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
    2 * (19683 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 19683 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (19683 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (19683 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (19683 * u) * (q - 1) ^ ys.length)
          = 2 * (19683 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 19683 * u * q ^ ys.length ≤ 19683 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 19683 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (19683 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (19683 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (19683 * (u * T)) := by
    rw [show 2 * (19683 * (u * T)) = 2 * (19683 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (19683 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (19683 * u))) 0) && Nat.blt s (2 * (19683 * u))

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
  let m := 19683 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (19683 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (19683 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (19683 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (19683 * u)) ∣ D)
    (hlt : s < 2 * (19683 * u)) : okB u s = true := by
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
    have heq' : s * sigmaPE q e = 2 * (19683 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 19683 * u * q ^ e < NB := by
      calc 19683 * u * q ^ e = 19683 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (19683 * u) - s) - 1) / (2 * (19683 * u) - s)) = true then
        (s - D + (2 * (19683 * u) - s) - 1) / (2 * (19683 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (19683 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (19683 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 19683 * (u * q ^ j * T) := by
          have hp : 0 < 19683 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 19683 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 19683 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 19683 * u * q ^ j * q ^ k' ≤ 19683 * (u * q ^ e * T) := by
        calc 19683 * u * q ^ j * q ^ k' ≤ 19683 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 19683 * (u * q ^ e * T) := by ring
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


private lemma sig137781 : ∑ d ∈ Nat.divisors 137781, d = 236192 := by
  rw [show (137781 : ℕ) = 3 ^ 9 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 137781 % d = 0 ∧ d < 137781) {N : ℕ}
    (hN : 137781 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (137781 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 137781 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sub137781 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 137781) : R ⊆ Nat.divisors 137781 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [780759, 334611, 260253, 137781, 111537, 86751, 45927, 37179, 28917, 19683, 15309, 12393, 9639, 6561, 5103, 4131, 3213, 2187, 1701, 1377, 1071, 729, 567, 459, 357, 243, 189, 153, 119, 81, 63, 51, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (2342277 % d) 0 && Nat.blt d 2342277) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 1909133 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 1909133 → ∃ T ⊆ (2342277 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (2342277 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (2342277 : ℕ).properDivisors, d = 1909179 := by
  have h := propsum (N := 137781 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig137781,
    show sigmaPE 17 1 = 18 by rfl, show 137781 * 17 ^ 1 = 2342277 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 236192 * 18 = 1909179 + 2342277))

private lemma cov_base17 : Cov 2342277 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 137781, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub137781 (by decide), by decide⟩
  · exact ⟨{1}, sub137781 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub137781 (by decide), by decide⟩
  · exact ⟨{3}, sub137781 (by decide), by decide⟩
  · exact ⟨{21}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub137781 (by decide), by decide⟩
  · exact ⟨{27, 81}, sub137781 (by decide), by decide⟩
  · exact ⟨{7}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub137781 (by decide), by decide⟩
  · exact ⟨{9}, sub137781 (by decide), by decide⟩
  · exact ⟨{27}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub137781 (by decide), by decide⟩
  · exact ⟨{63}, sub137781 (by decide), by decide⟩
  · exact ⟨{81}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub137781 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub137781 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub137781 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (137781 * 17 ^ (k + 1))
  | 0 => by
    rw [show 137781 * 17 ^ (0 + 1) = 2342277 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 2342277) (N := 137781 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig137781]
      omega

private def baseL19 : List ℕ := [872613, 373977, 290871, 137781, 124659, 96957, 45927, 41553, 32319, 19683, 15309, 13851, 10773, 6561, 5103, 4617, 3591, 2187, 1701, 1539, 1197, 729, 567, 513, 399, 243, 189, 171, 133, 81, 63, 57, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (2617839 % d) 0 && Nat.blt d 2617839) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 2105955 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 2105955 → ∃ T ⊆ (2617839 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (2617839 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (2617839 : ℕ).properDivisors, d = 2106001 := by
  have h := propsum (N := 137781 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig137781,
    show sigmaPE 19 1 = 20 by rfl, show 137781 * 19 ^ 1 = 2617839 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 236192 * 20 = 2106001 + 2617839))

private lemma cov_base19 : Cov 2617839 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 137781, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub137781 (by decide), by decide⟩
  · exact ⟨{1}, sub137781 (by decide), by decide⟩
  · exact ⟨{21}, sub137781 (by decide), by decide⟩
  · exact ⟨{3}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub137781 (by decide), by decide⟩
  · exact ⟨{81}, sub137781 (by decide), by decide⟩
  · exact ⟨{63}, sub137781 (by decide), by decide⟩
  · exact ⟨{7}, sub137781 (by decide), by decide⟩
  · exact ⟨{27}, sub137781 (by decide), by decide⟩
  · exact ⟨{9}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub137781 (by decide), by decide⟩
  · exact ⟨{3, 27}, sub137781 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub137781 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub137781 (by decide), by decide⟩
  · exact ⟨{9, 81}, sub137781 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub137781 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub137781 (by decide), by decide⟩
  · exact ⟨{9, 27}, sub137781 (by decide), by decide⟩
  · exact ⟨{189}, sub137781 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (137781 * 19 ^ (k + 1))
  | 0 => by
    rw [show 137781 * 19 ^ (0 + 1) = 2617839 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 2617839) (N := 137781 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig137781]
      omega

private def baseL23 : List ℕ := [1056321, 452709, 352107, 150903, 137781, 117369, 50301, 45927, 39123, 19683, 16767, 15309, 13041, 6561, 5589, 5103, 4347, 2187, 1863, 1701, 1449, 729, 621, 567, 483, 243, 207, 189, 161, 81, 69, 63, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (3168963 % d) 0 && Nat.blt d 3168963) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 2499599 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 2499599 → ∃ T ⊆ (3168963 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (3168963 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (3168963 : ℕ).properDivisors, d = 2499645 := by
  have h := propsum (N := 137781 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig137781,
    show sigmaPE 23 1 = 24 by rfl, show 137781 * 23 ^ 1 = 3168963 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 236192 * 24 = 2499645 + 3168963))

private lemma cov_base23 : Cov 3168963 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 137781, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub137781 (by decide), by decide⟩
  · exact ⟨{1}, sub137781 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub137781 (by decide), by decide⟩
  · exact ⟨{3}, sub137781 (by decide), by decide⟩
  · exact ⟨{27}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 189}, sub137781 (by decide), by decide⟩
  · exact ⟨{7}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub137781 (by decide), by decide⟩
  · exact ⟨{9}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub137781 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub137781 (by decide), by decide⟩
  · exact ⟨{81}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub137781 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub137781 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub137781 (by decide), by decide⟩
  · exact ⟨{63}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub137781 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub137781 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub137781 (by decide), by decide⟩
  · exact ⟨{21}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub137781 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (137781 * 23 ^ (k + 1))
  | 0 => by
    rw [show 137781 * 23 ^ (0 + 1) = 3168963 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 3168963) (N := 137781 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig137781]
      omega

private def baseL29 : List ℕ := [1331883, 570807, 443961, 190269, 147987, 137781, 63423, 49329, 45927, 21141, 19683, 16443, 15309, 7047, 6561, 5481, 5103, 2349, 2187, 1827, 1701, 783, 729, 609, 567, 261, 243, 203, 189, 87, 81, 63, 29, 27, 21, 9, 7, 3, 1]

private def baseChk29 : Bool :=
  nodupBool baseL29 && baseL29.all (fun d => Nat.beq (3995649 % d) 0 && Nat.blt d 3995649) &&
    (subsetSumIvs baseL29).any (fun iv => Nat.ble iv.1 46 && Nat.ble 3090065 iv.2)

private theorem baseChk_ok29 : baseChk29 = true := by decide +kernel

private lemma base_facts29 :
    ∀ t, 46 ≤ t → t ≤ 3090065 → ∃ T ⊆ (3995649 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok29
  simp only [baseChk29, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL29 (nodup_of_nodupBool h1)
  have hsub : baseL29.toFinset ⊆ (3995649 : ℕ).properDivisors := by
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

private lemma base_sum29 : ∑ d ∈ (3995649 : ℕ).properDivisors, d = 3090111 := by
  have h := propsum (N := 137781 * 29 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig137781,
    show sigmaPE 29 1 = 30 by rfl, show 137781 * 29 ^ 1 = 3995649 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 236192 * 30 = 3090111 + 3995649))

private lemma cov_base29 : Cov 3995649 := by
  intro t h1 h2
  rw [base_sum29] at h2
  exact base_facts29 t h1 (by omega)

private lemma res29 : ∀ c, c < 29 →
    ∃ R ⊆ Nat.divisors 137781, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 29 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub137781 (by decide), by decide⟩
  · exact ⟨{1}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 3, 27}, sub137781 (by decide), by decide⟩
  · exact ⟨{3}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub137781 (by decide), by decide⟩
  · exact ⟨{63}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub137781 (by decide), by decide⟩
  · exact ⟨{7}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub137781 (by decide), by decide⟩
  · exact ⟨{9}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 3, 7}, sub137781 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 3, 9}, sub137781 (by decide), by decide⟩
  · exact ⟨{9, 63}, sub137781 (by decide), by decide⟩
  · exact ⟨{21, 81}, sub137781 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 7, 9}, sub137781 (by decide), by decide⟩
  · exact ⟨{3, 189}, sub137781 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 21, 27}, sub137781 (by decide), by decide⟩
  · exact ⟨{21}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub137781 (by decide), by decide⟩
  · exact ⟨{81}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 3, 21}, sub137781 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub137781 (by decide), by decide⟩
  · exact ⟨{27}, sub137781 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub137781 (by decide), by decide⟩

private lemma cov29 : ∀ k, Cov (137781 * 29 ^ (k + 1))
  | 0 => by
    rw [show 137781 * 29 ^ (0 + 1) = 3995649 by decide]
    exact cov_base29
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov29 k) res29 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts29 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨29^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 3995649) (N := 137781 * 29 ^ (k+1)) ⟨29 ^ k, by ring⟩ (by positivity)
      rw [base_sum29] at h
      rw [sig137781]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (5865534 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 5865534 * x * x ≤ 5865534 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (19683 * (u * q ^ e)) < s * sigmaPE q e ∧ 19683 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (19683 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 19683 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (19683 * (u * T)) < s * W ∧ 19683 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (19683 * (u * (q ^ e * T))) = 2 * (19683 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 19683 * (u * (q ^ e * T)) = 19683 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 34595 * u ≤ s) : 34595 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 34595 * (u * q ^ e) = (34595 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 34595 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 5865534 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 298 * u ≤ q := by omega
      have h1 : 5865534 * u * u ≤ 19683 * (u * T) := by
        calc 5865534 * u * u = 19683 * u * (298 * u) := by ring
          _ ≤ 19683 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 19683 * (u * T) := by ring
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
    have e1 : 2 * (19683 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (19683 * u) * (t - 1) ^ ys.length * T
          = 2 * (19683 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 19683 * u * t ^ ys.length ≤ 19683 * u * T := Nat.mul_le_mul_left _ htT
      _ = 19683 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 19683 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    19683 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 19683 * u - 46) / 50 < q := by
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
      (if Nat.blt (s * se) (2 * (19683 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 34595 * u ≤ s)
    (hnext : ∀ u' s', 34595 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (19683 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 34595 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  34595 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 34595 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 34595 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 19683 * u)
    (hs : ∑ d ∈ (19683 * u).divisors, d = s) :
    ∑ d ∈ (19683 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 19683 * (u * q ^ e) = 19683 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 19683 * u) : ¬ q ∣ 19683 * (u * p ^ k) := by
  rw [show 19683 * (u * p ^ k) = 19683 * u * p ^ k by ring]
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
    (hlo19 : 19 ≤ lo) (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (19683 * u0).divisors, d = S0)
    (hcov0 : Cov (19683 * u0)) (h137781 : 137781 ∣ 19683 * u0)
    (nd0 : ∀ q, q.Prime → lo ≤ q → ¬ q ∣ 19683 * u0)
    (hroot : Good 4 u0 S0 lo NB) (hlift : LG 4 u0 S0 lo)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : lo ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 19683 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 19683 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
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
  have hdvd1 : 19683 * u0 ∣ 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 19683 * u0 ∈ (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      19683 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 19683 * (u0 * q1 ^ e1) ∈
      (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      19683 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 19683 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      19683 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 19683 * u0) (by omega)
  have hP1 := propsum (N := 19683 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 19683 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h137781 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 lo [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 19683 * u := fun u => ⟨6561 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (19683 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 19683 * u0 * q1 ^ e1 = 19683 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (19683 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 19683 * (u0 * q1 ^ e1) * q2 ^ e2 = 19683 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (19683 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 19683 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs




/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 632720501 24876204376320 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 632720501 24876204376320 25 1313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 632720501 24876204376320 1313 NB (by decide +kernel) rfl (by decide)))

private theorem near1 : Good 2 67357451 2617536430080 33 NB :=
  (chkN_sound [] sk_nil 2 67357451 2617536430080 33 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 2006645822741 77979112222429440 33 NB :=
  (chkN_sound [] sk_nil 2 2006645822741 77979112222429440 33 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 4237478021 163784876555520 39 NB :=
  (chkN_sound [] sk_nil 2 4237478021 163784876555520 39 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 5801107410749 224221499235613440 39 NB :=
  (chkN_sound [] sk_nil 2 5801107410749 224221499235613440 39 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 3800741 146505173760 43 NB :=
  (chkN_sound [] sk_nil 2 3800741 146505173760 43 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 6389045621 246278768313600 43 NB :=
  (chkN_sound [] sk_nil 2 6389045621 246278768313600 43 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 10739985688901 413994613106384640 43 NB :=
  (chkN_sound [] sk_nil 2 10739985688901 413994613106384640 43 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 97223 3741281280 45 NB :=
  (chkN_sound [] sk_nil 2 97223 3741281280 45 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 179765327 6921370368000 45 NB :=
  (chkN_sound [] sk_nil 2 179765327 6921370368000 45 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 7729909061 297619010853120 45 NB :=
  (chkN_sound [] sk_nil 2 7729909061 297619010853120 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near11 : Good 3 2261 85029120 21 NB :=
  (good_split (chkN_sound [(2, 632720501, 24876204376320, 25), (2, 67357451, 2617536430080, 33), (2, 2006645822741, 77979112222429440, 33), (2, 4237478021, 163784876555520, 39), (2, 5801107410749, 224221499235613440, 39), (2, 3800741, 146505173760, 43), (2, 6389045621, 246278768313600, 43), (2, 10739985688901, 413994613106384640, 43), (2, 97223, 3741281280, 45), (2, 179765327, 6921370368000, 45), (2, 7729909061, 297619010853120, 45)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 sk_nil))))))))))) 3 2261 85029120 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2261 85029120 45 NB (by decide +kernel) rfl (by decide)))

private theorem near12 : Good 2 1372067501 53034872901120 43 NB :=
  (chkN_sound [] sk_nil 2 1372067501 53034872901120 43 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 2306445469181 89152914129523200 43 NB :=
  (chkN_sound [] sk_nil 2 2306445469181 89152914129523200 43 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 35097503 1354343823360 45 NB :=
  (chkN_sound [] sk_nil 2 35097503 1354343823360 45 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 64895283047 2505536073216000 45 NB :=
  (chkN_sound [] sk_nil 2 64895283047 2505536073216000 45 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 2790497171021 107738081928829440 45 NB :=
  (chkN_sound [] sk_nil 2 2790497171021 107738081928829440 45 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 1803032189 69471682030080 49 NB :=
  (chkN_sound [] sk_nil 2 1803032189 69471682030080 49 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 3982898105501 153464423070435840 49 NB :=
  (chkN_sound [] sk_nil 2 3982898105501 153464423070435840 49 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 6440376292301 247543916760138240 55 NB :=
  (chkN_sound [] sk_nil 2 6440376292301 247543916760138240 55 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 2841265301 108993897239040 61 NB :=
  (chkN_sound [] sk_nil 2 2841265301 108993897239040 61 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 3 816221 30780541440 21 NB :=
  (chkN_sound [(2, 1372067501, 53034872901120, 43), (2, 2306445469181, 89152914129523200, 43), (2, 35097503, 1354343823360, 45), (2, 64895283047, 2505536073216000, 45), (2, 2790497171021, 107738081928829440, 45), (2, 1803032189, 69471682030080, 49), (2, 3982898105501, 153464423070435840, 49), (2, 6440376292301, 247543916760138240, 55), (2, 2841265301, 108993897239040, 61)] (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 sk_nil))))))))) 3 816221 30780541440 21 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 3 15508199 584834538816 21 NB :=
  (chkN_sound [] sk_nil 3 15508199 584834538816 21 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 3 100079 3703018176 31 NB :=
  (chkN_sound [] sk_nil 3 100079 3703018176 31 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 3 84166439 3114365829696 31 NB :=
  (chkN_sound [] sk_nil 3 84166439 3114365829696 31 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 3 3689 136046592 33 NB :=
  (chkN_sound [] sk_nil 3 3689 136046592 33 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 3 109898999 4057185718080 33 NB :=
  (chkN_sound [] sk_nil 3 109898999 4057185718080 33 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 3 105612938039 3898955611121472 33 NB :=
  (chkN_sound [] sk_nil 3 105612938039 3898955611121472 33 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 3 4403 161555328 39 NB :=
  (chkN_sound [] sk_nil 3 4403 161555328 39 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 3 6027707 221330799360 39 NB :=
  (chkN_sound [] sk_nil 3 6027707 221330799360 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near30 : Good 4 119 4251456 19 NB :=
  (good_split (chkN_sound [(3, 2261, 85029120, 21), (3, 816221, 30780541440, 21), (3, 15508199, 584834538816, 21), (3, 100079, 3703018176, 31), (3, 84166439, 3114365829696, 31), (3, 3689, 136046592, 33), (3, 109898999, 4057185718080, 33), (3, 105612938039, 3898955611121472, 33), (3, 4403, 161555328, 39), (3, 6027707, 221330799360, 39)] (sk_cons near11 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 sk_nil)))))))))) 4 119 4251456 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 119 4251456 39 NB (by decide +kernel) rfl (by decide)))

private theorem near31 : Good 2 937439993 36632528908800 31 NB :=
  (chkN_sound [] sk_nil 2 937439993 36632528908800 31 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 27185759797 1062344788574080 31 NB :=
  (chkN_sound [] sk_nil 2 27185759797 1062344788574080 31 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 788387034113 30808000318867200 31 NB :=
  (chkN_sound [] sk_nil 2 788387034113 30808000318867200 31 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 1191547 46407004160 33 NB :=
  (chkN_sound [] sk_nil 2 1191547 46407004160 33 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 36937957 1440067347840 33 NB :=
  (chkN_sound [] sk_nil 2 36937957 1440067347840 33 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 1145076667 44643538001920 33 NB :=
  (chkN_sound [] sk_nil 2 1145076667 44643538001920 33 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 35497376677 1383951128278400 33 NB :=
  (chkN_sound [] sk_nil 2 35497376677 1383951128278400 33 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 52620253 2040457964160 39 NB :=
  (chkN_sound [] sk_nil 2 52620253 2040457964160 39 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 72037126357 2793442061252480 39 NB :=
  (chkN_sound [] sk_nil 2 72037126357 2793442061252480 39 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 1575917 60909192960 43 NB :=
  (chkN_sound [] sk_nil 2 1575917 60909192960 43 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 64612597 2498727130240 43 NB :=
  (chkN_sound [] sk_nil 2 64612597 2498727130240 43 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 2649116477 102449262558720 43 NB :=
  (chkN_sound [] sk_nil 2 2649116477 102449262558720 43 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 108613775557 4200421215126400 43 NB :=
  (chkN_sound [] sk_nil 2 108613775557 4200421215126400 43 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 84907333 3273144012160 49 NB :=
  (chkN_sound [] sk_nil 2 84907333 3273144012160 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near45 : Good 3 38437 1450218880 21 NB :=
  (good_split (chkN_sound [(2, 937439993, 36632528908800, 31), (2, 27185759797, 1062344788574080, 31), (2, 788387034113, 30808000318867200, 31), (2, 1191547, 46407004160, 33), (2, 36937957, 1440067347840, 33), (2, 1145076667, 44643538001920, 33), (2, 35497376677, 1383951128278400, 33), (2, 52620253, 2040457964160, 39), (2, 72037126357, 2793442061252480, 39), (2, 1575917, 60909192960, 43), (2, 64612597, 2498727130240, 43), (2, 2649116477, 102449262558720, 43), (2, 108613775557, 4200421215126400, 43)] (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 sk_nil))))))))))))) 3 38437 1450218880 21 43 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 84907333, 3273144012160, 49)] (sk_cons near44 sk_nil) 3 38437 1450218880 43 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38437 1450218880 53 NB (by decide +kernel) rfl (by decide))))

private theorem near46 : Good 2 614184823 24062829277344 31 NB :=
  (chkN_sound [] sk_nil 2 614184823 24062829277344 31 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 22639393 884053429248 33 NB :=
  (chkN_sound [] sk_nil 2 22639393 884053429248 33 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 701821183 27433282976352 33 NB :=
  (chkN_sound [] sk_nil 2 701821183 27433282976352 33 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 21756456673 850459398936576 33 NB :=
  (chkN_sound [] sk_nil 2 21756456673 850459398936576 33 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 674450156863 26364268993703520 33 NB :=
  (chkN_sound [] sk_nil 2 674450156863 26364268993703520 33 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 1368705400783 53215071266859744 39 NB :=
  (chkN_sound [] sk_nil 2 1368705400783 53215071266859744 39 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 1227639343 47600751831072 43 NB :=
  (chkN_sound [] sk_nil 2 1227639343 47600751831072 43 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 31403029 1215573465216 45 NB :=
  (chkN_sound [] sk_nil 2 31403029 1215573465216 45 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 1350330247 52297285673952 45 NB :=
  (chkN_sound [] sk_nil 2 1350330247 52297285673952 45 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 58064200621 2248810910649600 45 NB :=
  (chkN_sound [] sk_nil 2 58064200621 2248810910649600 45 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 2496760626703 96698896784602464 45 NB :=
  (chkN_sound [] sk_nil 2 2496760626703 96698896784602464 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near57 : Good 3 730303 27626669664 21 NB :=
  (good_split (chkN_sound [(2, 614184823, 24062829277344, 31), (2, 22639393, 884053429248, 33), (2, 701821183, 27433282976352, 33), (2, 21756456673, 850459398936576, 33), (2, 674450156863, 26364268993703520, 33), (2, 1368705400783, 53215071266859744, 39), (2, 1227639343, 47600751831072, 43), (2, 31403029, 1215573465216, 45), (2, 1350330247, 52297285673952, 45), (2, 58064200621, 2248810910649600, 45), (2, 2496760626703, 96698896784602464, 45)] (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 sk_nil))))))))))) 3 730303 27626669664 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 730303 27626669664 45 NB (by decide +kernel) rfl (by decide)))

private theorem near58 : Good 2 338415837473 13260975464985600 31 NB :=
  (chkN_sound [] sk_nil 2 338415837473 13260975464985600 31 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 430148467 16799335505920 33 NB :=
  (chkN_sound [] sk_nil 2 430148467 16799335505920 33 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 13334602477 521304379918080 33 NB :=
  (chkN_sound [] sk_nil 2 13334602477 521304379918080 33 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 413372676787 16160960756695040 33 NB :=
  (chkN_sound [] sk_nil 2 413372676787 16160960756695040 33 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 18995911333 738645783025920 39 NB :=
  (chkN_sound [] sk_nil 2 18995911333 738645783025920 39 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 568906037 22049127851520 43 NB :=
  (chkN_sound [] sk_nil 2 568906037 22049127851520 43 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 23325147517 904539221146880 43 NB :=
  (chkN_sound [] sk_nil 2 23325147517 904539221146880 43 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 956331048197 37086633046256640 43 NB :=
  (chkN_sound [] sk_nil 2 956331048197 37086633046256640 43 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 596657551 23099086320640 45 NB :=
  (chkN_sound [] sk_nil 2 596657551 23099086320640 45 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 25656274693 993785691022080 45 NB :=
  (chkN_sound [] sk_nil 2 25656274693 993785691022080 45 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 1103219811799 42733309693184000 45 NB :=
  (chkN_sound [] sk_nil 2 1103219811799 42733309693184000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 3 13875757 524979234560 21 NB :=
  (good_split (chkN_sound [(2, 338415837473, 13260975464985600, 31), (2, 430148467, 16799335505920, 33), (2, 13334602477, 521304379918080, 33), (2, 413372676787, 16160960756695040, 33), (2, 18995911333, 738645783025920, 39), (2, 568906037, 22049127851520, 43), (2, 23325147517, 904539221146880, 43), (2, 956331048197, 37086633046256640, 43), (2, 596657551, 23099086320640, 45), (2, 25656274693, 993785691022080, 45), (2, 1103219811799, 42733309693184000, 45)] (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 sk_nil))))))))))) 3 13875757 524979234560 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13875757 524979234560 45 NB (by decide +kernel) rfl (by decide)))

private theorem near70 : Good 2 8172820873 319189694962688 33 NB :=
  (chkN_sound [] sk_nil 2 8172820873 319189694962688 33 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 253357447063 9904855221810912 33 NB :=
  (chkN_sound [] sk_nil 2 253357447063 9904855221810912 33 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 10809214703 418936474638528 43 NB :=
  (chkN_sound [] sk_nil 2 10809214703 418936474638528 43 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 443177802823 17186370138147232 43 NB :=
  (chkN_sound [] sk_nil 2 443177802823 17186370138147232 43 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 11336493469 438885830573696 45 NB :=
  (chkN_sound [] sk_nil 2 11336493469 438885830573696 45 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 487469219167 18882065392636512 45 NB :=
  (chkN_sound [] sk_nil 2 487469219167 18882065392636512 45 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 12391051001 478784542444032 49 NB :=
  (chkN_sound [] sk_nil 2 12391051001 478784542444032 49 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 582379397047 22512848172837088 49 NB :=
  (chkN_sound [] sk_nil 2 582379397047 22512848172837088 49 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 740563026847 28557503021192992 55 NB :=
  (chkN_sound [] sk_nil 2 740563026847 28557503021192992 55 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 15554723597 598480678055040 61 NB :=
  (chkN_sound [] sk_nil 2 15554723597 598480678055040 61 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 917728692223 35320334683214944 61 NB :=
  (chkN_sound [] sk_nil 2 917728692223 35320334683214944 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 3 263639383 9974677967584 21 NB :=
  (good_split (chkN_sound [(2, 8172820873, 319189694962688, 33), (2, 253357447063, 9904855221810912, 33), (2, 10809214703, 418936474638528, 43), (2, 443177802823, 17186370138147232, 43), (2, 11336493469, 438885830573696, 45), (2, 487469219167, 18882065392636512, 45), (2, 12391051001, 478784542444032, 49), (2, 582379397047, 22512848172837088, 49), (2, 740563026847, 28557503021192992, 55), (2, 15554723597, 598480678055040, 61), (2, 917728692223, 35320334683214944, 61)] (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 sk_nil))))))))))) 3 263639383 9974677967584 21 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 263639383 9974677967584 61 NB (by decide +kernel) rfl (by decide)))

private theorem near82 : Good 2 44714369 1728080817408 33 NB :=
  (chkN_sound [] sk_nil 2 44714369 1728080817408 33 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 1386145439 53572245602304 33 NB :=
  (chkN_sound [] sk_nil 2 1386145439 53572245602304 33 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 42970508609 1660741353934080 33 NB :=
  (chkN_sound [] sk_nil 2 42970508609 1660741353934080 33 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 1721573 66129980928 39 NB :=
  (chkN_sound [] sk_nil 2 1721573 66129980928 39 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 2356833437 90598073871360 39 NB :=
  (chkN_sound [] sk_nil 2 2356833437 90598073871360 39 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 87202837169 3352130473502976 39 NB :=
  (chkN_sound [] sk_nil 2 87202837169 3352130473502976 39 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 78215249 2998472556288 43 NB :=
  (chkN_sound [] sk_nil 2 78215249 2998472556288 43 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 131479833569 5040505458151680 43 NB :=
  (chkN_sound [] sk_nil 2 131479833569 5040505458151680 43 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 2000747 76571556864 45 NB :=
  (chkN_sound [] sk_nil 2 2000747 76571556864 45 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 86032121 3294317207808 45 NB :=
  (chkN_sound [] sk_nil 2 86032121 3294317207808 45 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 3699381203 141657380198400 45 NB :=
  (chkN_sound [] sk_nil 2 3699381203 141657380198400 45 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 159073391729 6091269088793856 45 NB :=
  (chkN_sound [] sk_nil 2 159073391729 6091269088793856 45 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 6840155844347 261924572558398464 45 NB :=
  (chkN_sound [] sk_nil 2 6840155844347 261924572558398464 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near95 : Good 3 46529 1740262656 25 NB :=
  (good_split (chkN_sound [(2, 44714369, 1728080817408, 33), (2, 1386145439, 53572245602304, 33), (2, 42970508609, 1660741353934080, 33), (2, 1721573, 66129980928, 39), (2, 2356833437, 90598073871360, 39), (2, 87202837169, 3352130473502976, 39), (2, 78215249, 2998472556288, 43), (2, 131479833569, 5040505458151680, 43), (2, 2000747, 76571556864, 45), (2, 86032121, 3294317207808, 45), (2, 3699381203, 141657380198400, 45), (2, 159073391729, 6091269088793856, 45), (2, 6840155844347, 261924572558398464, 45)] (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 sk_nil))))))))))))) 3 46529 1740262656 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 46529 1740262656 45 NB (by decide +kernel) rfl (by decide)))

private theorem near96 : Good 2 1028430487 39817862167776 33 NB :=
  (chkN_sound [] sk_nil 2 1028430487 39817862167776 33 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 31881345097 1234393825753088 33 NB :=
  (chkN_sound [] sk_nil 2 31881345097 1234393825753088 33 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 988321698007 38266248696897760 33 NB :=
  (chkN_sound [] sk_nil 2 988321698007 38266248696897760 33 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 39596179 1523744977216 39 NB :=
  (chkN_sound [] sk_nil 2 39596179 1523744977216 39 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 1465058623 56418662709024 39 NB :=
  (chkN_sound [] sk_nil 2 1465058623 56418662709024 39 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 54207169051 2087530618785920 39 NB :=
  (chkN_sound [] sk_nil 2 54207169051 2087530618785920 39 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 43876847 1684139185344 43 NB :=
  (chkN_sound [] sk_nil 2 43876847 1684139185344 43 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 1798950727 69089805151136 43 NB :=
  (chkN_sound [] sk_nil 2 1798950727 69089805151136 43 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 73756979807 2832722109748608 43 NB :=
  (chkN_sound [] sk_nil 2 73756979807 2832722109748608 43 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 3024036172087 116141646598244960 43 NB :=
  (chkN_sound [] sk_nil 2 3024036172087 116141646598244960 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near106 : Good 3 1070167 40098552032 25 NB :=
  (good_split (chkN_sound [(2, 1028430487, 39817862167776, 33), (2, 31881345097, 1234393825753088, 33), (2, 988321698007, 38266248696897760, 33), (2, 39596179, 1523744977216, 39), (2, 1465058623, 56418662709024, 39), (2, 54207169051, 2087530618785920, 39), (2, 43876847, 1684139185344, 43), (2, 1798950727, 69089805151136, 43), (2, 73756979807, 2832722109748608, 43), (2, 3024036172087, 116141646598244960, 43)] (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 sk_nil)))))))))) 3 1070167 40098552032 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1070167 40098552032 43 NB (by decide +kernel) rfl (by decide)))

private theorem near107 : Good 2 1246764888173 48016979151820800 39 NB :=
  (chkN_sound [] sk_nil 2 1246764888173 48016979151820800 39 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 41375866721 1589190454832640 43 NB :=
  (chkN_sound [] sk_nil 2 41375866721 1589190454832640 43 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 1058395163 40582925137920 45 NB :=
  (chkN_sound [] sk_nil 2 1058395163 40582925137920 45 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 45510992009 1745988120138240 45 NB :=
  (chkN_sound [] sk_nil 2 45510992009 1745988120138240 45 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 1956972656387 75078411505152000 45 NB :=
  (chkN_sound [] sk_nil 2 1956972656387 75078411505152000 45 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 54371974769 2081719591733760 49 NB :=
  (chkN_sound [] sk_nil 2 54371974769 2081719591733760 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near113 : Good 3 24613841 922339207680 25 NB :=
  (good_split (chkN_sound [(2, 1246764888173, 48016979151820800, 39), (2, 41375866721, 1589190454832640, 43), (2, 1058395163, 40582925137920, 45), (2, 45510992009, 1745988120138240, 45), (2, 1956972656387, 75078411505152000, 45), (2, 54371974769, 2081719591733760, 49)] (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 sk_nil)))))) 3 24613841 922339207680 25 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24613841 922339207680 51 NB (by decide +kernel) rfl (by decide)))

private theorem near114 : Good 2 24343088749 933410468653696 45 NB :=
  (chkN_sound [] sk_nil 2 24343088749 933410468653696 45 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 26607562121 1018265965804032 49 NB :=
  (chkN_sound [] sk_nil 2 26607562121 1018265965804032 49 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 1250555419687 47879714267077088 49 NB :=
  (chkN_sound [] sk_nil 2 1250555419687 47879714267077088 49 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 1590226425487 60735322085352992 55 NB :=
  (chkN_sound [] sk_nil 2 1590226425487 60735322085352992 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 3 566118343 21213874287584 25 NB :=
  (good_split (chkN_sound [(2, 24343088749, 933410468653696, 45), (2, 26607562121, 1018265965804032, 49), (2, 1250555419687, 47879714267077088, 49), (2, 1590226425487, 60735322085352992, 55)] (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 sk_nil)))) 3 566118343 21213874287584 25 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 566118343 21213874287584 59 NB (by decide +kernel) rfl (by decide)))

private theorem near119 : Good 3 299476603447 11222141238394592 25 NB :=
  (chkN_sound [] sk_nil 3 299476603447 11222141238394592 25 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 8624544325481 327405715697998080 45 NB :=
  (chkN_sound [] sk_nil 2 8624544325481 327405715697998080 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near121 : Good 3 58667 2175328320 31 NB :=
  (good_split (chkN_sound [(2, 8624544325481, 327405715697998080, 45)] (sk_cons near120 sk_nil) 3 58667 2175328320 31 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 58667 2175328320 45 NB (by decide +kernel) rfl (by decide)))

private theorem near122 : Good 2 135268677901 5140982423033600 45 NB :=
  (chkN_sound [] sk_nil 2 135268677901 5140982423033600 45 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 5816553149743 221062307347477024 45 NB :=
  (chkN_sound [] sk_nil 2 5816553149743 221062307347477024 45 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 79963121 3031537546752 49 NB :=
  (chkN_sound [] sk_nil 2 79963121 3031537546752 49 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 3758266687 142545421729568 49 NB :=
  (chkN_sound [] sk_nil 2 3758266687 142545421729568 49 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 3 1701343 63157032224 31 NB :=
  (chkN_sound [(2, 135268677901, 5140982423033600, 45), (2, 5816553149743, 221062307347477024, 45), (2, 79963121, 3031537546752, 49), (2, 3758266687, 142545421729568, 49)] (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 sk_nil)))) 3 1701343 63157032224 31 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 3 49338947 1831626445440 31 NB :=
  (chkN_sound [] sk_nil 3 49338947 1831626445440 31 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 3 1430829463 53117239428704 31 NB :=
  (chkN_sound [] sk_nil 3 1430829463 53117239428704 31 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 3 62713 2320350208 33 NB :=
  (chkN_sound [] sk_nil 3 62713 2320350208 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near130 : Good 4 2023 72510944 19 NB :=
  (good_split (chkN_sound [(3, 38437, 1450218880, 21), (3, 730303, 27626669664, 21), (3, 13875757, 524979234560, 21), (3, 263639383, 9974677967584, 21), (3, 46529, 1740262656, 25), (3, 1070167, 40098552032, 25), (3, 24613841, 922339207680, 25), (3, 566118343, 21213874287584, 25), (3, 299476603447, 11222141238394592, 25), (3, 58667, 2175328320, 31), (3, 1701343, 63157032224, 31), (3, 49338947, 1831626445440, 31), (3, 1430829463, 53117239428704, 31)] (sk_cons near45 (sk_cons near57 (sk_cons near69 (sk_cons near81 (sk_cons near95 (sk_cons near106 (sk_cons near113 (sk_cons near118 (sk_cons near119 (sk_cons near121 (sk_cons near126 (sk_cons near127 (sk_cons near128 sk_nil))))))))))))) 4 2023 72510944 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 62713, 2320350208, 33)] (sk_cons near129 sk_nil) 4 2023 72510944 31 NB (by decide +kernel) rfl (by decide)))

private theorem near131 : Good 2 51952179503 2007197406720000 45 NB :=
  (chkN_sound [] sk_nil 2 51952179503 2007197406720000 45 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 1443424661 55654109913600 49 NB :=
  (chkN_sound [] sk_nil 2 1443424661 55654109913600 49 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 3188525076149 122941112404492800 49 NB :=
  (chkN_sound [] sk_nil 2 3188525076149 122941112404492800 49 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 5155869109349 198308662597900800 55 NB :=
  (chkN_sound [] sk_nil 2 5155869109349 198308662597900800 55 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 2274586349 87315553036800 61 NB :=
  (chkN_sound [] sk_nil 2 2274586349 87315553036800 61 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 7917835080869 303946919627788800 61 NB :=
  (chkN_sound [] sk_nil 2 7917835080869 303946919627788800 61 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 3 653429 24658444800 21 NB :=
  (chkN_sound [(2, 51952179503, 2007197406720000, 45), (2, 1443424661, 55654109913600, 49), (2, 3188525076149, 122941112404492800, 49), (2, 5155869109349, 198308662597900800, 55), (2, 2274586349, 87315553036800, 61), (2, 7917835080869, 303946919627788800, 61)] (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 sk_nil)))))) 3 653429 24658444800 21 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 3 235887869 8926357017600 21 NB :=
  (chkN_sound [] sk_nil 3 235887869 8926357017600 21 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 4 34391 1232922240 19 NB :=
  (chkN_sound [(3, 653429, 24658444800, 21), (3, 235887869, 8926357017600, 21)] (sk_cons near137 (sk_cons near138 sk_nil)) 4 34391 1232922240 19 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 344357083 13414345134080 33 NB :=
  (chkN_sound [] sk_nil 2 344357083 13414345134080 33 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 10675069573 416263897441920 33 NB :=
  (chkN_sound [] sk_nil 2 10675069573 416263897441920 33 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 330927156763 12904600018984960 33 NB :=
  (chkN_sound [] sk_nil 2 330927156763 12904600018984960 33 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 15207253117 589811987614080 39 NB :=
  (chkN_sound [] sk_nil 2 15207253117 589811987614080 39 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 455440013 17606327988480 43 NB :=
  (chkN_sound [] sk_nil 2 455440013 17606327988480 43 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 18673040533 722278645813120 43 NB :=
  (chkN_sound [] sk_nil 2 18673040533 722278645813120 43 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 765594661853 29613843676623360 43 NB :=
  (chkN_sound [] sk_nil 2 765594661853 29613843676623360 43 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 477656599 18444724559360 45 NB :=
  (chkN_sound [] sk_nil 2 477656599 18444724559360 45 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 20539233757 793542354337920 45 NB :=
  (chkN_sound [] sk_nil 2 20539233757 793542354337920 45 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 883187051551 34122740434816000 45 NB :=
  (chkN_sound [] sk_nil 2 883187051551 34122740434816000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 3 11108293 419198285440 21 NB :=
  (good_split (chkN_sound [(2, 344357083, 13414345134080, 33), (2, 10675069573, 416263897441920, 33), (2, 330927156763, 12904600018984960, 33), (2, 15207253117, 589811987614080, 39), (2, 455440013, 17606327988480, 43), (2, 18673040533, 722278645813120, 43), (2, 765594661853, 29613843676623360, 43), (2, 477656599, 18444724559360, 45), (2, 20539233757, 793542354337920, 45), (2, 883187051551, 34122740434816000, 45)] (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 sk_nil)))))))))) 3 11108293 419198285440 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11108293 419198285440 45 NB (by decide +kernel) rfl (by decide)))

private theorem near151 : Good 2 6542784577 255543274804224 33 NB :=
  (chkN_sound [] sk_nil 2 6542784577 255543274804224 33 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 354787770127 13759408202739936 43 NB :=
  (chkN_sound [] sk_nil 2 354787770127 13759408202739936 43 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 9075475381 351372002855808 45 NB :=
  (chkN_sound [] sk_nil 2 9075475381 351372002855808 45 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 390245441383 15116981850137376 45 NB :=
  (chkN_sound [] sk_nil 2 390245441383 15116981850137376 45 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 16780553979469 650038205283244800 45 NB :=
  (chkN_sound [] sk_nil 2 16780553979469 650038205283244800 45 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 9919705649 383314912206336 49 NB :=
  (chkN_sound [] sk_nil 2 9919705649 383314912206336 49 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 466226165503 18023786601035424 49 NB :=
  (chkN_sound [] sk_nil 2 466226165503 18023786601035424 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near158 : Good 3 211057567 7985727337632 21 NB :=
  (good_split (chkN_sound [(2, 6542784577, 255543274804224, 33), (2, 354787770127, 13759408202739936, 43), (2, 9075475381, 351372002855808, 45), (2, 390245441383, 15116981850137376, 45), (2, 16780553979469, 650038205283244800, 45), (2, 9919705649, 383314912206336, 49), (2, 466226165503, 18023786601035424, 49)] (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 sk_nil))))))) 3 211057567 7985727337632 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 211057567 7985727337632 49 NB (by decide +kernel) rfl (by decide)))

private theorem near159 : Good 2 172434032239 6676990290488320 45 NB :=
  (chkN_sound [] sk_nil 2 172434032239 6676990290488320 45 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 188474407331 7283989407805440 49 NB :=
  (chkN_sound [] sk_nil 2 188474407331 7283989407805440 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near161 : Good 3 4010093773 151749779329280 21 NB :=
  (good_split (chkN_sound [(2, 172434032239, 6676990290488320, 45), (2, 188474407331, 7283989407805440, 49)] (sk_cons near159 (sk_cons near160 sk_nil)) 3 4010093773 151749779329280 21 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4010093773 151749779329280 57 NB (by decide +kernel) rfl (by decide)))

private theorem near162 : Good 3 76191781687 2883266767170592 21 NB :=
  (chkN_sound [] sk_nil 3 76191781687 2883266767170592 21 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 22604206961 866734374975744 43 NB :=
  (chkN_sound [] sk_nil 2 22604206961 866734374975744 43 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 578215883 22133669471232 45 NB :=
  (chkN_sound [] sk_nil 2 578215883 22133669471232 45 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 24863282969 952250825205504 45 NB :=
  (chkN_sound [] sk_nil 2 24863282969 952250825205504 45 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 1069121167667 40947288521779200 45 NB :=
  (chkN_sound [] sk_nil 2 1069121167667 40947288521779200 45 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 632003407 24145821241344 49 NB :=
  (chkN_sound [] sk_nil 2 632003407 24145821241344 49 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 29704160129 1135356636285696 49 NB :=
  (chkN_sound [] sk_nil 2 29704160129 1135356636285696 49 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 37772288729 1440197629457664 55 NB :=
  (chkN_sound [] sk_nil 2 37772288729 1440197629457664 55 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 3 13446881 503037942528 25 NB :=
  (chkN_sound [(2, 22604206961, 866734374975744, 43), (2, 578215883, 22133669471232, 45), (2, 24863282969, 952250825205504, 45), (2, 1069121167667, 40947288521779200, 45), (2, 632003407, 24145821241344, 49), (2, 29704160129, 1135356636285696, 49), (2, 37772288729, 1440197629457664, 55)] (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 sk_nil))))))) 3 13446881 503037942528 25 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 571855508287 21941446097443488 45 NB :=
  (chkN_sound [] sk_nil 2 571855508287 21941446097443488 45 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 14536078361 556359964435968 49 NB :=
  (chkN_sound [] sk_nil 2 14536078361 556359964435968 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near173 : Good 3 309278263 11590832592416 25 NB :=
  (good_split (chkN_sound [(2, 571855508287, 21941446097443488, 45), (2, 14536078361, 556359964435968, 49)] (sk_cons near171 (sk_cons near172 sk_nil)) 3 309278263 11590832592416 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 309278263 11590832592416 49 NB (by decide +kernel) rfl (by decide)))

private theorem near174 : Good 3 16954763 628797428160 31 NB :=
  (chkN_sound [] sk_nil 3 16954763 628797428160 31 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 3 491688127 18256085330912 31 NB :=
  (chkN_sound [] sk_nil 3 491688127 18256085330912 31 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 3 14258955683 529447434510720 31 NB :=
  (chkN_sound [] sk_nil 3 14258955683 529447434510720 31 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 3 18124057 670717256704 33 NB :=
  (chkN_sound [] sk_nil 3 18124057 670717256704 33 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 3 561845767 20813194872096 33 NB :=
  (chkN_sound [] sk_nil 3 561845767 20813194872096 33 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 3 17417218777 645230000949248 33 NB :=
  (chkN_sound [] sk_nil 3 17417218777 645230000949248 33 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 3 539933782087 20002150989340960 33 NB :=
  (chkN_sound [] sk_nil 3 539933782087 20002150989340960 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 4 584647 20959914272 19 NB :=
  (good_split (chkN_sound [(3, 11108293, 419198285440, 21), (3, 211057567, 7985727337632, 21), (3, 4010093773, 151749779329280, 21), (3, 76191781687, 2883266767170592, 21), (3, 13446881, 503037942528, 25), (3, 309278263, 11590832592416, 25), (3, 16954763, 628797428160, 31), (3, 491688127, 18256085330912, 31), (3, 14258955683, 529447434510720, 31), (3, 18124057, 670717256704, 33), (3, 561845767, 20813194872096, 33), (3, 17417218777, 645230000949248, 33), (3, 539933782087, 20002150989340960, 33)] (sk_cons near150 (sk_cons near158 (sk_cons near161 (sk_cons near162 (sk_cons near170 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 sk_nil))))))))))))) 4 584647 20959914272 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 584647 20959914272 33 NB (by decide +kernel) rfl (by decide)))

private theorem near182 : Good 2 150883943819 5815122697021440 49 NB :=
  (chkN_sound [] sk_nil 2 150883943819 5815122697021440 49 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 7091545359493 273431915149528960 49 NB :=
  (chkN_sound [] sk_nil 2 7091545359493 273431915149528960 49 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 189407503943 7268903371276800 61 NB :=
  (chkN_sound [] sk_nil 2 189407503943 7268903371276800 61 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 11175042732637 428986447294852480 61 NB :=
  (chkN_sound [] sk_nil 2 11175042732637 428986447294852480 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near186 : Good 3 3210296677 121148389521280 21 NB :=
  (good_split (chkN_sound [(2, 150883943819, 5815122697021440, 49), (2, 7091545359493, 273431915149528960, 49), (2, 189407503943, 7268903371276800, 61), (2, 11175042732637, 428986447294852480, 61)] (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 sk_nil)))) 3 3210296677 121148389521280 21 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3210296677 121148389521280 65 NB (by decide +kernel) rfl (by decide)))

private theorem near187 : Good 3 3886148609 145378067425536 25 NB :=
  (chkN_sound [] sk_nil 3 3886148609 145378067425536 25 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 3 4899926507 181722584281920 31 NB :=
  (chkN_sound [] sk_nil 3 4899926507 181722584281920 31 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 3 5237852473 193837423234048 33 NB :=
  (chkN_sound [] sk_nil 3 5237852473 193837423234048 33 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 3 162373426663 6015017539731552 33 NB :=
  (chkN_sound [] sk_nil 3 162373426663 6015017539731552 33 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 4 168962983 6057419476064 19 NB :=
  (chkN_sound [(3, 3210296677, 121148389521280, 21), (3, 3886148609, 145378067425536, 25), (3, 4899926507, 181722584281920, 31), (3, 5237852473, 193837423234048, 33), (3, 162373426663, 6015017539731552, 33)] (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 sk_nil))))) 4 168962983 6057419476064 19 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 4 2872370711 102976131329280 19 NB :=
  (chkN_sound [] sk_nil 4 2872370711 102976131329280 19 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 4 48830302087 1750594232833952 19 NB :=
  (chkN_sound [] sk_nil 4 48830302087 1750594232833952 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near194 : Good 2 10096793 396779885568 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 10096793 396779885568 33 1051 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10096793 396779885568 1051 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near195 : Good 2 9703018073 381702249916416 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 9703018073 381702249916416 33 1629 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9703018073 381702249916416 1629 NB (by decide +kernel) rfl (by decide)))

private theorem near196 : Good 2 547506743 21364116963552 43 NB :=
  (chkN_sound [] sk_nil 2 547506743 21364116963552 43 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 920358834983 35913601389330720 43 NB :=
  (chkN_sound [] sk_nil 2 920358834983 35913601389330720 43 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 14005229 545572342656 45 NB :=
  (chkN_sound [] sk_nil 2 14005229 545572342656 45 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 25895668421 1009308833913600 45 NB :=
  (chkN_sound [] sk_nil 2 25895668421 1009308833913600 45 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 1113513742103 43400292257656224 45 NB :=
  (chkN_sound [] sk_nil 2 1113513742103 43400292257656224 45 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 719477927 27985381303968 49 NB :=
  (chkN_sound [] sk_nil 2 719477927 27985381303968 49 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 1589326740743 61820302470293664 49 NB :=
  (chkN_sound [] sk_nil 2 1589326740743 61820302470293664 49 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 2569953333143 99718485252892704 55 NB :=
  (chkN_sound [] sk_nil 2 2569953333143 99718485252892704 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near204 : Good 3 325703 12399371424 25 NB :=
  (good_split (chkN_sound [(2, 10096793, 396779885568, 33), (2, 9703018073, 381702249916416, 33), (2, 547506743, 21364116963552, 43), (2, 920358834983, 35913601389330720, 43), (2, 14005229, 545572342656, 45), (2, 25895668421, 1009308833913600, 45), (2, 1113513742103, 43400292257656224, 45), (2, 719477927, 27985381303968, 49), (2, 1589326740743, 61820302470293664, 49), (2, 2569953333143, 99718485252892704, 55)] (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 sk_nil)))))))))) 3 325703 12399371424 25 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 325703 12399371424 55 NB (by decide +kernel) rfl (by decide)))

private theorem near205 : Good 2 595600373683 23256157714759200 45 NB :=
  (chkN_sound [] sk_nil 2 595600373683 23256157714759200 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near206 : Good 3 7491169 285702183228 25 NB :=
  (good_split (chkN_sound [(2, 595600373683, 23256157714759200, 45)] (sk_cons near205 sk_nil) 3 7491169 285702183228 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7491169 285702183228 45 NB (by decide +kernel) rfl (by decide)))

private theorem near207 : Good 2 12577672751 486303347249280 75 NB :=
  (chkN_sound [] sk_nil 2 12577672751 486303347249280 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near208 : Good 3 172296887 6571666854720 25 NB :=
  (good_split (chkN_sound [(2, 12577672751, 486303347249280, 75)] (sk_cons near207 sk_nil) 3 172296887 6571666854720 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 172296887 6571666854720 75 NB (by decide +kernel) rfl (by decide)))

private theorem near209 : Good 3 3962828401 151148854299036 25 NB :=
  (chkN_sound [] sk_nil 3 3962828401 151148854299036 25 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 690334589 26705146204440 43 NB :=
  (chkN_sound [] sk_nil 2 690334589 26705146204440 43 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 1160452444109 44892001736663400 43 NB :=
  (chkN_sound [] sk_nil 2 1160452444109 44892001736663400 43 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 17658767 681965428320 45 NB :=
  (chkN_sound [] sk_nil 2 17658767 681965428320 45 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 32651060183 1261636042392000 45 NB :=
  (chkN_sound [] sk_nil 2 32651060183 1261636042392000 45 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 907167821 34981726629960 49 NB :=
  (chkN_sound [] sk_nil 2 907167821 34981726629960 49 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 2003933716589 77275378087867080 49 NB :=
  (chkN_sound [] sk_nil 2 2003933716589 77275378087867080 49 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 3240375941789 124648106566115880 55 NB :=
  (chkN_sound [] sk_nil 2 3240375941789 124648106566115880 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near217 : Good 3 410669 15499214280 31 NB :=
  (good_split (chkN_sound [(2, 690334589, 26705146204440, 43), (2, 1160452444109, 44892001736663400, 43), (2, 17658767, 681965428320, 45), (2, 32651060183, 1261636042392000, 45), (2, 907167821, 34981726629960, 49), (2, 2003933716589, 77275378087867080, 49), (2, 3240375941789, 124648106566115880, 55)] (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 sk_nil))))))) 3 410669 15499214280 31 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 410669 15499214280 59 NB (by decide +kernel) rfl (by decide)))

private theorem near218 : Good 2 603246888853 23426680070267760 39 NB :=
  (chkN_sound [] sk_nil 2 603246888853 23426680070267760 39 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 20019703081 775339411468908 43 NB :=
  (chkN_sound [] sk_nil 2 20019703081 775339411468908 43 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 512104243 19799729602224 45 NB :=
  (chkN_sound [] sk_nil 2 512104243 19799729602224 45 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 22020482449 851838366750228 45 NB :=
  (chkN_sound [] sk_nil 2 22020482449 851838366750228 45 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 946880745307 36629499764114400 45 NB :=
  (chkN_sound [] sk_nil 2 946880745307 36629499764114400 45 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 559741847 21599705020608 49 NB :=
  (chkN_sound [] sk_nil 2 559741847 21599705020608 49 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 26307866809 1015636129823172 49 NB :=
  (chkN_sound [] sk_nil 2 26307866809 1015636129823172 49 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 33453507409 1288332405708348 55 NB :=
  (chkN_sound [] sk_nil 2 33453507409 1288332405708348 55 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 702654659 26999631275760 61 NB :=
  (chkN_sound [] sk_nil 2 702654659 26999631275760 61 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 41456624881 1593428239124436 61 NB :=
  (chkN_sound [] sk_nil 2 41456624881 1593428239124436 61 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 2445940867979 94012716102196320 61 NB :=
  (chkN_sound [] sk_nil 2 2445940867979 94012716102196320 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near229 : Good 3 11909401 449993854596 31 NB :=
  (good_split (chkN_sound [(2, 603246888853, 23426680070267760, 39), (2, 20019703081, 775339411468908, 43), (2, 512104243, 19799729602224, 45), (2, 22020482449, 851838366750228, 45), (2, 946880745307, 36629499764114400, 45), (2, 559741847, 21599705020608, 49), (2, 26307866809, 1015636129823172, 49), (2, 33453507409, 1288332405708348, 55), (2, 702654659, 26999631275760, 61), (2, 41456624881, 1593428239124436, 61), (2, 2445940867979, 94012716102196320, 61)] (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 sk_nil))))))))))) 3 11909401 449993854596 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11909401 449993854596 61 NB (by decide +kernel) rfl (by decide)))

private theorem near230 : Good 3 345372629 13050338423760 31 NB :=
  (chkN_sound [] sk_nil 3 345372629 13050338423760 31 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 3 10015806241 378460330929516 31 NB :=
  (chkN_sound [] sk_nil 3 10015806241 378460330929516 31 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 1500822869791 57867056343541632 45 NB :=
  (chkN_sound [] sk_nil 2 1500822869791 57867056343541632 45 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 20632577 793559771136 49 NB :=
  (chkN_sound [] sk_nil 2 20632577 793559771136 49 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 969731119 37313841738624 49 NB :=
  (chkN_sound [] sk_nil 2 969731119 37313841738624 49 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 1233125719 47332533849216 55 NB :=
  (chkN_sound [] sk_nil 2 1233125719 47332533849216 55 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 3463850144671 132957980337190272 55 NB :=
  (chkN_sound [] sk_nil 2 3463850144671 132957980337190272 55 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 25900469 991949713920 61 NB :=
  (chkN_sound [] sk_nil 2 25900469 991949713920 61 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 1528127671 58541565616512 61 NB :=
  (chkN_sound [] sk_nil 2 1528127671 58541565616512 61 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 5319412422751 203784181860792192 61 NB :=
  (chkN_sound [] sk_nil 2 5319412422751 203784181860792192 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near240 : Good 3 438991 16532495232 33 NB :=
  (good_split (chkN_sound [(2, 1500822869791, 57867056343541632, 45), (2, 20632577, 793559771136, 49), (2, 969731119, 37313841738624, 49), (2, 1233125719, 47332533849216, 55), (2, 3463850144671, 132957980337190272, 55), (2, 25900469, 991949713920, 61), (2, 1528127671, 58541565616512, 61), (2, 5319412422751, 203784181860792192, 61)] (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 sk_nil)))))))) 3 438991 16532495232 33 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 438991 16532495232 65 NB (by decide +kernel) rfl (by decide)))

private theorem near241 : Good 3 13608721 513023992668 33 NB :=
  (chkN_sound [] sk_nil 3 13608721 513023992668 33 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 3 608923 22732180944 45 NB :=
  (chkN_sound [] sk_nil 3 608923 22732180944 45 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 3 1125898627 42054534746400 45 NB :=
  (chkN_sound [] sk_nil 3 1125898627 42054534746400 45 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 3 48413640961 1808345510735676 45 NB :=
  (chkN_sound [] sk_nil 3 48413640961 1808345510735676 45 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 3 31281649 1166057554332 49 NB :=
  (chkN_sound [] sk_nil 3 31281649 1166057554332 49 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 3 69101162641 2575845936262236 49 NB :=
  (chkN_sound [] sk_nil 3 69101162641 2575845936262236 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near247 : Good 4 14161 516640476 19 NB :=
  (good_split (chkN_sound [(3, 325703, 12399371424, 25), (3, 7491169, 285702183228, 25), (3, 172296887, 6571666854720, 25), (3, 3962828401, 151148854299036, 25), (3, 410669, 15499214280, 31), (3, 11909401, 449993854596, 31), (3, 345372629, 13050338423760, 31), (3, 10015806241, 378460330929516, 31), (3, 438991, 16532495232, 33), (3, 13608721, 513023992668, 33)] (sk_cons near204 (sk_cons near206 (sk_cons near208 (sk_cons near209 (sk_cons near217 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near240 (sk_cons near241 sk_nil)))))))))) 4 14161 516640476 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 608923, 22732180944, 45), (3, 1125898627, 42054534746400, 45), (3, 48413640961, 1808345510735676, 45), (3, 31281649, 1166057554332, 49), (3, 69101162641, 2575845936262236, 49)] (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 sk_nil))))) 4 14161 516640476 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near248 : Good 2 2917973177 114692650896384 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 2917973177 114692650896384 33 1251 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2917973177 114692650896384 1251 NB (by decide +kernel) rfl (by decide)))

private theorem near249 : Good 2 7436125193 286731627240960 81 NB :=
  (chkN_sound [] sk_nil 2 7436125193 286731627240960 81 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 648448942463 24992245459390176 85 NB :=
  (chkN_sound [] sk_nil 2 648448942463 24992245459390176 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near251 : Good 3 94128167 3584145340512 25 NB :=
  (good_split (chkN_sound [(2, 2917973177, 114692650896384, 33), (2, 7436125193, 286731627240960, 81), (2, 648448942463, 24992245459390176, 85)] (sk_cons near248 (sk_cons near249 (sk_cons near250 sk_nil))) 3 94128167 3584145340512 25 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 94128167 3584145340512 87 NB (by decide +kernel) rfl (by decide)))

private theorem near252 : Good 3 2164947841 82584682220964 25 NB :=
  (chkN_sound [] sk_nil 3 2164947841 82584682220964 25 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 3 118683341 4480181675640 31 NB :=
  (chkN_sound [] sk_nil 3 118683341 4480181675640 31 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 3 3441816889 130074607982748 31 NB :=
  (chkN_sound [] sk_nil 3 3441816889 130074607982748 31 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 3 126868399 4778860454016 33 NB :=
  (chkN_sound [] sk_nil 3 126868399 4778860454016 33 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 3 151423573 5674896789144 39 NB :=
  (chkN_sound [] sk_nil 3 151423573 5674896789144 39 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 3 175978747 6570933124272 45 NB :=
  (chkN_sound [] sk_nil 3 175978747 6570933124272 45 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 3 325384703203 12156226279903200 45 NB :=
  (chkN_sound [] sk_nil 3 325384703203 12156226279903200 45 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 3 9040396561 337059001397316 49 NB :=
  (chkN_sound [] sk_nil 3 9040396561 337059001397316 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near260 : Good 4 4092529 149339389188 19 NB :=
  (good_split (chkN_sound [(3, 94128167, 3584145340512, 25), (3, 2164947841, 82584682220964, 25), (3, 118683341, 4480181675640, 31), (3, 3441816889, 130074607982748, 31), (3, 126868399, 4778860454016, 33), (3, 151423573, 5674896789144, 39), (3, 175978747, 6570933124272, 45), (3, 325384703203, 12156226279903200, 45), (3, 9040396561, 337059001397316, 49)] (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 sk_nil))))))))) 4 4092529 149339389188 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4092529 149339389188 49 NB (by decide +kernel) rfl (by decide)))

private theorem near261 : Good 3 36664967311 1381091640542592 33 NB :=
  (chkN_sound [] sk_nil 3 36664967311 1381091640542592 33 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 4 1182740881 43159113766956 19 NB :=
  (chkN_sound [(3, 36664967311, 1381091640542592, 33)] (sk_cons near261 sk_nil) 4 1182740881 43159113766956 19 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 4 341812114609 12472983908941908 19 NB :=
  (chkN_sound [] sk_nil 4 341812114609 12472983908941908 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 2 186236309 7325258688000 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 186236309 7325258688000 43 1487 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 186236309 7325258688000 1487 NB (by decide +kernel) rfl (by decide)))

private theorem near265 : Good 2 4763927 187064064000 45 NB :=
  (chkN_sound [] sk_nil 2 4763927 187064064000 45 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 8808501023 346068518400000 45 NB :=
  (chkN_sound [] sk_nil 2 8808501023 346068518400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 540614978309 21196743518016000 49 NB :=
  (chkN_sound [] sk_nil 2 540614978309 21196743518016000 49 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 874178499509 34191148723776000 55 NB :=
  (chkN_sound [] sk_nil 2 874178499509 34191148723776000 55 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 385656509 15054405696000 61 NB :=
  (chkN_sound [] sk_nil 2 385656509 15054405696000 61 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 2232522544469 86969658828096000 69 NB :=
  (chkN_sound [] sk_nil 2 2232522544469 86969658828096000 69 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 558487349 21737694528000 73 NB :=
  (chkN_sound [] sk_nil 2 558487349 21737694528000 73 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 2815334726309 109580024220480000 73 NB :=
  (chkN_sound [] sk_nil 2 2815334726309 109580024220480000 73 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 8087597 314607744000 75 NB :=
  (chkN_sound [] sk_nil 2 8087597 314607744000 75 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 43098804413 1676859275520000 75 NB :=
  (chkN_sound [] sk_nil 2 43098804413 1676859275520000 75 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 3146212722149 122410731364416000 75 NB :=
  (chkN_sound [] sk_nil 2 3146212722149 122410731364416000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near276 : Good 3 110789 4251456000 21 NB :=
  (good_split (chkN_sound [(2, 186236309, 7325258688000, 43), (2, 4763927, 187064064000, 45), (2, 8808501023, 346068518400000, 45), (2, 540614978309, 21196743518016000, 49), (2, 874178499509, 34191148723776000, 55), (2, 385656509, 15054405696000, 61), (2, 2232522544469, 86969658828096000, 69), (2, 558487349, 21737694528000, 73), (2, 2815334726309, 109580024220480000, 73), (2, 8087597, 314607744000, 75), (2, 43098804413, 1676859275520000, 75), (2, 3146212722149, 122410731364416000, 75)] (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 sk_nil)))))))))))) 3 110789 4251456000 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 110789 4251456000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near277 : Good 2 3159591491 123122165760000 81 NB :=
  (chkN_sound [] sk_nil 2 3159591491 123122165760000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near278 : Good 3 39994829 1539027072000 21 NB :=
  (good_split (chkN_sound [(2, 3159591491, 123122165760000, 81)] (sk_cons near277 sk_nil) 3 39994829 1539027072000 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39994829 1539027072000 81 NB (by decide +kernel) rfl (by decide)))

private theorem near279 : Good 3 759901751 29241726940800 21 NB :=
  (chkN_sound [] sk_nil 3 759901751 29241726940800 21 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 50584339001 1990096350105600 33 NB :=
  (chkN_sound [] sk_nil 2 50584339001 1990096350105600 33 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 3 1631752871 62190510940800 25 NB :=
  (chkN_sound [(2, 50584339001, 1990096350105600, 33)] (sk_cons near280 sk_nil) 3 1631752871 62190510940800 25 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 10832651039 417885601161600 49 NB :=
  (chkN_sound [] sk_nil 2 10832651039 417885601161600 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near283 : Good 3 4903871 185150908800 31 NB :=
  (good_split (chkN_sound [(2, 10832651039, 417885601161600, 49)] (sk_cons near282 sk_nil) 3 4903871 185150908800 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4903871 185150908800 55 NB (by decide +kernel) rfl (by decide)))

private theorem near284 : Good 3 180761 6802329600 33 NB :=
  (chkN_sound [] sk_nil 3 180761 6802329600 33 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 3 215747 8077766400 39 NB :=
  (chkN_sound [] sk_nil 3 215747 8077766400 39 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 3 9801911 366262934400 43 NB :=
  (chkN_sound [] sk_nil 3 9801911 366262934400 43 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 3 250733 9353203200 45 NB :=
  (chkN_sound [] sk_nil 3 250733 9353203200 45 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 3 19935028631 744047527132800 45 NB :=
  (chkN_sound [] sk_nil 3 19935028631 744047527132800 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near289 : Good 4 5831 212572800 19 NB :=
  (good_split (chkN_sound [(3, 110789, 4251456000, 21), (3, 39994829, 1539027072000, 21), (3, 759901751, 29241726940800, 21), (3, 1631752871, 62190510940800, 25), (3, 4903871, 185150908800, 31), (3, 180761, 6802329600, 33), (3, 215747, 8077766400, 39), (3, 9801911, 366262934400, 43), (3, 250733, 9353203200, 45), (3, 19935028631, 744047527132800, 45)] (sk_cons near276 (sk_cons near278 (sk_cons near279 (sk_cons near281 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 sk_nil)))))))))) 4 5831 212572800 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 5831 212572800 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near290 : Good 2 88520411 3480525312000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 88520411 3480525312000 49 1215 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 88520411 3480525312000 1215 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near291 : Good 2 4160459317 163657200608000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 4160459317 163657200608000 49 1493 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4160459317 163657200608000 1493 2113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4160459317 163657200608000 2113 NB (by decide +kernel) rfl (by decide))))

private theorem near292 : Good 2 5290507117 207598832672000 55 NB :=
  (chkN_sound [] sk_nil 2 5290507117 207598832672000 55 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 386813478527 15148986420480000 61 NB :=
  (chkN_sound [] sk_nil 2 386813478527 15148986420480000 61 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 133722323 5220787968000 73 NB :=
  (chkN_sound [] sk_nil 2 133722323 5220787968000 73 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 9494284933 370748456672000 73 NB :=
  (chkN_sound [] sk_nil 2 9494284933 370748456672000 73 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 674094230243 26323212934656000 73 NB :=
  (chkN_sound [] sk_nil 2 674094230243 26323212934656000 73 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 137489149 5365809856000 75 NB :=
  (chkN_sound [] sk_nil 2 137489149 5365809856000 75 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 10036707877 391776630432000 75 NB :=
  (chkN_sound [] sk_nil 2 10036707877 391776630432000 75 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 732679675021 28599766532480000 75 NB :=
  (chkN_sound [] sk_nil 2 732679675021 28599766532480000 75 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 14918514373 580885172384000 91 NB :=
  (chkN_sound [] sk_nil 2 14918514373 580885172384000 91 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 17721032917 689361544608000 99 NB :=
  (chkN_sound [] sk_nil 2 17721032917 689361544608000 99 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 19212696013 747080256032000 103 NB :=
  (chkN_sound [] sk_nil 2 19212696013 747080256032000 103 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 193991539 7541138176000 105 NB :=
  (chkN_sound [] sk_nil 2 193991539 7541138176000 105 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 19981128517 776809743072000 105 NB :=
  (chkN_sound [] sk_nil 2 19981128517 776809743072000 105 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 2058056237251 80011476047360000 105 NB :=
  (chkN_sound [] sk_nil 2 2058056237251 80011476047360000 105 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 21563195437 838008979808000 109 NB :=
  (chkN_sound [] sk_nil 2 21563195437 838008979808000 109 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 205292017 7976203840000 111 NB :=
  (chkN_sound [] sk_nil 2 205292017 7976203840000 111 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 2439074453977 94773254026880000 111 NB :=
  (chkN_sound [] sk_nil 2 2439074453977 94773254026880000 111 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 24049300597 934158491552000 115 NB :=
  (chkN_sound [] sk_nil 2 24049300597 934158491552000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near310 : Good 3 1883413 72510944000 21 NB :=
  (good_split (chkN_sound [(2, 88520411, 3480525312000, 49), (2, 4160459317, 163657200608000, 49), (2, 5290507117, 207598832672000, 55), (2, 386813478527, 15148986420480000, 61), (2, 133722323, 5220787968000, 73), (2, 9494284933, 370748456672000, 73), (2, 674094230243, 26323212934656000, 73), (2, 137489149, 5365809856000, 75), (2, 10036707877, 391776630432000, 75), (2, 732679675021, 28599766532480000, 75)] (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 sk_nil)))))))))) 3 1883413 72510944000 21 75 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 14918514373, 580885172384000, 91), (2, 17721032917, 689361544608000, 99), (2, 19212696013, 747080256032000, 103), (2, 193991539, 7541138176000, 105), (2, 19981128517, 776809743072000, 105), (2, 2058056237251, 80011476047360000, 105), (2, 21563195437, 838008979808000, 109), (2, 205292017, 7976203840000, 111), (2, 2439074453977, 94773254026880000, 111), (2, 24049300597, 934158491552000, 115)] (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 sk_nil)))))))))) 3 1883413 72510944000 75 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1883413 72510944000 115 NB (by decide +kernel) rfl (by decide))))

private theorem near311 : Good 2 2111305973 82880008992000 61 NB :=
  (chkN_sound [] sk_nil 2 2111305973 82880008992000 61 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 124567052407 4891301864011200 61 NB :=
  (chkN_sound [] sk_nil 2 124567052407 4891301864011200 61 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 2612293831 102218677756800 75 NB :=
  (chkN_sound [] sk_nil 2 2612293831 102218677756800 75 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 2827002913 110506678656000 81 NB :=
  (chkN_sound [] sk_nil 2 2827002913 110506678656000 81 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 3900548323 151946683152000 111 NB :=
  (chkN_sound [] sk_nil 2 3900548323 151946683152000 111 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 4687814957 182336019782400 133 NB :=
  (chkN_sound [] sk_nil 2 4687814957 182336019782400 133 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 614103759367 23887399924977600 133 NB :=
  (chkN_sound [] sk_nil 2 614103759367 23887399924977600 133 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 671645793343 26116872166862400 139 NB :=
  (chkN_sound [] sk_nil 2 671645793343 26116872166862400 139 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 4974093733 193386687648000 141 NB :=
  (chkN_sound [] sk_nil 2 4974093733 193386687648000 141 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 691399028887 26882130916555200 141 NB :=
  (chkN_sound [] sk_nil 2 691399028887 26882130916555200 141 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 5331942203 207200022480000 151 NB :=
  (chkN_sound [] sk_nil 2 5331942203 207200022480000 151 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 794459388247 30874184683003200 151 NB :=
  (chkN_sound [] sk_nil 2 794459388247 30874184683003200 151 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near323 : Good 3 35784847 1381333483200 21 NB :=
  (good_split (chkN_sound [(2, 2111305973, 82880008992000, 61), (2, 124567052407, 4891301864011200, 61), (2, 2612293831, 102218677756800, 75), (2, 2827002913, 110506678656000, 81)] (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 sk_nil)))) 3 35784847 1381333483200 21 87 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3900548323, 151946683152000, 111), (2, 4687814957, 182336019782400, 133), (2, 614103759367, 23887399924977600, 133), (2, 671645793343, 26116872166862400, 139), (2, 4974093733, 193386687648000, 141), (2, 691399028887, 26882130916555200, 141), (2, 5331942203, 207200022480000, 151), (2, 794459388247, 30874184683003200, 151)] (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 sk_nil)))))))) 3 35784847 1381333483200 87 151 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 35784847 1381333483200 151 NB (by decide +kernel) rfl (by decide))))

private theorem near324 : Good 2 40114813487 1574937703680000 61 NB :=
  (chkN_sound [] sk_nil 2 40114813487 1574937703680000 61 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 53713055347 2099916938240000 81 NB :=
  (chkN_sound [] sk_nil 2 53713055347 2099916938240000 81 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 60512176277 2362406555520000 91 NB :=
  (chkN_sound [] sk_nil 2 60512176277 2362406555520000 91 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 70030945579 2729892019712000 105 NB :=
  (chkN_sound [] sk_nil 2 70030945579 2729892019712000 105 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 74110418137 2887385790080000 111 NB :=
  (chkN_sound [] sk_nil 2 74110418137 2887385790080000 111 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 86348835811 3359867101184000 129 NB :=
  (chkN_sound [] sk_nil 2 86348835811 3359867101184000 129 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 89068484183 3464862948096000 133 NB :=
  (chkN_sound [] sk_nil 2 89068484183 3464862948096000 133 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 93147956741 3622356718464000 139 NB :=
  (chkN_sound [] sk_nil 2 93147956741 3622356718464000 139 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 3 679912093 26248961728000 21 NB :=
  (chkN_sound [(2, 40114813487, 1574937703680000, 61), (2, 53713055347, 2099916938240000, 81), (2, 60512176277, 2362406555520000, 91), (2, 70030945579, 2729892019712000, 105), (2, 74110418137, 2887385790080000, 111), (2, 86348835811, 3359867101184000, 129), (2, 89068484183, 3464862948096000, 133), (2, 93147956741, 3622356718464000, 139)] (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 sk_nil)))))))) 3 679912093 26248961728000 21 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 1408097944603 54860728821712000 111 NB :=
  (chkN_sound [] sk_nil 2 1408097944603 54860728821712000 111 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 1640627880409 63837938992537600 129 NB :=
  (chkN_sound [] sk_nil 2 1640627880409 63837938992537600 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near335 : Good 3 12918329767 498733898379200 21 NB :=
  (good_split (chkN_sound [(2, 1408097944603, 54860728821712000, 111), (2, 1640627880409, 63837938992537600, 129)] (sk_cons near333 (sk_cons near334 sk_nil)) 3 12918329767 498733898379200 21 131 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12918329767 498733898379200 131 NB (by decide +kernel) rfl (by decide)))

private theorem near336 : Good 2 84357077 3306499046400 39 NB :=
  (chkN_sound [] sk_nil 2 84357077 3306499046400 39 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 115484838413 4529903693568000 39 NB :=
  (chkN_sound [] sk_nil 2 115484838413 4529903693568000 39 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 4215573929 164715860390400 45 NB :=
  (chkN_sound [] sk_nil 2 4215573929 164715860390400 45 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 181269678947 7082869009920000 45 NB :=
  (chkN_sound [] sk_nil 2 181269678947 7082869009920000 45 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 107156287 4176630374400 49 NB :=
  (chkN_sound [] sk_nil 2 107156287 4176630374400 49 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 5036345489 196388640729600 49 NB :=
  (chkN_sound [] sk_nil 2 5036345489 196388640729600 49 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 6404298089 249118599206400 55 NB :=
  (chkN_sound [] sk_nil 2 6404298089 249118599206400 55 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 134515339 5220787968000 61 NB :=
  (chkN_sound [] sk_nil 2 134515339 5220787968000 61 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 7936405001 308113503244800 61 NB :=
  (chkN_sound [] sk_nil 2 7936405001 308113503244800 61 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 11493081761 444898148006400 73 NB :=
  (chkN_sound [] sk_nil 2 11493081761 444898148006400 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near346 : Good 3 2279921 87013132800 25 NB :=
  (good_split (chkN_sound [(2, 84357077, 3306499046400, 39), (2, 115484838413, 4529903693568000, 39), (2, 4215573929, 164715860390400, 45), (2, 181269678947, 7082869009920000, 45), (2, 107156287, 4176630374400, 49), (2, 5036345489, 196388640729600, 49), (2, 6404298089, 249118599206400, 55), (2, 134515339, 5220787968000, 61), (2, 7936405001, 308113503244800, 61), (2, 11493081761, 444898148006400, 73)] (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 sk_nil)))))))))) 3 2279921 87013132800 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2279921 87013132800 73 NB (by decide +kernel) rfl (by decide)))

private theorem near347 : Good 2 1940212771 76187248860800 39 NB :=
  (chkN_sound [] sk_nil 2 1940212771 76187248860800 39 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 96958200367 3795327949828800 45 NB :=
  (chkN_sound [] sk_nil 2 96958200367 3795327949828800 45 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 2464594601 96236524876800 49 NB :=
  (chkN_sound [] sk_nil 2 2464594601 96236524876800 49 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 115835946247 4525121596811200 49 NB :=
  (chkN_sound [] sk_nil 2 115835946247 4525121596811200 49 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 3093852797 120295656096000 61 NB :=
  (chkN_sound [] sk_nil 2 3093852797 120295656096000 61 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 182537315023 7099448637265600 61 NB :=
  (chkN_sound [] sk_nil 2 182537315023 7099448637265600 61 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 264340880503 10251194826980800 73 NB :=
  (chkN_sound [] sk_nil 2 264340880503 10251194826980800 73 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 3827987359 148364642518400 75 NB :=
  (chkN_sound [] sk_nil 2 3827987359 148364642518400 75 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 361246642687 13980360165956800 85 NB :=
  (chkN_sound [] sk_nil 2 361246642687 13980360165956800 85 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 415362847543 16061475016417600 91 NB :=
  (chkN_sound [] sk_nil 2 415362847543 16061475016417600 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near357 : Good 3 52438183 2004927601600 25 NB :=
  (good_split (chkN_sound [(2, 1940212771, 76187248860800, 39), (2, 96958200367, 3795327949828800, 45), (2, 2464594601, 96236524876800, 49), (2, 115835946247, 4525121596811200, 49), (2, 3093852797, 120295656096000, 61), (2, 182537315023, 7099448637265600, 61), (2, 264340880503, 10251194826980800, 73), (2, 3827987359, 148364642518400, 75), (2, 361246642687, 13980360165956800, 85), (2, 415362847543, 16061475016417600, 91)] (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 sk_nil)))))))))) 3 52438183 2004927601600 25 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 52438183 2004927601600 91 NB (by decide +kernel) rfl (by decide)))

private theorem near358 : Good 2 44624893733 1752444494592000 39 NB :=
  (chkN_sound [] sk_nil 2 44624893733 1752444494592000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near359 : Good 3 1206078209 46116960384000 25 NB :=
  (good_split (chkN_sound [(2, 44624893733, 1752444494592000, 39)] (sk_cons near358 sk_nil) 3 1206078209 46116960384000 25 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1206078209 46116960384000 85 NB (by decide +kernel) rfl (by decide)))

private theorem near360 : Good 3 27739798807 1060693714379200 25 NB :=
  (chkN_sound [] sk_nil 3 27739798807 1060693714379200 25 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 2654830118843 103796334620880000 33 NB :=
  (chkN_sound [] sk_nil 2 2654830118843 103796334620880000 33 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 106363271 4133123808000 39 NB :=
  (chkN_sound [] sk_nil 2 106363271 4133123808000 39 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 145611317999 5662379616960000 39 NB :=
  (chkN_sound [] sk_nil 2 145611317999 5662379616960000 39 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 4832342123 187404534768000 43 NB :=
  (chkN_sound [] sk_nil 2 4832342123 187404534768000 43 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 8123167108763 315031591134480000 43 NB :=
  (chkN_sound [] sk_nil 2 8123167108763 315031591134480000 43 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 123611369 4785722304000 45 NB :=
  (chkN_sound [] sk_nil 2 123611369 4785722304000 45 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 5315288867 205894825488000 45 NB :=
  (chkN_sound [] sk_nil 2 5315288867 205894825488000 45 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 228557421281 8853586262400000 45 NB :=
  (chkN_sound [] sk_nil 2 228557421281 8853586262400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 9827969115083 380704318049616000 45 NB :=
  (chkN_sound [] sk_nil 2 9827969115083 380704318049616000 45 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 135110101 5220787968000 49 NB :=
  (chkN_sound [] sk_nil 2 135110101 5220787968000 49 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 6350174747 245485800912000 49 NB :=
  (chkN_sound [] sk_nil 2 6350174747 245485800912000 49 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 14027536016123 542283355002576000 49 NB :=
  (chkN_sound [] sk_nil 2 14027536016123 542283355002576000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near373 : Good 3 2874683 108766416000 31 NB :=
  (good_split (chkN_sound [(2, 2654830118843, 103796334620880000, 33), (2, 106363271, 4133123808000, 39), (2, 145611317999, 5662379616960000, 39), (2, 4832342123, 187404534768000, 43), (2, 8123167108763, 315031591134480000, 43), (2, 123611369, 4785722304000, 45), (2, 5315288867, 205894825488000, 45), (2, 228557421281, 8853586262400000, 45), (2, 9827969115083, 380704318049616000, 45), (2, 135110101, 5220787968000, 49), (2, 6350174747, 245485800912000, 49), (2, 14027536016123, 542283355002576000, 49)] (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 sk_nil)))))))))))) 3 2874683 108766416000 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2874683 108766416000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near374 : Good 2 3084534859 119998361225600 39 NB :=
  (chkN_sound [] sk_nil 2 3084534859 119998361225600 39 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 4222728221971 164397754879072000 39 NB :=
  (chkN_sound [] sk_nil 2 4222728221971 164397754879072000 39 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 3417998087 132629767670400 43 NB :=
  (chkN_sound [] sk_nil 2 3417998087 132629767670400 43 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 140137921567 5440978326097600 43 NB :=
  (chkN_sound [] sk_nil 2 140137921567 5440978326097600 43 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 3584729701 138945470892800 45 NB :=
  (chkN_sound [] sk_nil 2 3584729701 138945470892800 45 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 154143377143 5977813100001600 45 NB :=
  (chkN_sound [] sk_nil 2 154143377143 5977813100001600 45 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 6628165217149 257049121151680000 45 NB :=
  (chkN_sound [] sk_nil 2 6628165217149 257049121151680000 45 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 3918192929 151576877337600 49 NB :=
  (chkN_sound [] sk_nil 2 3918192929 151576877337600 49 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 184155067663 7127271086478400 49 NB :=
  (chkN_sound [] sk_nil 2 184155067663 7127271086478400 49 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 234174551863 9040929162865600 55 NB :=
  (chkN_sound [] sk_nil 2 234174551863 9040929162865600 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near384 : Good 3 83365807 3157851611200 31 NB :=
  (good_split (chkN_sound [(2, 3084534859, 119998361225600, 39), (2, 4222728221971, 164397754879072000, 39), (2, 3417998087, 132629767670400, 43), (2, 140137921567, 5440978326097600, 43), (2, 3584729701, 138945470892800, 45), (2, 154143377143, 5977813100001600, 45), (2, 6628165217149, 257049121151680000, 45), (2, 3918192929, 151576877337600, 49), (2, 184155067663, 7127271086478400, 49), (2, 234174551863, 9040929162865600, 55)] (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 sk_nil)))))))))) 3 83365807 3157851611200 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 83365807 3157851611200 55 NB (by decide +kernel) rfl (by decide)))

private theorem near385 : Good 3 2417608403 91581322272000 31 NB :=
  (chkN_sound [] sk_nil 3 2417608403 91581322272000 31 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 3 70110643687 2655861971435200 31 NB :=
  (chkN_sound [] sk_nil 3 70110643687 2655861971435200 31 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 8683385530057 336033697210112000 43 NB :=
  (chkN_sound [] sk_nil 2 8683385530057 336033697210112000 43 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 132136291 5104770457600 45 NB :=
  (chkN_sound [] sk_nil 2 132136291 5104770457600 45 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 5681860513 219621147187200 45 NB :=
  (chkN_sound [] sk_nil 2 5681860513 219621147187200 45 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 244320002059 9443825346560000 45 NB :=
  (chkN_sound [] sk_nil 2 244320002059 9443825346560000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near391 : Good 3 3072937 116017510400 33 NB :=
  (good_split (chkN_sound [(2, 8683385530057, 336033697210112000, 43), (2, 132136291, 5104770457600, 45), (2, 5681860513, 219621147187200, 45), (2, 244320002059, 9443825346560000, 45)] (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 sk_nil)))) 3 3072937 116017510400 33 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3072937 116017510400 45 NB (by decide +kernel) rfl (by decide)))

private theorem near392 : Good 3 95261047 3600168369600 33 NB :=
  (chkN_sound [] sk_nil 3 95261047 3600168369600 33 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 3 2953092457 111608845004800 33 NB :=
  (chkN_sound [] sk_nil 3 2953092457 111608845004800 33 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 3 3667699 137770793600 39 NB :=
  (chkN_sound [] sk_nil 3 3667699 137770793600 39 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 3 4064207 152272982400 43 NB :=
  (chkN_sound [] sk_nil 3 4064207 152272982400 43 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 3 166632487 6246817825600 43 NB :=
  (chkN_sound [] sk_nil 3 166632487 6246817825600 43 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 3 4262461 159524076800 45 NB :=
  (chkN_sound [] sk_nil 3 4262461 159524076800 45 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 3 183285823 6863160849600 45 NB :=
  (chkN_sound [] sk_nil 3 183285823 6863160849600 45 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 3 7881290389 295119542080000 45 NB :=
  (chkN_sound [] sk_nil 3 7881290389 295119542080000 45 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 3 4658969 174026265600 49 NB :=
  (chkN_sound [] sk_nil 3 4658969 174026265600 49 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 3 218971543 8182860030400 49 NB :=
  (chkN_sound [] sk_nil 3 218971543 8182860030400 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near402 : Good 4 99127 3625547200 19 NB :=
  (good_split (chkN_sound [(3, 1883413, 72510944000, 21), (3, 35784847, 1381333483200, 21), (3, 679912093, 26248961728000, 21), (3, 12918329767, 498733898379200, 21), (3, 2279921, 87013132800, 25), (3, 52438183, 2004927601600, 25), (3, 1206078209, 46116960384000, 25), (3, 27739798807, 1060693714379200, 25), (3, 2874683, 108766416000, 31), (3, 83365807, 3157851611200, 31), (3, 2417608403, 91581322272000, 31), (3, 70110643687, 2655861971435200, 31)] (sk_cons near310 (sk_cons near323 (sk_cons near332 (sk_cons near335 (sk_cons near346 (sk_cons near357 (sk_cons near359 (sk_cons near360 (sk_cons near373 (sk_cons near384 (sk_cons near385 (sk_cons near386 sk_nil)))))))))))) 4 99127 3625547200 19 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 3072937, 116017510400, 33), (3, 95261047, 3600168369600, 33), (3, 2953092457, 111608845004800, 33), (3, 3667699, 137770793600, 39), (3, 4064207, 152272982400, 43), (3, 166632487, 6246817825600, 43), (3, 4262461, 159524076800, 45), (3, 183285823, 6863160849600, 45), (3, 7881290389, 295119542080000, 45), (3, 4658969, 174026265600, 49), (3, 218971543, 8182860030400, 49)] (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 sk_nil))))))))))) 4 99127 3625547200 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 99127 3625547200 49 NB (by decide +kernel) rfl (by decide))))

private theorem near403 : Good 2 2337315533 91236245760000 75 NB :=
  (chkN_sound [] sk_nil 2 2337315533 91236245760000 75 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 2529423659 98633779200000 81 NB :=
  (chkN_sound [] sk_nil 2 2529423659 98633779200000 81 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 253614744341 9876940064640000 91 NB :=
  (chkN_sound [] sk_nil 2 253614744341 9876940064640000 91 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 326615832221 12702797838720000 103 NB :=
  (chkN_sound [] sk_nil 2 326615832221 12702797838720000 103 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 3297856163 128223912960000 105 NB :=
  (chkN_sound [] sk_nil 2 3297856163 128223912960000 105 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 3489964289 135621446400000 111 NB :=
  (chkN_sound [] sk_nil 2 3489964289 135621446400000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near409 : Good 3 32018021 1232922240000 21 NB :=
  (good_split (chkN_sound [(2, 2337315533, 91236245760000, 75), (2, 2529423659, 98633779200000, 81), (2, 253614744341, 9876940064640000, 91), (2, 326615832221, 12702797838720000, 103), (2, 3297856163, 128223912960000, 105), (2, 3489964289, 135621446400000, 111)] (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 sk_nil)))))) 3 32018021 1232922240000 21 127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32018021 1232922240000 127 NB (by decide +kernel) rfl (by decide)))

private theorem near410 : Good 3 11558505581 446317850880000 21 NB :=
  (chkN_sound [] sk_nil 3 11558505581 446317850880000 21 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 3 52239929 1972675584000 33 NB :=
  (chkN_sound [] sk_nil 3 52239929 1972675584000 33 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 4 1685159 61646112000 19 NB :=
  (chkN_sound [(3, 32018021, 1232922240000, 21), (3, 11558505581, 446317850880000, 21), (3, 52239929, 1972675584000, 33)] (sk_cons near409 (sk_cons near410 (sk_cons near411 sk_nil))) 4 1685159 61646112000 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 2 25582398779 1006075885056000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 25582398779 1006075885056000 49 1321 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25582398779 1006075885056000 1321 NB (by decide +kernel) rfl (by decide)))

private theorem near414 : Good 2 39734364061 1551033656128000 75 NB :=
  (chkN_sound [] sk_nil 2 39734364061 1551033656128000 75 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 43000202203 1676793141760000 81 NB :=
  (chkN_sound [] sk_nil 2 43000202203 1676793141760000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near416 : Good 3 544306357 20959914272000 21 NB :=
  (good_split (chkN_sound [(2, 25582398779, 1006075885056000, 49), (2, 39734364061, 1551033656128000, 75), (2, 43000202203, 1676793141760000, 81)] (sk_cons near413 (sk_cons near414 (sk_cons near415 sk_nil))) 3 544306357 20959914272000 21 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 544306357 20959914272000 87 NB (by decide +kernel) rfl (by decide)))

private theorem near417 : Good 3 10341820783 399286366881600 21 NB :=
  (chkN_sound [] sk_nil 3 10341820783 399286366881600 21 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 30968166943 1207291062067200 49 NB :=
  (chkN_sound [] sk_nil 2 30968166943 1207291062067200 49 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 1455503846321 56767831814284800 49 NB :=
  (chkN_sound [] sk_nil 2 1455503846321 56767831814284800 49 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 1850842147721 72009881472883200 55 NB :=
  (chkN_sound [] sk_nil 2 1850842147721 72009881472883200 55 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 38874932971 1509113827584000 61 NB :=
  (chkN_sound [] sk_nil 2 38874932971 1509113827584000 61 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 2293621045289 89062867724582400 61 NB :=
  (chkN_sound [] sk_nil 2 2293621045289 89062867724582400 61 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 3321500628929 128601650007283200 73 NB :=
  (chkN_sound [] sk_nil 2 3321500628929 128601650007283200 73 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 48099493337 1861240387353600 75 NB :=
  (chkN_sound [] sk_nil 2 48099493337 1861240387353600 75 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 3511263013601 135895700173939200 75 NB :=
  (chkN_sound [] sk_nil 2 3511263013601 135895700173939200 75 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 52052876351 2012151770112000 81 NB :=
  (chkN_sound [] sk_nil 2 52052876351 2012151770112000 81 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 4539142597241 175384178662387200 85 NB :=
  (chkN_sound [] sk_nil 2 4539142597241 175384178662387200 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near428 : Good 3 658897169 25151897126400 25 NB :=
  (good_split (chkN_sound [(2, 30968166943, 1207291062067200, 49), (2, 1455503846321, 56767831814284800, 49), (2, 1850842147721, 72009881472883200, 55), (2, 38874932971, 1509113827584000, 61), (2, 2293621045289, 89062867724582400, 61), (2, 3321500628929, 128601650007283200, 73), (2, 48099493337, 1861240387353600, 75), (2, 3511263013601, 135895700173939200, 75), (2, 52052876351, 2012151770112000, 81), (2, 4539142597241, 175384178662387200, 85)] (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 sk_nil)))))))))) 3 658897169 25151897126400 25 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 658897169 25151897126400 85 NB (by decide +kernel) rfl (by decide)))

private theorem near429 : Good 3 15154634887 579541629620800 25 NB :=
  (chkN_sound [] sk_nil 3 15154634887 579541629620800 25 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 39046819189 1509113827584000 49 NB :=
  (chkN_sound [] sk_nil 2 39046819189 1509113827584000 49 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 1835200501883 70959789767856000 49 NB :=
  (chkN_sound [] sk_nil 2 1835200501883 70959789767856000 49 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 2333670534083 90012351841104000 55 NB :=
  (chkN_sound [] sk_nil 2 2333670534083 90012351841104000 55 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 49016219833 1886392284480000 61 NB :=
  (chkN_sound [] sk_nil 2 49016219833 1886392284480000 61 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 2891956970147 111328584655728000 61 NB :=
  (chkN_sound [] sk_nil 2 2891956970147 111328584655728000 61 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 4187979053867 160752062509104000 73 NB :=
  (chkN_sound [] sk_nil 2 4187979053867 160752062509104000 73 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 3 830783387 31439871408000 31 NB :=
  (chkN_sound [(2, 39046819189, 1509113827584000, 49), (2, 1835200501883, 70959789767856000, 49), (2, 2333670534083, 90012351841104000, 55), (2, 49016219833, 1886392284480000, 61), (2, 2891956970147, 111328584655728000, 61), (2, 4187979053867, 160752062509104000, 73)] (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 sk_nil)))))) 3 830783387 31439871408000 31 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 3 24092718223 912804266545600 31 NB :=
  (chkN_sound [] sk_nil 3 24092718223 912804266545600 31 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 3091402278433 118750490299443200 61 NB :=
  (chkN_sound [] sk_nil 2 3091402278433 118750490299443200 61 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 3 888078793 33535862835200 33 NB :=
  (chkN_sound [(2, 3091402278433, 118750490299443200, 61)] (sk_cons near438 sk_nil) 3 888078793 33535862835200 33 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 3 1231851229 46111811398400 45 NB :=
  (chkN_sound [] sk_nil 3 1231851229 46111811398400 45 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 3 52969602847 1983855885844800 45 NB :=
  (chkN_sound [] sk_nil 3 52969602847 1983855885844800 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near442 : Good 4 28647703 1047995713600 19 NB :=
  (good_split (chkN_sound [(3, 544306357, 20959914272000, 21), (3, 10341820783, 399286366881600, 21), (3, 658897169, 25151897126400, 25), (3, 15154634887, 579541629620800, 25), (3, 830783387, 31439871408000, 31), (3, 24092718223, 912804266545600, 31), (3, 888078793, 33535862835200, 33), (3, 1231851229, 46111811398400, 45), (3, 52969602847, 1983855885844800, 45)] (sk_cons near416 (sk_cons near417 (sk_cons near428 (sk_cons near429 (sk_cons near436 (sk_cons near437 (sk_cons near439 (sk_cons near440 (sk_cons near441 sk_nil))))))))) 4 28647703 1047995713600 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 28647703 1047995713600 49 NB (by decide +kernel) rfl (by decide)))

private theorem near443 : Good 4 8279186167 302870973803200 19 NB :=
  (chkN_sound [] sk_nil 4 8279186167 302870973803200 19 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 4 140746164839 5148806566464000 19 NB :=
  (chkN_sound [] sk_nil 4 140746164839 5148806566464000 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near445 : Good 2 1303654163 51295123962720 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 1303654163 51295123962720 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1303654163 51295123962720 1763 2871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1303654163 51295123962720 2871 3847 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1303654163 51295123962720 3847 NB (by decide +kernel) rfl (by decide)))))

private theorem near446 : Good 2 33347489 1309916108160 45 NB :=
  (chkN_sound [] sk_nil 2 33347489 1309916108160 45 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 61659507161 2423344800096000 45 NB :=
  (chkN_sound [] sk_nil 2 61659507161 2423344800096000 45 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 56613179 2203040727360 75 NB :=
  (chkN_sound [] sk_nil 2 56613179 2203040727360 75 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 301691630891 11742207076828800 75 NB :=
  (chkN_sound [] sk_nil 2 301691630891 11742207076828800 75 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 61266317 2381665651200 81 NB :=
  (chkN_sound [] sk_nil 2 61266317 2381665651200 81 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 382363084397 14866356994790400 81 NB :=
  (chkN_sound [] sk_nil 2 382363084397 14866356994790400 81 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 6142917683 238494044147040 91 NB :=
  (chkN_sound [] sk_nil 2 6142917683 238494044147040 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near453 : Good 3 775523 29770820640 21 NB :=
  (good_split (chkN_sound [(2, 1303654163, 51295123962720, 43), (2, 33347489, 1309916108160, 45), (2, 61659507161, 2423344800096000, 45), (2, 56613179, 2203040727360, 75), (2, 301691630891, 11742207076828800, 75), (2, 61266317, 2381665651200, 81), (2, 382363084397, 14866356994790400, 81), (2, 6142917683, 238494044147040, 91)] (sk_cons near445 (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 sk_nil)))))))) 3 775523 29770820640 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 775523 29770820640 91 NB (by decide +kernel) rfl (by decide)))

private theorem near454 : Good 3 279963803 10777037071680 21 NB :=
  (chkN_sound [] sk_nil 3 279963803 10777037071680 21 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 3 11422270097 435489052862952 25 NB :=
  (chkN_sound [] sk_nil 3 11422270097 435489052862952 25 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 3 34327097 1296519238872 31 NB :=
  (chkN_sound [] sk_nil 3 34327097 1296519238872 31 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 3 1265327 47633313024 33 NB :=
  (chkN_sound [] sk_nil 3 1265327 47633313024 33 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 3 37695356657 1420522149542760 33 NB :=
  (chkN_sound [] sk_nil 3 37695356657 1420522149542760 33 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 3 1510229 56564559216 39 NB :=
  (chkN_sound [] sk_nil 3 1510229 56564559216 39 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 3 2067503501 77493446125920 39 NB :=
  (chkN_sound [] sk_nil 3 2067503501 77493446125920 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near461 : Good 4 40817 1488541032 19 NB :=
  (good_split (chkN_sound [(3, 775523, 29770820640, 21), (3, 279963803, 10777037071680, 21), (3, 11422270097, 435489052862952, 25), (3, 34327097, 1296519238872, 31), (3, 1265327, 47633313024, 33), (3, 37695356657, 1420522149542760, 33), (3, 1510229, 56564559216, 39), (3, 2067503501, 77493446125920, 39)] (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 sk_nil)))))))) 4 40817 1488541032 19 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 40817 1488541032 41 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near462 : Good 2 619642877 24372378497280 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 619642877 24372378497280 49 1413 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 619642877 24372378497280 1413 2085 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 619642877 24372378497280 2085 NB (by decide +kernel) rfl (by decide))))

private theorem near463 : Good 2 29123215219 1146009547257520 49 NB :=
  (chkN_sound [] sk_nil 2 29123215219 1146009547257520 49 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 37033549819 1453710825785680 55 NB :=
  (chkN_sound [] sk_nil 2 37033549819 1453710825785680 55 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 777849569 30465473121600 61 NB :=
  (chkN_sound [] sk_nil 2 777849569 30465473121600 61 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 962424043 37574083516640 75 NB :=
  (chkN_sound [] sk_nil 2 962424043 37574083516640 75 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 70256955139 2743415854600080 75 NB :=
  (chkN_sound [] sk_nil 2 70256955139 2743415854600080 75 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 1041527389 40620630828800 81 NB :=
  (chkN_sound [] sk_nil 2 1041527389 40620630828800 81 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 1094262953 42651662370240 85 NB :=
  (chkN_sound [] sk_nil 2 1094262953 42651662370240 85 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 1173366299 45698209682400 91 NB :=
  (chkN_sound [] sk_nil 2 1173366299 45698209682400 91 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 2 104429600611 4067648419618960 91 NB :=
  (chkN_sound [] sk_nil 2 104429600611 4067648419618960 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near472 : Good 3 13183891 507757885360 21 NB :=
  (good_split (chkN_sound [(2, 619642877, 24372378497280, 49), (2, 29123215219, 1146009547257520, 49), (2, 37033549819, 1453710825785680, 55), (2, 777849569, 30465473121600, 61), (2, 962424043, 37574083516640, 75), (2, 70256955139, 2743415854600080, 75), (2, 1041527389, 40620630828800, 81), (2, 1094262953, 42651662370240, 85), (2, 1173366299, 45698209682400, 91), (2, 104429600611, 4067648419618960, 91)] (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 (sk_cons near471 sk_nil)))))))))) 3 13183891 507757885360 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13183891 507757885360 91 NB (by decide +kernel) rfl (by decide)))

private theorem near473 : Good 2 14779141811 580367262966480 61 NB :=
  (chkN_sound [] sk_nil 2 14779141811 580367262966480 61 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 1984162411609 77488702393741188 91 NB :=
  (chkN_sound [] sk_nil 2 1984162411609 77488702393741188 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near475 : Good 3 250493929 9672787716108 21 NB :=
  (good_split (chkN_sound [(2, 14779141811, 580367262966480, 61), (2, 1984162411609, 77488702393741188, 91)] (sk_cons near473 (sk_cons near474 sk_nil)) 3 250493929 9672787716108 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 250493929 9672787716108 91 NB (by decide +kernel) rfl (by decide)))

private theorem near476 : Good 2 375991387429 14704668360025600 81 NB :=
  (chkN_sound [] sk_nil 2 375991387429 14704668360025600 81 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 395028926033 15439901778026880 85 NB :=
  (chkN_sound [] sk_nil 2 395028926033 15439901778026880 85 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 423585233939 16542751905028800 91 NB :=
  (chkN_sound [] sk_nil 2 423585233939 16542751905028800 91 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 490216619053 19116068868033280 105 NB :=
  (chkN_sound [] sk_nil 2 490216619053 19116068868033280 105 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 518772926959 20218918995035200 111 NB :=
  (chkN_sound [] sk_nil 2 518772926959 20218918995035200 111 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 623479389281 24262702794042240 133 NB :=
  (chkN_sound [] sk_nil 2 623479389281 24262702794042240 133 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 652035697187 25365552921044160 139 NB :=
  (chkN_sound [] sk_nil 2 652035697187 25365552921044160 139 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 661554466489 25733169630044800 141 NB :=
  (chkN_sound [] sk_nil 2 661554466489 25733169630044800 141 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 709148312999 27571253175048000 151 NB :=
  (chkN_sound [] sk_nil 2 709148312999 27571253175048000 151 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 3 4759384651 183808354500320 21 NB :=
  (chkN_sound [(2, 375991387429, 14704668360025600, 81), (2, 395028926033, 15439901778026880, 85), (2, 423585233939, 16542751905028800, 91), (2, 490216619053, 19116068868033280, 105), (2, 518772926959, 20218918995035200, 111), (2, 623479389281, 24262702794042240, 133), (2, 652035697187, 25365552921044160, 139), (2, 661554466489, 25733169630044800, 141), (2, 709148312999, 27571253175048000, 151)] (sk_cons near476 (sk_cons near477 (sk_cons near478 (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 (sk_cons near483 (sk_cons near484 sk_nil))))))))) 3 4759384651 183808354500320 21 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 590499539 23153759572416 39 NB :=
  (chkN_sound [] sk_nil 2 590499539 23153759572416 39 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 29509017503 1153422812383776 45 NB :=
  (chkN_sound [] sk_nil 2 29509017503 1153422812383776 45 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 750094009 29246854196736 49 NB :=
  (chkN_sound [] sk_nil 2 750094009 29246854196736 49 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 35254418423 1375211456709024 49 NB :=
  (chkN_sound [] sk_nil 2 35254418423 1375211456709024 49 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 44830086623 1744452990942816 55 NB :=
  (chkN_sound [] sk_nil 2 44830086623 1744452990942816 55 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 941607373 36558567745920 61 NB :=
  (chkN_sound [] sk_nil 2 941607373 36558567745920 61 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 55554835007 2157564806471712 61 NB :=
  (chkN_sound [] sk_nil 2 55554835007 2157564806471712 61 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 3277735265413 127296932891293440 61 NB :=
  (chkN_sound [] sk_nil 2 3277735265413 127296932891293440 61 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 80451572327 3115399281414816 73 NB :=
  (chkN_sound [] sk_nil 2 80451572327 3115399281414816 73 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 1165039631 45088900219968 75 NB :=
  (chkN_sound [] sk_nil 2 1165039631 45088900219968 75 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 85047893063 3292099025520096 75 NB :=
  (chkN_sound [] sk_nil 2 85047893063 3292099025520096 75 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 6208496193599 240323838172429440 75 NB :=
  (chkN_sound [] sk_nil 2 6208496193599 240323838172429440 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near498 : Good 3 15959447 609309462432 25 NB :=
  (good_split (chkN_sound [(2, 590499539, 23153759572416, 39), (2, 29509017503, 1153422812383776, 45), (2, 750094009, 29246854196736, 49), (2, 35254418423, 1375211456709024, 49), (2, 44830086623, 1744452990942816, 55), (2, 941607373, 36558567745920, 61), (2, 55554835007, 2157564806471712, 61), (2, 3277735265413, 127296932891293440, 61), (2, 80451572327, 3115399281414816, 73), (2, 1165039631, 45088900219968, 75), (2, 85047893063, 3292099025520096, 75), (2, 6208496193599, 240323838172429440, 75)] (sk_cons near486 (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 (sk_cons near492 (sk_cons near493 (sk_cons near494 (sk_cons near495 (sk_cons near496 (sk_cons near497 sk_nil)))))))))))) 3 15959447 609309462432 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15959447 609309462432 75 NB (by decide +kernel) rfl (by decide)))

private theorem near499 : Good 2 13581489397 533501210147752 39 NB :=
  (chkN_sound [] sk_nil 2 13581489397 533501210147752 39 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 810851623729 31687163981670428 49 NB :=
  (chkN_sound [] sk_nil 2 810851623729 31687163981670428 49 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 1277761205161 49713889082452364 61 NB :=
  (chkN_sound [] sk_nil 2 1277761205161 49713889082452364 61 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 1850386163521 71783991775933052 73 NB :=
  (chkN_sound [] sk_nil 2 1850386163521 71783991775933052 73 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 2 26795911513 1038923409235096 75 NB :=
  (chkN_sound [] sk_nil 2 26795911513 1038923409235096 75 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 1956101540449 75855448379692212 75 NB :=
  (chkN_sound [] sk_nil 2 1956101540449 75855448379692212 75 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 2528726498809 97897472062112492 85 NB :=
  (chkN_sound [] sk_nil 2 2528726498809 97897472062112492 85 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 2907539932801 112470478802464244 91 NB :=
  (chkN_sound [] sk_nil 2 2907539932801 112470478802464244 91 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 3453736046929 133473579075649428 99 NB :=
  (chkN_sound [] sk_nil 2 3453736046929 133473579075649428 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near508 : Good 3 367067281 14039505530204 25 NB :=
  (good_split (chkN_sound [(2, 13581489397, 533501210147752, 39), (2, 810851623729, 31687163981670428, 49), (2, 1277761205161, 49713889082452364, 61), (2, 1850386163521, 71783991775933052, 73), (2, 26795911513, 1038923409235096, 75), (2, 1956101540449, 75855448379692212, 75), (2, 2528726498809, 97897472062112492, 85), (2, 2907539932801, 112470478802464244, 91), (2, 3453736046929, 133473579075649428, 99)] (sk_cons near499 (sk_cons near500 (sk_cons near501 (sk_cons near502 (sk_cons near503 (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 sk_nil))))))))) 3 367067281 14039505530204 25 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 367067281 14039505530204 99 NB (by decide +kernel) rfl (by decide)))

private theorem near509 : Good 3 8442547463 322934015088960 25 NB :=
  (chkN_sound [] sk_nil 3 8442547463 322934015088960 25 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 2 744542897 28942199465520 39 NB :=
  (chkN_sound [] sk_nil 2 744542897 28942199465520 39 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 2 1019279225993 39650813267762400 39 NB :=
  (chkN_sound [] sk_nil 2 1019279225993 39650813267762400 39 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 2 33826394861 1312300254712920 43 NB :=
  (chkN_sound [] sk_nil 2 33826394861 1312300254712920 43 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 2 865279583 33512020433760 45 NB :=
  (chkN_sound [] sk_nil 2 865279583 33512020433760 45 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 2 37207022069 1441778515479720 45 NB :=
  (chkN_sound [] sk_nil 2 37207022069 1441778515479720 45 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 2 945770707 36558567745920 49 NB :=
  (chkN_sound [] sk_nil 2 945770707 36558567745920 49 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 2 44451223229 1719014320886280 49 NB :=
  (chkN_sound [] sk_nil 2 44451223229 1719014320886280 49 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 2 56524891829 2180566238678520 55 NB :=
  (chkN_sound [] sk_nil 2 56524891829 2180566238678520 55 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 2 1187244079 45698209682400 61 NB :=
  (chkN_sound [] sk_nil 2 1187244079 45698209682400 61 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 70047400661 2696956008089640 61 NB :=
  (chkN_sound [] sk_nil 2 70047400661 2696956008089640 61 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 4132796638999 159121166114116800 61 NB :=
  (chkN_sound [] sk_nil 2 4132796638999 159121166114116800 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near521 : Good 3 20122781 761636828040 31 NB :=
  (good_split (chkN_sound [(2, 744542897, 28942199465520, 39), (2, 1019279225993, 39650813267762400, 39), (2, 33826394861, 1312300254712920, 43), (2, 865279583, 33512020433760, 45), (2, 37207022069, 1441778515479720, 45), (2, 945770707, 36558567745920, 49), (2, 44451223229, 1719014320886280, 49), (2, 56524891829, 2180566238678520, 55), (2, 1187244079, 45698209682400, 61), (2, 70047400661, 2696956008089640, 61), (2, 4132796638999, 159121166114116800, 61)] (sk_cons near510 (sk_cons near511 (sk_cons near512 (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 sk_nil))))))))))) 3 20122781 761636828040 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20122781 761636828040 61 NB (by decide +kernel) rfl (by decide)))

private theorem near522 : Good 2 23925986609 928739948111976 43 NB :=
  (chkN_sound [] sk_nil 2 23925986609 928739948111976 43 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 2 980965450969 38100450728498444 43 NB :=
  (chkN_sound [] sk_nil 2 980965450969 38100450728498444 43 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 25093107907 972965659926832 45 NB :=
  (chkN_sound [] sk_nil 2 25093107907 972965659926832 45 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 1079003640001 41859636232761204 45 NB :=
  (chkN_sound [] sk_nil 2 1079003640001 41859636232761204 45 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 27427350503 1061417083556544 49 NB :=
  (chkN_sound [] sk_nil 2 27427350503 1061417083556544 49 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 1289085473641 49908715783064996 49 NB :=
  (chkN_sound [] sk_nil 2 1289085473641 49908715783064996 49 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 2 1639221863041 63309106462966364 55 NB :=
  (chkN_sound [] sk_nil 2 1639221863041 63309106462966364 55 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 2 34430078291 1326771354445680 61 NB :=
  (chkN_sound [] sk_nil 2 34430078291 1326771354445680 61 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 2031374619169 78301622768202548 61 NB :=
  (chkN_sound [] sk_nil 2 2031374619169 78301622768202548 61 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 2 41432806079 1592125625334816 73 NB :=
  (chkN_sound [] sk_nil 2 41432806079 1592125625334816 73 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 2 2941729231609 113063032254679364 73 NB :=
  (chkN_sound [] sk_nil 2 2941729231609 113063032254679364 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near533 : Good 3 583560649 22112855907428 31 NB :=
  (good_split (chkN_sound [(2, 23925986609, 928739948111976, 43), (2, 980965450969, 38100450728498444, 43), (2, 25093107907, 972965659926832, 45), (2, 1079003640001, 41859636232761204, 45), (2, 27427350503, 1061417083556544, 49), (2, 1289085473641, 49908715783064996, 49), (2, 1639221863041, 63309106462966364, 55), (2, 34430078291, 1326771354445680, 61), (2, 2031374619169, 78301622768202548, 61), (2, 41432806079, 1592125625334816, 73), (2, 2941729231609, 113063032254679364, 73)] (sk_cons near522 (sk_cons near523 (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 (sk_cons near532 sk_nil))))))))))) 3 583560649 22112855907428 31 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 583560649 22112855907428 73 NB (by decide +kernel) rfl (by decide)))

private theorem near534 : Good 3 16923258821 641298209209680 31 NB :=
  (chkN_sound [] sk_nil 3 16923258821 641298209209680 31 NB (by decide +kernel) rfl (by decide))

private theorem near535 : Good 2 924954037 35746155129344 45 NB :=
  (chkN_sound [] sk_nil 2 924954037 35746155129344 45 NB (by decide +kernel) rfl (by decide))

private theorem near536 : Good 2 1710240014413 66130386989286400 45 NB :=
  (chkN_sound [] sk_nil 2 1710240014413 66130386989286400 45 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 1010996273 38995805595648 49 NB :=
  (chkN_sound [] sk_nil 2 1010996273 38995805595648 49 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 47516824831 1833615275612032 49 NB :=
  (chkN_sound [] sk_nil 2 47516824831 1833615275612032 49 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 2 60423160231 2325937321257088 55 NB :=
  (chkN_sound [] sk_nil 2 60423160231 2325937321257088 55 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 2 1269122981 48744756994560 61 NB :=
  (chkN_sound [] sk_nil 2 1269122981 48744756994560 61 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 2 74878255879 2876753075295616 61 NB :=
  (chkN_sound [] sk_nil 2 74878255879 2876753075295616 61 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 2 4417817096861 169729243855057920 61 NB :=
  (chkN_sound [] sk_nil 2 4417817096861 169729243855057920 61 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 1527249689 58493708393472 73 NB :=
  (chkN_sound [] sk_nil 2 1527249689 58493708393472 73 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 108434727919 4153865708553088 73 NB :=
  (chkN_sound [] sk_nil 2 108434727919 4153865708553088 73 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 3 21510559 812412616576 33 NB :=
  (chkN_sound [(2, 924954037, 35746155129344, 45), (2, 1710240014413, 66130386989286400, 45), (2, 1010996273, 38995805595648, 49), (2, 47516824831, 1833615275612032, 49), (2, 60423160231, 2325937321257088, 55), (2, 1269122981, 48744756994560, 61), (2, 74878255879, 2876753075295616, 61), (2, 4417817096861, 169729243855057920, 61), (2, 1527249689, 58493708393472, 73), (2, 108434727919, 4153865708553088, 73)] (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 (sk_cons near540 (sk_cons near541 (sk_cons near542 (sk_cons near543 (sk_cons near544 sk_nil)))))))))) 3 21510559 812412616576 33 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 3 666827329 25210179008124 33 NB :=
  (chkN_sound [] sk_nil 3 666827329 25210179008124 33 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 3 25673893 964739982184 39 NB :=
  (chkN_sound [] sk_nil 3 25673893 964739982184 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near548 : Good 4 693889 25387894268 19 NB :=
  (good_split (chkN_sound [(3, 13183891, 507757885360, 21), (3, 250493929, 9672787716108, 21), (3, 4759384651, 183808354500320, 21), (3, 15959447, 609309462432, 25), (3, 367067281, 14039505530204, 25), (3, 8442547463, 322934015088960, 25), (3, 20122781, 761636828040, 31), (3, 583560649, 22112855907428, 31), (3, 16923258821, 641298209209680, 31), (3, 21510559, 812412616576, 33), (3, 666827329, 25210179008124, 33)] (sk_cons near472 (sk_cons near475 (sk_cons near485 (sk_cons near498 (sk_cons near508 (sk_cons near509 (sk_cons near521 (sk_cons near533 (sk_cons near534 (sk_cons near545 (sk_cons near546 sk_nil))))))))))) 4 693889 25387894268 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 25673893, 964739982184, 39)] (sk_cons near547 sk_nil) 4 693889 25387894268 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near549 : Good 3 224126147 8633537985600 21 NB :=
  (good_split (chkN_sound [] sk_nil 3 224126147 8633537985600 21 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 224126147 8633537985600 111 NB (by decide +kernel) rfl (by decide)))

private theorem near550 : Good 4 11796113 431676899280 19 NB :=
  (chkN_sound [(3, 224126147, 8633537985600, 21)] (sk_cons near549 sk_nil) 4 11796113 431676899280 19 NB (by decide +kernel) rfl (by decide))

private theorem near551 : Good 2 278140548427 10861113177036320 75 NB :=
  (chkN_sound [] sk_nil 2 278140548427 10861113177036320 75 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 301001415421 11741743975174400 81 NB :=
  (chkN_sound [] sk_nil 2 301001415421 11741743975174400 81 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 316241993417 12328831173933120 85 NB :=
  (chkN_sound [] sk_nil 2 316241993417 12328831173933120 85 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 2 392444883397 15264267167726720 105 NB :=
  (chkN_sound [] sk_nil 2 392444883397 15264267167726720 105 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 415305750391 16144897965864800 111 NB :=
  (chkN_sound [] sk_nil 2 415305750391 16144897965864800 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near556 : Good 3 3810144499 146771799689680 21 NB :=
  (good_split (chkN_sound [(2, 278140548427, 10861113177036320, 75), (2, 301001415421, 11741743975174400, 81), (2, 316241993417, 12328831173933120, 85), (2, 392444883397, 15264267167726720, 105), (2, 415305750391, 16144897965864800, 111)] (sk_cons near551 (sk_cons near552 (sk_cons near553 (sk_cons near554 (sk_cons near555 sk_nil))))) 3 3810144499 146771799689680 21 117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3810144499 146771799689680 117 NB (by decide +kernel) rfl (by decide)))

private theorem near557 : Good 2 170654366771 6692794065849408 39 NB :=
  (chkN_sound [] sk_nil 2 170654366771 6692794065849408 39 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 3 4612280183 176126159627616 25 NB :=
  (chkN_sound [(2, 170654366771, 6692794065849408, 39)] (sk_cons near557 sk_nil) 3 4612280183 176126159627616 25 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 3 5815483709 220157699534520 31 NB :=
  (chkN_sound [] sk_nil 3 5815483709 220157699534520 31 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 3 192713098081 7287219854592612 33 NB :=
  (chkN_sound [] sk_nil 3 192713098081 7287219854592612 33 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 3 7419755077 278866419410392 39 NB :=
  (chkN_sound [] sk_nil 3 7419755077 278866419410392 39 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 3 274530937849 10325396108168988 39 NB :=
  (chkN_sound [] sk_nil 3 274530937849 10325396108168988 39 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 3 8221890761 308220779348328 43 NB :=
  (chkN_sound [] sk_nil 3 8221890761 308220779348328 43 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 3 337097521201 12644390543265932 43 NB :=
  (chkN_sound [] sk_nil 3 337097521201 12644390543265932 43 NB (by decide +kernel) rfl (by decide))

private theorem near565 : Good 3 8622958603 322897959317296 45 NB :=
  (chkN_sound [] sk_nil 3 8622958603 322897959317296 45 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 3 370787219929 13891950840628212 45 NB :=
  (chkN_sound [] sk_nil 3 370787219929 13891950840628212 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near567 : Good 4 200533921 7338589984484 19 NB :=
  (good_split (chkN_sound [(3, 3810144499, 146771799689680, 21), (3, 4612280183, 176126159627616, 25), (3, 5815483709, 220157699534520, 31), (3, 192713098081, 7287219854592612, 33), (3, 7419755077, 278866419410392, 39), (3, 274530937849, 10325396108168988, 39), (3, 8221890761, 308220779348328, 43), (3, 337097521201, 12644390543265932, 43), (3, 8622958603, 322897959317296, 45), (3, 370787219929, 13891950840628212, 45)] (sk_cons near556 (sk_cons near558 (sk_cons near559 (sk_cons near560 (sk_cons near561 (sk_cons near562 (sk_cons near563 (sk_cons near564 (sk_cons near565 (sk_cons near566 sk_nil)))))))))) 4 200533921 7338589984484 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 200533921 7338589984484 45 NB (by decide +kernel) rfl (by decide)))

private theorem near568 : Good 4 57954303169 2120853994056908 19 NB :=
  (chkN_sound [] sk_nil 4 57954303169 2120853994056908 19 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 8155277417 315638398969344 75 NB :=
  (chkN_sound [] sk_nil 2 8155277417 315638398969344 75 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 8825574191 341230701588480 81 NB :=
  (chkN_sound [] sk_nil 2 8825574191 341230701588480 81 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 769612412681 29742521027205888 85 NB :=
  (chkN_sound [] sk_nil 2 769612412681 29742521027205888 85 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 884903457809 34169989380316416 91 NB :=
  (chkN_sound [] sk_nil 2 884903457809 34169989380316416 91 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 3 111716129 4265383769856 25 NB :=
  (chkN_sound [(2, 8155277417, 315638398969344, 75), (2, 8825574191, 341230701588480, 81), (2, 769612412681, 29742521027205888, 85), (2, 884903457809, 34169989380316416, 91)] (sk_cons near569 (sk_cons near570 (sk_cons near571 (sk_cons near572 sk_nil)))) 3 111716129 4265383769856 25 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 2 95070425779 3734698939156416 39 NB :=
  (chkN_sound [] sk_nil 2 95070425779 3734698939156416 39 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 3 2569470967 98281551030432 25 NB :=
  (chkN_sound [(2, 95070425779, 3734698939156416, 39)] (sk_cons near574 sk_nil) 3 2569470967 98281551030432 25 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 3 140859467 5331729712320 31 NB :=
  (chkN_sound [] sk_nil 3 140859467 5331729712320 31 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 3 4084924543 154797885981024 31 NB :=
  (chkN_sound [] sk_nil 3 4084924543 154797885981024 31 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 3 150573913 5687178359808 33 NB :=
  (chkN_sound [] sk_nil 3 150573913 5687178359808 33 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 4 4857223 177724323744 19 NB :=
  (chkN_sound [(3, 111716129, 4265383769856, 25), (3, 2569470967, 98281551030432, 25), (3, 140859467, 5331729712320, 31), (3, 4084924543, 154797885981024, 31), (3, 150573913, 5687178359808, 33)] (sk_cons near573 (sk_cons near575 (sk_cons near576 (sk_cons near577 (sk_cons near578 sk_nil))))) 4 4857223 177724323744 19 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 4 1403737447 51372749880672 19 NB :=
  (chkN_sound [] sk_nil 4 1403737447 51372749880672 19 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 2 1634026961 64189630581120 45 NB :=
  (chkN_sound [] sk_nil 2 1634026961 64189630581120 45 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 2 132280182587 5165806406539680 61 NB :=
  (chkN_sound [] sk_nil 2 132280182587 5165806406539680 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near583 : Good 3 38000627 1458855240480 21 NB :=
  (good_split (chkN_sound [(2, 1634026961, 64189630581120, 45), (2, 132280182587, 5165806406539680, 61)] (sk_cons near581 (sk_cons near582 sk_nil)) 3 38000627 1458855240480 21 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38000627 1458855240480 69 NB (by decide +kernel) rfl (by decide)))

private theorem near584 : Good 3 74001221 2771824956912 39 NB :=
  (chkN_sound [] sk_nil 3 74001221 2771824956912 39 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 3 101307671549 3797400190969440 39 NB :=
  (chkN_sound [] sk_nil 3 101307671549 3797400190969440 39 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 3 3362055473 125680378967352 43 NB :=
  (chkN_sound [] sk_nil 3 3362055473 125680378967352 43 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 3 159016623731 5937540828753600 45 NB :=
  (chkN_sound [] sk_nil 3 159016623731 5937540828753600 45 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 3 4418072897 164631813888168 49 NB :=
  (chkN_sound [] sk_nil 3 4418072897 164631813888168 49 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 4 2000033 72942762024 19 NB :=
  (chkN_sound [(3, 38000627, 1458855240480, 21), (3, 74001221, 2771824956912, 39), (3, 101307671549, 3797400190969440, 39), (3, 3362055473, 125680378967352, 43), (3, 159016623731, 5937540828753600, 45), (3, 4418072897, 164631813888168, 49)] (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 (sk_cons near587 (sk_cons near588 sk_nil)))))) 4 2000033 72942762024 19 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 30362500973 1194316156872960 49 NB :=
  (chkN_sound [] sk_nil 2 30362500973 1194316156872960 49 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 47158778107 1841237408512480 75 NB :=
  (chkN_sound [] sk_nil 2 47158778107 1841237408512480 75 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 51034842061 1990526928121600 81 NB :=
  (chkN_sound [] sk_nil 2 51034842061 1990526928121600 81 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 57494948651 2239342794136800 91 NB :=
  (chkN_sound [] sk_nil 2 57494948651 2239342794136800 91 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 2 66539097877 2587685006558080 105 NB :=
  (chkN_sound [] sk_nil 2 66539097877 2587685006558080 105 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 2 70415161831 2736974526167200 111 NB :=
  (chkN_sound [] sk_nil 2 70415161831 2736974526167200 111 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 2 82043353693 3184843084994560 129 NB :=
  (chkN_sound [] sk_nil 2 82043353693 3184843084994560 129 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 3 646010659 24881586601520 21 NB :=
  (chkN_sound [(2, 30362500973, 1194316156872960, 49), (2, 47158778107, 1841237408512480, 75), (2, 51034842061, 1990526928121600, 81), (2, 57494948651, 2239342794136800, 91), (2, 66539097877, 2587685006558080, 105), (2, 70415161831, 2736974526167200, 111), (2, 82043353693, 3184843084994560, 129)] (sk_cons near590 (sk_cons near591 (sk_cons near592 (sk_cons near593 (sk_cons near594 (sk_cons near595 (sk_cons near596 sk_nil))))))) 3 646010659 24881586601520 21 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 3 12274202521 473994224758956 21 NB :=
  (chkN_sound [] sk_nil 3 12274202521 473994224758956 21 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 2 36754606441 1433179388247552 49 NB :=
  (chkN_sound [] sk_nil 2 36754606441 1433179388247552 49 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 2 1727466502727 67389289151556768 49 NB :=
  (chkN_sound [] sk_nil 2 1727466502727 67389289151556768 49 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 2 2196674244527 85483178928182112 55 NB :=
  (chkN_sound [] sk_nil 2 2196674244527 85483178928182112 55 NB (by decide +kernel) rfl (by decide))

private theorem near602 : Good 2 46138761277 1791474235309440 61 NB :=
  (chkN_sound [] sk_nil 2 46138761277 1791474235309440 61 NB (by decide +kernel) rfl (by decide))

private theorem near603 : Good 2 2722186915343 105726837787178784 61 NB :=
  (chkN_sound [] sk_nil 2 2722186915343 105726837787178784 61 NB (by decide +kernel) rfl (by decide))

private theorem near604 : Good 2 3942127044023 152663462752286112 73 NB :=
  (chkN_sound [] sk_nil 2 3942127044023 152663462752286112 73 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 2 57086941919 2209484890214976 75 NB :=
  (chkN_sound [] sk_nil 2 57086941919 2209484890214976 75 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 2 4167346760087 161322254889615072 75 NB :=
  (chkN_sound [] sk_nil 2 4167346760087 161322254889615072 75 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 2 61779019337 2388632313745920 81 NB :=
  (chkN_sound [] sk_nil 2 61779019337 2388632313745920 81 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 3 782012903 29857903921824 25 NB :=
  (chkN_sound [(2, 36754606441, 1433179388247552, 49), (2, 1727466502727, 67389289151556768, 49), (2, 2196674244527, 85483178928182112, 55), (2, 46138761277, 1791474235309440, 61), (2, 2722186915343, 105726837787178784, 61), (2, 3942127044023, 152663462752286112, 73), (2, 57086941919, 2209484890214976, 75), (2, 4167346760087, 161322254889615072, 75), (2, 61779019337, 2388632313745920, 81)] (sk_cons near599 (sk_cons near600 (sk_cons near601 (sk_cons near602 (sk_cons near603 (sk_cons near604 (sk_cons near605 (sk_cons near606 (sk_cons near607 sk_nil))))))))) 3 782012903 29857903921824 25 NB (by decide +kernel) rfl (by decide))

private theorem near609 : Good 3 17986296769 687975869532028 25 NB :=
  (chkN_sound [] sk_nil 3 17986296769 687975869532028 25 NB (by decide +kernel) rfl (by decide))

private theorem near610 : Good 2 3669034538071 140969117049571712 61 NB :=
  (chkN_sound [] sk_nil 2 3669034538071 140969117049571712 61 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 3 1054017391 39810538562432 33 NB :=
  (chkN_sound [(2, 3669034538071, 140969117049571712, 61)] (sk_cons near610 sk_nil) 3 1054017391 39810538562432 33 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 3 1462024123 54739490523344 45 NB :=
  (chkN_sound [] sk_nil 3 1462024123 54739490523344 45 NB (by decide +kernel) rfl (by decide))

private theorem near613 : Good 3 62867037289 2355042171833868 45 NB :=
  (chkN_sound [] sk_nil 3 62867037289 2355042171833868 45 NB (by decide +kernel) rfl (by decide))

private theorem near614 : Good 3 1598026367 59715807843648 49 NB :=
  (chkN_sound [] sk_nil 3 1598026367 59715807843648 49 NB (by decide +kernel) rfl (by decide))

private theorem near615 : Good 3 75107239249 2807887047981532 49 NB :=
  (chkN_sound [] sk_nil 3 75107239249 2807887047981532 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near616 : Good 4 34000561 1244079330076 19 NB :=
  (good_split (chkN_sound [(3, 646010659, 24881586601520, 21), (3, 12274202521, 473994224758956, 21), (3, 782012903, 29857903921824, 25), (3, 17986296769, 687975869532028, 25), (3, 1054017391, 39810538562432, 33), (3, 1462024123, 54739490523344, 45), (3, 62867037289, 2355042171833868, 45), (3, 1598026367, 59715807843648, 49), (3, 75107239249, 2807887047981532, 49)] (sk_cons near597 (sk_cons near598 (sk_cons near608 (sk_cons near609 (sk_cons near611 (sk_cons near612 (sk_cons near613 (sk_cons near614 (sk_cons near615 sk_nil))))))))) 4 34000561 1244079330076 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 34000561 1244079330076 49 NB (by decide +kernel) rfl (by decide)))

private theorem near617 : Good 4 578009537 21153400986960 19 NB :=
  (chkN_sound [] sk_nil 4 578009537 21153400986960 19 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 4 9826162129 359611869153988 19 NB :=
  (chkN_sound [] sk_nil 4 9826162129 359611869153988 19 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 2 11438188727 449327881728000 45 NB :=
  (chkN_sound [] sk_nil 2 11438188727 449327881728000 45 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 2 3396610043141 131561161370496000 115 NB :=
  (chkN_sound [] sk_nil 2 3396610043141 131561161370496000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near621 : Good 3 266004389 10211997312000 21 NB :=
  (good_split (chkN_sound [(2, 11438188727, 449327881728000, 45), (2, 3396610043141, 131561161370496000, 115)] (sk_cons near619 (sk_cons near620 sk_nil)) 3 266004389 10211997312000 21 119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 266004389 10211997312000 119 NB (by decide +kernel) rfl (by decide)))

private theorem near622 : Good 4 14000231 510599865600 19 NB :=
  (chkN_sound [(3, 266004389, 10211997312000, 21)] (sk_cons near621 sk_nil) 4 14000231 510599865600 19 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 2 330111446749 12888675274112000 75 NB :=
  (chkN_sound [] sk_nil 2 330111446749 12888675274112000 75 NB (by decide +kernel) rfl (by decide))

private theorem near624 : Good 2 357243894427 13933702999040000 81 NB :=
  (chkN_sound [] sk_nil 2 357243894427 13933702999040000 81 NB (by decide +kernel) rfl (by decide))

private theorem near625 : Good 2 402464640557 15675415873920000 91 NB :=
  (chkN_sound [] sk_nil 2 402464640557 15675415873920000 91 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 2 465773685139 18113813898752000 105 NB :=
  (chkN_sound [] sk_nil 2 465773685139 18113813898752000 105 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 2 492906132817 19158841623680000 111 NB :=
  (chkN_sound [] sk_nil 2 492906132817 19158841623680000 111 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 2 574303475851 22293924798464000 129 NB :=
  (chkN_sound [] sk_nil 2 574303475851 22293924798464000 129 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 2 592391774303 22990609948416000 133 NB :=
  (chkN_sound [] sk_nil 2 592391774303 22990609948416000 133 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 3 4522074613 174171287488000 21 NB :=
  (chkN_sound [(2, 330111446749, 12888675274112000, 75), (2, 357243894427, 13933702999040000, 81), (2, 402464640557, 15675415873920000, 91), (2, 465773685139, 18113813898752000, 105), (2, 492906132817, 19158841623680000, 111), (2, 574303475851, 22293924798464000, 129), (2, 592391774303, 22990609948416000, 133)] (sk_cons near623 (sk_cons near624 (sk_cons near625 (sk_cons near626 (sk_cons near627 (sk_cons near628 (sk_cons near629 sk_nil))))))) 3 4522074613 174171287488000 21 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 2 322971328939 12540332699136000 61 NB :=
  (chkN_sound [] sk_nil 2 322971328939 12540332699136000 61 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 2 432453135359 16720443598848000 81 NB :=
  (chkN_sound [] sk_nil 2 432453135359 16720443598848000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near633 : Good 3 5474090321 209005544985600 25 NB :=
  (good_split (chkN_sound [(2, 322971328939, 12540332699136000, 61), (2, 432453135359, 16720443598848000, 81)] (sk_cons near631 (sk_cons near632 sk_nil)) 3 5474090321 209005544985600 25 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5474090321 209005544985600 95 NB (by decide +kernel) rfl (by decide)))

private theorem near634 : Good 3 6902113883 261256931232000 31 NB :=
  (chkN_sound [] sk_nil 3 6902113883 261256931232000 31 NB (by decide +kernel) rfl (by decide))

private theorem near635 : Good 3 8806145299 330925446227200 39 NB :=
  (chkN_sound [] sk_nil 3 8806145299 330925446227200 39 NB (by decide +kernel) rfl (by decide))

private theorem near636 : Good 3 400084601287 15004856417091200 43 NB :=
  (chkN_sound [] sk_nil 3 400084601287 15004856417091200 43 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 3 10234168861 383176832473600 45 NB :=
  (chkN_sound [] sk_nil 3 10234168861 383176832473600 45 NB (by decide +kernel) rfl (by decide))

private theorem near638 : Good 3 11186184569 418011089971200 49 NB :=
  (chkN_sound [] sk_nil 3 11186184569 418011089971200 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near639 : Good 4 238003927 8708564374400 19 NB :=
  (good_split (chkN_sound [(3, 4522074613, 174171287488000, 21), (3, 5474090321, 209005544985600, 25), (3, 6902113883, 261256931232000, 31), (3, 8806145299, 330925446227200, 39), (3, 400084601287, 15004856417091200, 43), (3, 10234168861, 383176832473600, 45), (3, 11186184569, 418011089971200, 49)] (sk_cons near630 (sk_cons near633 (sk_cons near634 (sk_cons near635 (sk_cons near636 (sk_cons near637 (sk_cons near638 sk_nil))))))) 4 238003927 8708564374400 19 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 238003927 8708564374400 53 NB (by decide +kernel) rfl (by decide)))

private theorem near640 : Good 4 4046066759 148073961024000 19 NB :=
  (chkN_sound [] sk_nil 4 4046066759 148073961024000 19 NB (by decide +kernel) rfl (by decide))

private theorem near641 : Good 4 68783134903 2517285704067200 19 NB :=
  (chkN_sound [] sk_nil 4 68783134903 2517285704067200 19 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 4 1666027489 60959959684668 19 NB :=
  (chkN_sound [] sk_nil 4 1666027489 60959959684668 19 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 4 686011319 25019397665856 19 NB :=
  (chkN_sound [] sk_nil 4 686011319 25019397665856 19 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 4 11662192423 426719726856544 19 NB :=
  (chkN_sound [] sk_nil 4 11662192423 426719726856544 19 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 4 198257271191 7255625323098240 19 NB :=
  (chkN_sound [] sk_nil 4 198257271191 7255625323098240 19 NB (by decide +kernel) rfl (by decide))

private theorem near646 : Good 4 4802079233 175135784192424 19 NB :=
  (chkN_sound [] sk_nil 4 4802079233 175135784192424 19 NB (by decide +kernel) rfl (by decide))

private theorem near647 : Good 4 81635346961 2987038097059676 19 NB :=
  (chkN_sound [] sk_nil 4 81635346961 2987038097059676 19 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 4 235301882417 8581653429680232 19 NB :=
  (chkN_sound [] sk_nil 4 235301882417 8581653429680232 19 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 2 2939699 112578554880 33 NB :=
  (chkN_sound [] sk_nil 2 2939699 112578554880 33 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 2 91130669 3490048573440 33 NB :=
  (chkN_sound [] sk_nil 2 91130669 3490048573440 33 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 2 2825050739 108191619148800 33 NB :=
  (chkN_sound [] sk_nil 2 2825050739 108191619148800 33 NB (by decide +kernel) rfl (by decide))

private theorem near652 : Good 2 5733058499 218379835407360 39 NB :=
  (chkN_sound [] sk_nil 2 5733058499 218379835407360 39 NB (by decide +kernel) rfl (by decide))

private theorem near653 : Good 2 7848557085131 298961998980817920 39 NB :=
  (chkN_sound [] sk_nil 2 7848557085131 298961998980817920 39 NB (by decide +kernel) rfl (by decide))

private theorem near654 : Good 2 5142179 195340231680 43 NB :=
  (chkN_sound [] sk_nil 2 5142179 195340231680 43 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 2 8644002899 328371691084800 43 NB :=
  (chkN_sound [] sk_nil 2 8644002899 328371691084800 43 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 2 131537 4988375040 45 NB :=
  (chkN_sound [] sk_nil 2 131537 4988375040 45 NB (by decide +kernel) rfl (by decide))

private theorem near657 : Good 2 5656091 214613498880 45 NB :=
  (chkN_sound [] sk_nil 2 5656091 214613498880 45 NB (by decide +kernel) rfl (by decide))

private theorem near658 : Good 2 243211913 9228493824000 45 NB :=
  (chkN_sound [] sk_nil 2 243211913 9228493824000 45 NB (by decide +kernel) rfl (by decide))

private theorem near659 : Good 2 10458112259 396825347804160 45 NB :=
  (chkN_sound [] sk_nil 2 10458112259 396825347804160 45 NB (by decide +kernel) rfl (by decide))

private theorem near660 : Good 2 449698827137 17063490068951040 45 NB :=
  (chkN_sound [] sk_nil 2 449698827137 17063490068951040 45 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 2 19337049566891 733730073078266880 45 NB :=
  (chkN_sound [] sk_nil 2 19337049566891 733730073078266880 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near662 : Good 3 3059 113372160 25 NB :=
  (good_split (chkN_sound [(2, 2939699, 112578554880, 33), (2, 91130669, 3490048573440, 33), (2, 2825050739, 108191619148800, 33), (2, 5733058499, 218379835407360, 39), (2, 7848557085131, 298961998980817920, 39), (2, 5142179, 195340231680, 43), (2, 8644002899, 328371691084800, 43), (2, 131537, 4988375040, 45), (2, 5656091, 214613498880, 45), (2, 243211913, 9228493824000, 45), (2, 10458112259, 396825347804160, 45), (2, 449698827137, 17063490068951040, 45), (2, 19337049566891, 733730073078266880, 45)] (sk_cons near649 (sk_cons near650 (sk_cons near651 (sk_cons near652 (sk_cons near653 (sk_cons near654 (sk_cons near655 (sk_cons near656 (sk_cons near657 (sk_cons near658 (sk_cons near659 (sk_cons near660 (sk_cons near661 sk_nil))))))))))))) 3 3059 113372160 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3059 113372160 45 NB (by decide +kernel) rfl (by decide)))

private theorem near663 : Good 2 2096005387 80416535879680 33 NB :=
  (chkN_sound [] sk_nil 2 2096005387 80416535879680 33 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 2 96318733 3675482912640 39 NB :=
  (chkN_sound [] sk_nil 2 96318733 3675482912640 39 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 2 131860345477 5031835374177920 39 NB :=
  (chkN_sound [] sk_nil 2 131860345477 5031835374177920 39 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 2 2884637 109715907840 43 NB :=
  (chkN_sound [] sk_nil 2 2884637 109715907840 43 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 2 118270117 4500964504960 43 NB :=
  (chkN_sound [] sk_nil 2 118270117 4500964504960 43 NB (by decide +kernel) rfl (by decide))

private theorem near668 : Good 2 4849074797 184542156986880 43 NB :=
  (chkN_sound [] sk_nil 2 4849074797 184542156986880 43 NB (by decide +kernel) rfl (by decide))

private theorem near669 : Good 2 198812066677 7566231048745600 43 NB :=
  (chkN_sound [] sk_nil 2 198812066677 7566231048745600 43 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 2 3025351 114940474880 45 NB :=
  (chkN_sound [] sk_nil 2 3025351 114940474880 45 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 2 130090093 4945052703360 45 NB :=
  (chkN_sound [] sk_nil 2 130090093 4945052703360 45 NB (by decide +kernel) rfl (by decide))

private theorem near672 : Good 2 5593873999 212639878528000 45 NB :=
  (chkN_sound [] sk_nil 2 5593873999 212639878528000 45 NB (by decide +kernel) rfl (by decide))

private theorem near673 : Good 2 240536581957 9143517388987520 45 NB :=
  (chkN_sound [] sk_nil 2 240536581957 9143517388987520 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near674 : Good 3 70357 2612283520 25 NB :=
  (good_split (chkN_sound [(2, 2096005387, 80416535879680, 33), (2, 96318733, 3675482912640, 39), (2, 131860345477, 5031835374177920, 39), (2, 2884637, 109715907840, 43), (2, 118270117, 4500964504960, 43), (2, 4849074797, 184542156986880, 43), (2, 198812066677, 7566231048745600, 43), (2, 3025351, 114940474880, 45), (2, 130090093, 4945052703360, 45), (2, 5593873999, 212639878528000, 45), (2, 240536581957, 9143517388987520, 45)] (sk_cons near663 (sk_cons near664 (sk_cons near665 (sk_cons near666 (sk_cons near667 (sk_cons near668 (sk_cons near669 (sk_cons near670 (sk_cons near671 (sk_cons near672 (sk_cons near673 sk_nil))))))))))) 3 70357 2612283520 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 70357 2612283520 45 NB (by decide +kernel) rfl (by decide)))

private theorem near675 : Good 2 69583073 2643838771200 45 NB :=
  (chkN_sound [] sk_nil 2 69583073 2643838771200 45 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 2 128659101977 4891101726720000 45 NB :=
  (chkN_sound [] sk_nil 2 128659101977 4891101726720000 45 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 2 5532341385011 210317434336204800 45 NB :=
  (chkN_sound [] sk_nil 2 5532341385011 210317434336204800 45 NB (by decide +kernel) rfl (by decide))

private theorem near678 : Good 2 7896353470691 299580641721292800 49 NB :=
  (chkN_sound [] sk_nil 2 7896353470691 299580641721292800 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near679 : Good 3 1618211 60087244800 25 NB :=
  (good_split (chkN_sound [(2, 69583073, 2643838771200, 45), (2, 128659101977, 4891101726720000, 45), (2, 5532341385011, 210317434336204800, 45), (2, 7896353470691, 299580641721292800, 49)] (sk_cons near675 (sk_cons near676 (sk_cons near677 (sk_cons near678 sk_nil)))) 3 1618211 60087244800 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1618211 60087244800 49 NB (by decide +kernel) rfl (by decide)))

private theorem near680 : Good 2 82216446277 3119199626519680 49 NB :=
  (chkN_sound [] sk_nil 2 82216446277 3119199626519680 49 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 3 37218853 1382011354240 25 NB :=
  (chkN_sound [(2, 82216446277, 3119199626519680, 49)] (sk_cons near680 sk_nil) 3 37218853 1382011354240 25 NB (by decide +kernel) rfl (by decide))

private theorem near682 : Good 3 3857 141715200 31 NB :=
  (chkN_sound [] sk_nil 3 3857 141715200 31 NB (by decide +kernel) rfl (by decide))

private theorem near683 : Good 3 111853 4114464640 31 NB :=
  (chkN_sound [] sk_nil 3 111853 4114464640 31 NB (by decide +kernel) rfl (by decide))

private theorem near684 : Good 3 4123 151162880 33 NB :=
  (chkN_sound [] sk_nil 3 4123 151162880 33 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 3 3962203 145418690560 33 NB :=
  (chkN_sound [] sk_nil 3 3962203 145418690560 33 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 3 122828293 4507984131200 33 NB :=
  (chkN_sound [] sk_nil 3 122828293 4507984131200 33 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 3 118037989573 4332172901246080 33 NB :=
  (chkN_sound [] sk_nil 3 118037989573 4332172901246080 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near688 : Good 4 133 4723840 21 NB :=
  (good_split (chkN_sound [(3, 3059, 113372160, 25), (3, 70357, 2612283520, 25), (3, 1618211, 60087244800, 25), (3, 37218853, 1382011354240, 25), (3, 3857, 141715200, 31), (3, 111853, 4114464640, 31), (3, 4123, 151162880, 33), (3, 3962203, 145418690560, 33), (3, 122828293, 4507984131200, 33), (3, 118037989573, 4332172901246080, 33)] (sk_cons near662 (sk_cons near674 (sk_cons near679 (sk_cons near681 (sk_cons near682 (sk_cons near683 (sk_cons near684 (sk_cons near685 (sk_cons near686 (sk_cons near687 sk_nil)))))))))) 4 133 4723840 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 133 4723840 33 NB (by decide +kernel) rfl (by decide)))

private theorem near689 : Good 3 58121 2159739648 25 NB :=
  (chkN_sound [] sk_nil 3 58121 2159739648 25 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 3 1336783 49764001056 25 NB :=
  (chkN_sound [] sk_nil 3 1336783 49764001056 25 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 3 73283 2699674560 31 NB :=
  (chkN_sound [] sk_nil 3 73283 2699674560 31 NB (by decide +kernel) rfl (by decide))

private theorem near692 : Good 3 2125207 78380551392 31 NB :=
  (chkN_sound [] sk_nil 3 2125207 78380551392 31 NB (by decide +kernel) rfl (by decide))

private theorem near693 : Good 3 61631003 2273125979520 31 NB :=
  (chkN_sound [] sk_nil 3 61631003 2273125979520 31 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 3 1787299087 65920743395232 31 NB :=
  (chkN_sound [] sk_nil 3 1787299087 65920743395232 31 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 3 2428447 89359227936 33 NB :=
  (chkN_sound [] sk_nil 3 2428447 89359227936 33 NB (by decide +kernel) rfl (by decide))

private theorem near696 : Good 3 75281857 2770226055168 33 NB :=
  (chkN_sound [] sk_nil 3 75281857 2770226055168 33 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 3 2333737567 85877097699360 33 NB :=
  (chkN_sound [] sk_nil 3 2333737567 85877097699360 33 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 4 2527 89989152 21 NB :=
  (chkN_sound [(3, 58121, 2159739648, 25), (3, 1336783, 49764001056, 25), (3, 73283, 2699674560, 31), (3, 2125207, 78380551392, 31), (3, 61631003, 2273125979520, 31), (3, 1787299087, 65920743395232, 31), (3, 2428447, 89359227936, 33), (3, 75281857, 2770226055168, 33), (3, 2333737567, 85877097699360, 33)] (sk_cons near689 (sk_cons near690 (sk_cons near691 (sk_cons near692 (sk_cons near693 (sk_cons near694 (sk_cons near695 (sk_cons near696 (sk_cons near697 sk_nil))))))))) 4 2527 89989152 21 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 2 1856326619 70713163868160 43 NB :=
  (chkN_sound [] sk_nil 2 1856326619 70713163868160 43 NB (by decide +kernel) rfl (by decide))

private theorem near700 : Good 2 47484857 1805791764480 45 NB :=
  (chkN_sound [] sk_nil 2 47484857 1805791764480 45 NB (by decide +kernel) rfl (by decide))

private theorem near701 : Good 2 2041848851 77690086594560 45 NB :=
  (chkN_sound [] sk_nil 2 2041848851 77690086594560 45 NB (by decide +kernel) rfl (by decide))

private theorem near702 : Good 2 87799500593 3340714764288000 45 NB :=
  (chkN_sound [] sk_nil 2 87799500593 3340714764288000 45 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 2 3775378525499 143650775905105920 45 NB :=
  (chkN_sound [] sk_nil 2 3775378525499 143650775905105920 45 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 2 51902053 1969954652160 49 NB :=
  (chkN_sound [] sk_nil 2 51902053 1969954652160 49 NB (by decide +kernel) rfl (by decide))

private theorem near705 : Good 2 2439396491 92628909373440 49 NB :=
  (chkN_sound [] sk_nil 2 2439396491 92628909373440 49 NB (by decide +kernel) rfl (by decide))

private theorem near706 : Good 2 114651635077 4353599781273600 49 NB :=
  (chkN_sound [] sk_nil 2 114651635077 4353599781273600 49 NB (by decide +kernel) rfl (by decide))

private theorem near707 : Good 2 5388626848619 204619230760581120 49 NB :=
  (chkN_sound [] sk_nil 2 5388626848619 204619230760581120 49 NB (by decide +kernel) rfl (by decide))

private theorem near708 : Good 3 1104299 41040721920 25 NB :=
  (chkN_sound [(2, 1856326619, 70713163868160, 43), (2, 47484857, 1805791764480, 45), (2, 2041848851, 77690086594560, 45), (2, 87799500593, 3340714764288000, 45), (2, 3775378525499, 143650775905105920, 45), (2, 51902053, 1969954652160, 49), (2, 2439396491, 92628909373440, 49), (2, 114651635077, 4353599781273600, 49), (2, 5388626848619, 204619230760581120, 49)] (sk_cons near699 (sk_cons near700 (sk_cons near701 (sk_cons near702 (sk_cons near703 (sk_cons near704 (sk_cons near705 (sk_cons near706 (sk_cons near707 sk_nil))))))))) 3 1104299 41040721920 25 NB (by decide +kernel) rfl (by decide))

private theorem near709 : Good 3 25398877 945646634240 25 NB :=
  (chkN_sound [] sk_nil 3 25398877 945646634240 25 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 3 1392377 51300902400 31 NB :=
  (chkN_sound [] sk_nil 3 1392377 51300902400 31 NB (by decide +kernel) rfl (by decide))

private theorem near711 : Good 3 40378933 1489436199680 31 NB :=
  (chkN_sound [] sk_nil 3 40378933 1489436199680 31 NB (by decide +kernel) rfl (by decide))

private theorem near712 : Good 3 33958682653 1252667144833280 31 NB :=
  (chkN_sound [] sk_nil 3 33958682653 1252667144833280 31 NB (by decide +kernel) rfl (by decide))

private theorem near713 : Good 3 1488403 54720962560 33 NB :=
  (chkN_sound [] sk_nil 3 1488403 54720962560 33 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 3 46140493 1698059869440 33 NB :=
  (chkN_sound [] sk_nil 3 46140493 1698059869440 33 NB (by decide +kernel) rfl (by decide))

private theorem near715 : Good 3 1430355283 52641565982720 33 NB :=
  (chkN_sound [] sk_nil 3 1430355283 52641565982720 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near716 : Good 4 48013 1710030080 21 NB :=
  (good_split (chkN_sound [(3, 1104299, 41040721920, 25), (3, 25398877, 945646634240, 25), (3, 1392377, 51300902400, 31), (3, 40378933, 1489436199680, 31), (3, 33958682653, 1252667144833280, 31), (3, 1488403, 54720962560, 33), (3, 46140493, 1698059869440, 33), (3, 1430355283, 52641565982720, 33)] (sk_cons near708 (sk_cons near709 (sk_cons near710 (sk_cons near711 (sk_cons near712 (sk_cons near713 (sk_cons near714 (sk_cons near715 sk_nil)))))))) 4 48013 1710030080 21 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 48013 1710030080 39 NB (by decide +kernel) rfl (by decide)))

private theorem near717 : Good 3 20981681 779779385088 25 NB :=
  (chkN_sound [] sk_nil 3 20981681 779779385088 25 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 3 482578663 17967416664736 25 NB :=
  (chkN_sound [] sk_nil 3 482578663 17967416664736 25 NB (by decide +kernel) rfl (by decide))

private theorem near719 : Good 3 22248792083 820717802805120 31 NB :=
  (chkN_sound [] sk_nil 3 22248792083 820717802805120 31 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 3 645214970407 23800848772156192 31 NB :=
  (chkN_sound [] sk_nil 3 645214970407 23800848772156192 31 NB (by decide +kernel) rfl (by decide))

private theorem near721 : Good 3 28279657 1039705846784 33 NB :=
  (chkN_sound [] sk_nil 3 28279657 1039705846784 33 NB (by decide +kernel) rfl (by decide))

private theorem near722 : Good 3 876669367 32263372058016 33 NB :=
  (chkN_sound [] sk_nil 3 876669367 32263372058016 33 NB (by decide +kernel) rfl (by decide))

private theorem near723 : Good 3 27176750377 1000197024606208 33 NB :=
  (chkN_sound [] sk_nil 3 27176750377 1000197024606208 33 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 4 912247 32490807712 21 NB :=
  (chkN_sound [(3, 20981681, 779779385088, 25), (3, 482578663, 17967416664736, 25), (3, 22248792083, 820717802805120, 31), (3, 645214970407, 23800848772156192, 31), (3, 28279657, 1039705846784, 33), (3, 876669367, 32263372058016, 33), (3, 27176750377, 1000197024606208, 33)] (sk_cons near717 (sk_cons near718 (sk_cons near719 (sk_cons near720 (sk_cons near721 (sk_cons near722 (sk_cons near723 sk_nil))))))) 4 912247 32490807712 21 NB (by decide +kernel) rfl (by decide))

private theorem near725 : Good 4 17332693 617325582720 21 NB :=
  (chkN_sound [] sk_nil 4 17332693 617325582720 21 NB (by decide +kernel) rfl (by decide))

private theorem near726 : Good 4 329321167 11729186307872 21 NB :=
  (chkN_sound [] sk_nil 4 329321167 11729186307872 21 NB (by decide +kernel) rfl (by decide))

private theorem near727 : Good 4 6257102173 222854540085760 21 NB :=
  (chkN_sound [] sk_nil 4 6257102173 222854540085760 21 NB (by decide +kernel) rfl (by decide))

private theorem near728 : Good 4 118884941287 4234236261865632 21 NB :=
  (chkN_sound [] sk_nil 4 118884941287 4234236261865632 21 NB (by decide +kernel) rfl (by decide))

private theorem near729 : Good 2 126058331 4937357568000 31 NB :=
  (chkN_sound [] sk_nil 2 126058331 4937357568000 31 NB (by decide +kernel) rfl (by decide))

private theorem near730 : Good 2 106015056371 4152487772928000 31 NB :=
  (chkN_sound [] sk_nil 2 106015056371 4152487772928000 31 NB (by decide +kernel) rfl (by decide))

private theorem near731 : Good 2 4646621 181395456000 33 NB :=
  (chkN_sound [] sk_nil 2 4646621 181395456000 33 NB (by decide +kernel) rfl (by decide))

private theorem near732 : Good 2 4465402781 174502428672000 33 NB :=
  (chkN_sound [] sk_nil 2 4465402781 174502428672000 33 NB (by decide +kernel) rfl (by decide))

private theorem near733 : Good 2 138427486211 5409580957440000 33 NB :=
  (chkN_sound [] sk_nil 2 138427486211 5409580957440000 33 NB (by decide +kernel) rfl (by decide))

private theorem near734 : Good 2 280919866451 10918991770368000 39 NB :=
  (chkN_sound [] sk_nil 2 280919866451 10918991770368000 39 NB (by decide +kernel) rfl (by decide))

private theorem near735 : Good 2 251966771 9767011584000 43 NB :=
  (chkN_sound [] sk_nil 2 251966771 9767011584000 43 NB (by decide +kernel) rfl (by decide))

private theorem near736 : Good 2 6445313 249418752000 45 NB :=
  (chkN_sound [] sk_nil 2 6445313 249418752000 45 NB (by decide +kernel) rfl (by decide))

private theorem near737 : Good 2 277148459 10730674944000 45 NB :=
  (chkN_sound [] sk_nil 2 277148459 10730674944000 45 NB (by decide +kernel) rfl (by decide))

private theorem near738 : Good 2 11917383737 461424691200000 45 NB :=
  (chkN_sound [] sk_nil 2 11917383737 461424691200000 45 NB (by decide +kernel) rfl (by decide))

private theorem near739 : Good 2 512447500691 19841267390208000 45 NB :=
  (chkN_sound [] sk_nil 2 512447500691 19841267390208000 45 NB (by decide +kernel) rfl (by decide))

private theorem near740 : Good 2 45081666833 1730739394560000 69 NB :=
  (chkN_sound [] sk_nil 2 45081666833 1730739394560000 69 NB (by decide +kernel) rfl (by decide))

private theorem near741 : Good 2 3020471677811 115959545104128000 69 NB :=
  (chkN_sound [] sk_nil 2 3020471677811 115959545104128000 69 NB (by decide +kernel) rfl (by decide))

private theorem near742 : Good 2 755600531 28983592704000 73 NB :=
  (chkN_sound [] sk_nil 2 755600531 28983592704000 73 NB (by decide +kernel) rfl (by decide))

private theorem near743 : Good 2 3808982276771 146106698960640000 73 NB :=
  (chkN_sound [] sk_nil 2 3808982276771 146106698960640000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near744 : Good 3 149891 5668608000 25 NB :=
  (good_split (chkN_sound [(2, 126058331, 4937357568000, 31), (2, 106015056371, 4152487772928000, 31), (2, 4646621, 181395456000, 33), (2, 4465402781, 174502428672000, 33), (2, 138427486211, 5409580957440000, 33), (2, 280919866451, 10918991770368000, 39), (2, 251966771, 9767011584000, 43), (2, 6445313, 249418752000, 45), (2, 277148459, 10730674944000, 45), (2, 11917383737, 461424691200000, 45), (2, 512447500691, 19841267390208000, 45)] (sk_cons near729 (sk_cons near730 (sk_cons near731 (sk_cons near732 (sk_cons near733 (sk_cons near734 (sk_cons near735 (sk_cons near736 (sk_cons near737 (sk_cons near738 (sk_cons near739 sk_nil))))))))))) 3 149891 5668608000 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 45081666833, 1730739394560000, 69), (2, 3020471677811, 115959545104128000, 69), (2, 755600531, 28983592704000, 73), (2, 3808982276771, 146106698960640000, 73)] (sk_cons near740 (sk_cons near741 (sk_cons near742 (sk_cons near743 sk_nil)))) 3 149891 5668608000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near745 : Good 2 2899341613 113764947296000 31 NB :=
  (chkN_sound [] sk_nil 2 2899341613 113764947296000 31 NB (by decide +kernel) rfl (by decide))

private theorem near746 : Good 2 106872283 4179653632000 33 NB :=
  (chkN_sound [] sk_nil 2 106872283 4179653632000 33 NB (by decide +kernel) rfl (by decide))

private theorem near747 : Good 2 3313040773 129699876768000 33 NB :=
  (chkN_sound [] sk_nil 2 3313040773 129699876768000 33 NB (by decide +kernel) rfl (by decide))

private theorem near748 : Good 2 102704263963 4020826793984000 33 NB :=
  (chkN_sound [] sk_nil 2 102704263963 4020826793984000 33 NB (by decide +kernel) rfl (by decide))

private theorem near749 : Good 2 3183832182853 124645761227680000 33 NB :=
  (chkN_sound [] sk_nil 2 3183832182853 124645761227680000 33 NB (by decide +kernel) rfl (by decide))

private theorem near750 : Good 2 5795235733 225048225248000 43 NB :=
  (chkN_sound [] sk_nil 2 5795235733 225048225248000 43 NB (by decide +kernel) rfl (by decide))

private theorem near751 : Good 2 9741791267173 378311552437280000 43 NB :=
  (chkN_sound [] sk_nil 2 9741791267173 378311552437280000 43 NB (by decide +kernel) rfl (by decide))

private theorem near752 : Good 2 148242199 5747023744000 45 NB :=
  (chkN_sound [] sk_nil 2 148242199 5747023744000 45 NB (by decide +kernel) rfl (by decide))

private theorem near753 : Good 2 6374414557 247252635168000 45 NB :=
  (chkN_sound [] sk_nil 2 6374414557 247252635168000 45 NB (by decide +kernel) rfl (by decide))

private theorem near754 : Good 2 274099825951 10631993926400000 45 NB :=
  (chkN_sound [] sk_nil 2 274099825951 10631993926400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near755 : Good 2 11786292515893 457175869449376000 45 NB :=
  (chkN_sound [] sk_nil 2 11786292515893 457175869449376000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near756 : Good 3 3447493 130614176000 25 NB :=
  (good_split (chkN_sound [(2, 2899341613, 113764947296000, 31), (2, 106872283, 4179653632000, 33), (2, 3313040773, 129699876768000, 33), (2, 102704263963, 4020826793984000, 33), (2, 3183832182853, 124645761227680000, 33), (2, 5795235733, 225048225248000, 43), (2, 9741791267173, 378311552437280000, 43), (2, 148242199, 5747023744000, 45), (2, 6374414557, 247252635168000, 45), (2, 274099825951, 10631993926400000, 45), (2, 11786292515893, 457175869449376000, 45)] (sk_cons near745 (sk_cons near746 (sk_cons near747 (sk_cons near748 (sk_cons near749 (sk_cons near750 (sk_cons near751 (sk_cons near752 (sk_cons near753 (sk_cons near754 (sk_cons near755 sk_nil))))))))))) 3 3447493 130614176000 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3447493 130614176000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near757 : Good 2 66684857099 2616799511040000 31 NB :=
  (chkN_sound [] sk_nil 2 66684857099 2616799511040000 31 NB (by decide +kernel) rfl (by decide))

private theorem near758 : Good 2 76199937779 2983331704320000 33 NB :=
  (chkN_sound [] sk_nil 2 76199937779 2983331704320000 33 NB (by decide +kernel) rfl (by decide))

private theorem near759 : Good 2 133290421859 5176516139520000 43 NB :=
  (chkN_sound [] sk_nil 2 133290421859 5176516139520000 43 NB (by decide +kernel) rfl (by decide))

private theorem near760 : Good 2 3409570577 132191938560000 45 NB :=
  (chkN_sound [] sk_nil 2 3409570577 132191938560000 45 NB (by decide +kernel) rfl (by decide))

private theorem near761 : Good 2 146611534811 5687257720320000 45 NB :=
  (chkN_sound [] sk_nil 2 146611534811 5687257720320000 45 NB (by decide +kernel) rfl (by decide))

private theorem near762 : Good 2 3726739933 144209387520000 49 NB :=
  (chkN_sound [] sk_nil 2 3726739933 144209387520000 49 NB (by decide +kernel) rfl (by decide))

private theorem near763 : Good 2 175156776851 6780845575680000 49 NB :=
  (chkN_sound [] sk_nil 2 175156776851 6780845575680000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near764 : Good 3 79292339 3004362240000 25 NB :=
  (good_split (chkN_sound [(2, 66684857099, 2616799511040000, 31), (2, 76199937779, 2983331704320000, 33), (2, 133290421859, 5176516139520000, 43), (2, 3409570577, 132191938560000, 45), (2, 146611534811, 5687257720320000, 45), (2, 3726739933, 144209387520000, 49), (2, 175156776851, 6780845575680000, 49)] (sk_cons near757 (sk_cons near758 (sk_cons near759 (sk_cons near760 (sk_cons near761 (sk_cons near762 (sk_cons near763 sk_nil))))))) 3 79292339 3004362240000 25 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 79292339 3004362240000 51 NB (by decide +kernel) rfl (by decide)))

private theorem near765 : Good 2 2496677878093 97224498770784000 39 NB :=
  (chkN_sound [] sk_nil 2 2496677878093 97224498770784000 39 NB (by decide +kernel) rfl (by decide))

private theorem near766 : Good 2 74772675677 2902223843904000 43 NB :=
  (chkN_sound [] sk_nil 2 74772675677 2902223843904000 43 NB (by decide +kernel) rfl (by decide))

private theorem near767 : Good 2 3065679702757 119060278167776000 43 NB :=
  (chkN_sound [] sk_nil 2 3065679702757 119060278167776000 43 NB (by decide +kernel) rfl (by decide))

private theorem near768 : Good 2 78420123271 3040424979328000 45 NB :=
  (chkN_sound [] sk_nil 2 78420123271 3040424979328000 45 NB (by decide +kernel) rfl (by decide))

private theorem near769 : Good 2 3372065300653 130807374678816000 45 NB :=
  (chkN_sound [] sk_nil 2 3372065300653 130807374678816000 45 NB (by decide +kernel) rfl (by decide))

private theorem near770 : Good 2 85715018459 3316827250176000 49 NB :=
  (chkN_sound [] sk_nil 2 85715018459 3316827250176000 49 NB (by decide +kernel) rfl (by decide))

private theorem near771 : Good 2 4028605867573 155959981325984000 49 NB :=
  (chkN_sound [] sk_nil 2 4028605867573 155959981325984000 49 NB (by decide +kernel) rfl (by decide))

private theorem near772 : Good 2 5122840145773 197834925359456000 55 NB :=
  (chkN_sound [] sk_nil 2 5122840145773 197834925359456000 55 NB (by decide +kernel) rfl (by decide))

private theorem near773 : Good 2 107599704023 4146034062720000 61 NB :=
  (chkN_sound [] sk_nil 2 107599704023 4146034062720000 61 NB (by decide +kernel) rfl (by decide))

private theorem near774 : Good 2 6348382537357 244685110268192000 61 NB :=
  (chkN_sound [] sk_nil 2 6348382537357 244685110268192000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near775 : Good 3 1823723797 69100567712000 25 NB :=
  (good_split (chkN_sound [(2, 2496677878093, 97224498770784000, 39), (2, 74772675677, 2902223843904000, 43), (2, 3065679702757, 119060278167776000, 43), (2, 78420123271, 3040424979328000, 45), (2, 3372065300653, 130807374678816000, 45), (2, 85715018459, 3316827250176000, 49), (2, 4028605867573, 155959981325984000, 49), (2, 5122840145773, 197834925359456000, 55), (2, 107599704023, 4146034062720000, 61), (2, 6348382537357, 244685110268192000, 61)] (sk_cons near765 (sk_cons near766 (sk_cons near767 (sk_cons near768 (sk_cons near769 (sk_cons near770 (sk_cons near771 (sk_cons near772 (sk_cons near773 (sk_cons near774 sk_nil)))))))))) 3 1823723797 69100567712000 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1823723797 69100567712000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near776 : Good 2 8126699 311773440000 45 NB :=
  (chkN_sound [] sk_nil 2 8126699 311773440000 45 NB (by decide +kernel) rfl (by decide))

private theorem near777 : Good 2 349448057 13413343680000 45 NB :=
  (chkN_sound [] sk_nil 2 349448057 13413343680000 45 NB (by decide +kernel) rfl (by decide))

private theorem near778 : Good 2 15026266451 576780864000000 45 NB :=
  (chkN_sound [] sk_nil 2 15026266451 576780864000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near779 : Good 2 8882671 340116480000 49 NB :=
  (chkN_sound [] sk_nil 2 8882671 340116480000 49 NB (by decide +kernel) rfl (by decide))

private theorem near780 : Good 2 417485537 15992560320000 49 NB :=
  (chkN_sound [] sk_nil 2 417485537 15992560320000 49 NB (by decide +kernel) rfl (by decide))

private theorem near781 : Good 2 19621820239 751657420800000 49 NB :=
  (chkN_sound [] sk_nil 2 19621820239 751657420800000 49 NB (by decide +kernel) rfl (by decide))

private theorem near782 : Good 2 922225551233 35327905863360000 49 NB :=
  (chkN_sound [] sk_nil 2 922225551233 35327905863360000 49 NB (by decide +kernel) rfl (by decide))

private theorem near783 : Good 2 530881337 20286530880000 55 NB :=
  (chkN_sound [] sk_nil 2 530881337 20286530880000 55 NB (by decide +kernel) rfl (by decide))

private theorem near784 : Good 2 1491245675633 56985247872960000 55 NB :=
  (chkN_sound [] sk_nil 2 1491245675633 56985247872960000 55 NB (by decide +kernel) rfl (by decide))

private theorem near785 : Good 2 657884633 25090676160000 61 NB :=
  (chkN_sound [] sk_nil 2 657884633 25090676160000 61 NB (by decide +kernel) rfl (by decide))

private theorem near786 : Good 2 38815193347 1480356979200000 61 NB :=
  (chkN_sound [] sk_nil 2 38815193347 1480356979200000 61 NB (by decide +kernel) rfl (by decide))

private theorem near787 : Good 2 2290096407473 87341068858560000 61 NB :=
  (chkN_sound [] sk_nil 2 2290096407473 87341068858560000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near788 : Good 3 188993 7085760000 31 NB :=
  (good_split (chkN_sound [(2, 8126699, 311773440000, 45), (2, 349448057, 13413343680000, 45), (2, 15026266451, 576780864000000, 45), (2, 8882671, 340116480000, 49), (2, 417485537, 15992560320000, 49), (2, 19621820239, 751657420800000, 49), (2, 922225551233, 35327905863360000, 49), (2, 530881337, 20286530880000, 55), (2, 1491245675633, 56985247872960000, 55), (2, 657884633, 25090676160000, 61), (2, 38815193347, 1480356979200000, 61), (2, 2290096407473, 87341068858560000, 61)] (sk_cons near776 (sk_cons near777 (sk_cons near778 (sk_cons near779 (sk_cons near780 (sk_cons near781 (sk_cons near782 (sk_cons near783 (sk_cons near784 (sk_cons near785 (sk_cons near786 (sk_cons near787 sk_nil)))))))))))) 3 188993 7085760000 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 188993 7085760000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near789 : Good 2 235674271 9051822208000 45 NB :=
  (chkN_sound [] sk_nil 2 235674271 9051822208000 45 NB (by decide +kernel) rfl (by decide))

private theorem near790 : Good 2 10133993653 389434078176000 45 NB :=
  (chkN_sound [] sk_nil 2 10133993653 389434078176000 45 NB (by decide +kernel) rfl (by decide))

private theorem near791 : Good 2 257597459 9874715136000 49 NB :=
  (chkN_sound [] sk_nil 2 257597459 9874715136000 49 NB (by decide +kernel) rfl (by decide))

private theorem near792 : Good 2 12107080573 464317334624000 49 NB :=
  (chkN_sound [] sk_nil 2 12107080573 464317334624000 49 NB (by decide +kernel) rfl (by decide))

private theorem near793 : Good 2 569032786931 21823120450560000 49 NB :=
  (chkN_sound [] sk_nil 2 569032786931 21823120450560000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near794 : Good 3 5480797 205723232000 31 NB :=
  (good_split (chkN_sound [(2, 235674271, 9051822208000, 45), (2, 10133993653, 389434078176000, 45), (2, 257597459, 9874715136000, 49), (2, 12107080573, 464317334624000, 49), (2, 569032786931, 21823120450560000, 49)] (sk_cons near789 (sk_cons near790 (sk_cons near791 (sk_cons near792 (sk_cons near793 sk_nil))))) 3 5480797 205723232000 31 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5480797 205723232000 53 NB (by decide +kernel) rfl (by decide)))

private theorem near795 : Good 3 158943113 5966209920000 31 NB :=
  (chkN_sound [] sk_nil 3 158943113 5966209920000 31 NB (by decide +kernel) rfl (by decide))

private theorem near796 : Good 3 4609350277 173020323872000 31 NB :=
  (chkN_sound [] sk_nil 3 4609350277 173020323872000 31 NB (by decide +kernel) rfl (by decide))

private theorem near797 : Good 2 9495269 362790912000 49 NB :=
  (chkN_sound [] sk_nil 2 9495269 362790912000 49 NB (by decide +kernel) rfl (by decide))

private theorem near798 : Good 2 20975049221 801767915520000 49 NB :=
  (chkN_sound [] sk_nil 2 20975049221 801767915520000 49 NB (by decide +kernel) rfl (by decide))

private theorem near799 : Good 2 567493843 21638966272000 55 NB :=
  (chkN_sound [] sk_nil 2 567493843 21638966272000 55 NB (by decide +kernel) rfl (by decide))

private theorem near800 : Good 2 1594090204987 60784264397824000 55 NB :=
  (chkN_sound [] sk_nil 2 1594090204987 60784264397824000 55 NB (by decide +kernel) rfl (by decide))

private theorem near801 : Good 3 202027 7558144000 33 NB :=
  (chkN_sound [(2, 9495269, 362790912000, 49), (2, 20975049221, 801767915520000, 49), (2, 567493843, 21638966272000, 55), (2, 1594090204987, 60784264397824000, 55)] (sk_cons near797 (sk_cons near798 (sk_cons near799 (sk_cons near800 sk_nil)))) 3 202027 7558144000 33 NB (by decide +kernel) rfl (by decide))

private theorem near802 : Good 3 6262837 234538656000 33 NB :=
  (chkN_sound [] sk_nil 3 6262837 234538656000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near803 : Good 4 6517 236192000 21 NB :=
  (good_split (chkN_sound [(3, 149891, 5668608000, 25), (3, 3447493, 130614176000, 25), (3, 79292339, 3004362240000, 25), (3, 1823723797, 69100567712000, 25), (3, 188993, 7085760000, 31), (3, 5480797, 205723232000, 31), (3, 158943113, 5966209920000, 31), (3, 4609350277, 173020323872000, 31), (3, 202027, 7558144000, 33), (3, 6262837, 234538656000, 33)] (sk_cons near744 (sk_cons near756 (sk_cons near764 (sk_cons near775 (sk_cons near788 (sk_cons near794 (sk_cons near795 (sk_cons near796 (sk_cons near801 (sk_cons near802 sk_nil)))))))))) 4 6517 236192000 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 6517 236192000 33 NB (by decide +kernel) rfl (by decide)))

private theorem near804 : Good 2 2395108289 94056661670400 31 NB :=
  (chkN_sound [] sk_nil 2 2395108289 94056661670400 31 NB (by decide +kernel) rfl (by decide))

private theorem near805 : Good 2 122460947 4751427225600 45 NB :=
  (chkN_sound [] sk_nil 2 122460947 4751427225600 45 NB (by decide +kernel) rfl (by decide))

private theorem near806 : Good 2 226430291003 8790140367360000 45 NB :=
  (chkN_sound [] sk_nil 2 226430291003 8790140367360000 45 NB (by decide +kernel) rfl (by decide))

private theorem near807 : Good 2 6291075161 243726619276800 49 NB :=
  (chkN_sound [] sk_nil 2 6291075161 243726619276800 49 NB (by decide +kernel) rfl (by decide))

private theorem near808 : Good 2 9913640849 382381904678400 61 NB :=
  (chkN_sound [] sk_nil 2 9913640849 382381904678400 61 NB (by decide +kernel) rfl (by decide))

private theorem near809 : Good 2 190811243 7343114803200 69 NB :=
  (chkN_sound [] sk_nil 2 190811243 7343114803200 69 NB (by decide +kernel) rfl (by decide))

private theorem near810 : Good 2 856551669827 32970585466368000 69 NB :=
  (chkN_sound [] sk_nil 2 856551669827 32970585466368000 69 NB (by decide +kernel) rfl (by decide))

private theorem near811 : Good 2 14356410089 552137441011200 73 NB :=
  (chkN_sound [] sk_nil 2 14356410089 552137441011200 73 NB (by decide +kernel) rfl (by decide))

private theorem near812 : Good 2 207898817 7991036697600 75 NB :=
  (chkN_sound [] sk_nil 2 207898817 7991036697600 75 NB (by decide +kernel) rfl (by decide))

private theorem near813 : Good 2 1107892795793 42592225598208000 75 NB :=
  (chkN_sound [] sk_nil 2 1107892795793 42592225598208000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near814 : Good 3 2847929 107986982400 25 NB :=
  (good_split (chkN_sound [(2, 2395108289, 94056661670400, 31), (2, 122460947, 4751427225600, 45), (2, 226430291003, 8790140367360000, 45), (2, 6291075161, 243726619276800, 49), (2, 9913640849, 382381904678400, 61), (2, 190811243, 7343114803200, 69), (2, 856551669827, 32970585466368000, 69), (2, 14356410089, 552137441011200, 73), (2, 207898817, 7991036697600, 75), (2, 1107892795793, 42592225598208000, 75)] (sk_cons near804 (sk_cons near805 (sk_cons near806 (sk_cons near807 (sk_cons near808 (sk_cons near809 (sk_cons near810 (sk_cons near811 (sk_cons near812 (sk_cons near813 sk_nil)))))))))) 3 2847929 107986982400 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2847929 107986982400 75 NB (by decide +kernel) rfl (by decide)))

private theorem near815 : Good 2 55087490647 2167222245988800 31 NB :=
  (chkN_sound [] sk_nil 2 55087490647 2167222245988800 31 NB (by decide +kernel) rfl (by decide))

private theorem near816 : Good 3 65502367 2488200052800 25 NB :=
  (chkN_sound [(2, 55087490647, 2167222245988800, 31)] (sk_cons near815 sk_nil) 3 65502367 2488200052800 25 NB (by decide +kernel) rfl (by decide))

private theorem near817 : Good 3 1506554441 57233100672000 25 NB :=
  (chkN_sound [] sk_nil 3 1506554441 57233100672000 25 NB (by decide +kernel) rfl (by decide))

private theorem near818 : Good 3 34650752143 1316365814913600 25 NB :=
  (chkN_sound [] sk_nil 3 34650752143 1316365814913600 25 NB (by decide +kernel) rfl (by decide))

private theorem near819 : Good 3 3590867 134983728000 31 NB :=
  (chkN_sound [] sk_nil 3 3590867 134983728000 31 NB (by decide +kernel) rfl (by decide))

private theorem near820 : Good 3 104135143 3919027569600 31 NB :=
  (chkN_sound [] sk_nil 3 104135143 3919027569600 31 NB (by decide +kernel) rfl (by decide))

private theorem near821 : Good 3 3838513 143982643200 33 NB :=
  (chkN_sound [] sk_nil 3 3838513 143982643200 33 NB (by decide +kernel) rfl (by decide))

private theorem near822 : Good 3 3688810993 138511302758400 33 NB :=
  (chkN_sound [] sk_nil 3 3688810993 138511302758400 33 NB (by decide +kernel) rfl (by decide))

private theorem near823 : Good 3 208146463 7752565444800 43 NB :=
  (chkN_sound [] sk_nil 3 208146463 7752565444800 43 NB (by decide +kernel) rfl (by decide))

private theorem near824 : Good 3 5819681 215973964800 49 NB :=
  (chkN_sound [] sk_nil 3 5819681 215973964800 49 NB (by decide +kernel) rfl (by decide))

private theorem near825 : Good 3 273525007 10155275803200 49 NB :=
  (chkN_sound [] sk_nil 3 273525007 10155275803200 49 NB (by decide +kernel) rfl (by decide))

private theorem near826 : Good 3 12855675329 477302462208000 49 NB :=
  (chkN_sound [] sk_nil 3 12855675329 477302462208000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near827 : Good 4 123823 4499457600 21 NB :=
  (good_split (chkN_sound [(3, 2847929, 107986982400, 25), (3, 65502367, 2488200052800, 25), (3, 1506554441, 57233100672000, 25), (3, 34650752143, 1316365814913600, 25), (3, 3590867, 134983728000, 31), (3, 104135143, 3919027569600, 31), (3, 3838513, 143982643200, 33), (3, 3688810993, 138511302758400, 33), (3, 208146463, 7752565444800, 43), (3, 5819681, 215973964800, 49), (3, 273525007, 10155275803200, 49), (3, 12855675329, 477302462208000, 49)] (sk_cons near814 (sk_cons near816 (sk_cons near817 (sk_cons near818 (sk_cons near819 (sk_cons near820 (sk_cons near821 (sk_cons near822 (sk_cons near823 (sk_cons near824 (sk_cons near825 (sk_cons near826 sk_nil)))))))))))) 4 123823 4499457600 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 123823 4499457600 49 NB (by decide +kernel) rfl (by decide)))

private theorem near828 : Good 2 45507057491 1787323439616000 31 NB :=
  (chkN_sound [] sk_nil 2 45507057491 1787323439616000 31 NB (by decide +kernel) rfl (by decide))

private theorem near829 : Good 2 1677430181 65665155072000 33 NB :=
  (chkN_sound [] sk_nil 2 1677430181 65665155072000 33 NB (by decide +kernel) rfl (by decide))

private theorem near830 : Good 2 90960004331 3535658193408000 43 NB :=
  (chkN_sound [] sk_nil 2 90960004331 3535658193408000 43 NB (by decide +kernel) rfl (by decide))

private theorem near831 : Good 2 2326757993 90289588224000 45 NB :=
  (chkN_sound [] sk_nil 2 2326757993 90289588224000 45 NB (by decide +kernel) rfl (by decide))

private theorem near832 : Good 2 100050593699 3884504329728000 45 NB :=
  (chkN_sound [] sk_nil 2 100050593699 3884504329728000 45 NB (by decide +kernel) rfl (by decide))

private theorem near833 : Good 2 4302175529057 167035738214400000 45 NB :=
  (chkN_sound [] sk_nil 2 4302175529057 167035738214400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near834 : Good 2 2543200597 98497732608000 49 NB :=
  (chkN_sound [] sk_nil 2 2543200597 98497732608000 49 NB (by decide +kernel) rfl (by decide))

private theorem near835 : Good 2 119530428059 4631445468672000 49 NB :=
  (chkN_sound [] sk_nil 2 119530428059 4631445468672000 49 NB (by decide +kernel) rfl (by decide))

private theorem near836 : Good 2 5617930118773 217679989063680000 49 NB :=
  (chkN_sound [] sk_nil 2 5617930118773 217679989063680000 49 NB (by decide +kernel) rfl (by decide))

private theorem near837 : Good 2 151996818659 5874979342848000 55 NB :=
  (chkN_sound [] sk_nil 2 151996818659 5874979342848000 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near838 : Good 3 54110651 2052036096000 25 NB :=
  (good_split (chkN_sound [(2, 45507057491, 1787323439616000, 31), (2, 1677430181, 65665155072000, 33), (2, 90960004331, 3535658193408000, 43), (2, 2326757993, 90289588224000, 45), (2, 100050593699, 3884504329728000, 45), (2, 4302175529057, 167035738214400000, 45), (2, 2543200597, 98497732608000, 49), (2, 119530428059, 4631445468672000, 49), (2, 5617930118773, 217679989063680000, 49), (2, 151996818659, 5874979342848000, 55)] (sk_cons near828 (sk_cons near829 (sk_cons near830 (sk_cons near831 (sk_cons near832 (sk_cons near833 (sk_cons near834 (sk_cons near835 (sk_cons near836 (sk_cons near837 sk_nil)))))))))) 3 54110651 2052036096000 25 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 54110651 2052036096000 55 NB (by decide +kernel) rfl (by decide)))

private theorem near839 : Good 2 36091804217 1418469951360000 31 NB :=
  (chkN_sound [] sk_nil 2 36091804217 1418469951360000 31 NB (by decide +kernel) rfl (by decide))

private theorem near840 : Good 2 38580894163 1513034614784000 33 NB :=
  (chkN_sound [] sk_nil 2 38580894163 1513034614784000 33 NB (by decide +kernel) rfl (by decide))

private theorem near841 : Good 3 1244544973 47282331712000 25 NB :=
  (chkN_sound [(2, 36091804217, 1418469951360000, 31), (2, 38580894163, 1513034614784000, 33)] (sk_cons near839 (sk_cons near840 sk_nil)) 3 1244544973 47282331712000 25 NB (by decide +kernel) rfl (by decide))

private theorem near842 : Good 3 28624534379 1087579130880000 25 NB :=
  (chkN_sound [] sk_nil 3 28624534379 1087579130880000 25 NB (by decide +kernel) rfl (by decide))

private theorem near843 : Good 2 237496352513 9082824769920000 61 NB :=
  (chkN_sound [] sk_nil 2 237496352513 9082824769920000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near844 : Good 3 68226473 2565045120000 31 NB :=
  (good_split (chkN_sound [(2, 237496352513, 9082824769920000, 61)] (sk_cons near843 sk_nil) 3 68226473 2565045120000 31 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 68226473 2565045120000 65 NB (by decide +kernel) rfl (by decide)))

private theorem near845 : Good 3 1978567717 74471809984000 31 NB :=
  (chkN_sound [] sk_nil 3 1978567717 74471809984000 31 NB (by decide +kernel) rfl (by decide))

private theorem near846 : Good 3 72931747 2736048128000 33 NB :=
  (chkN_sound [] sk_nil 3 72931747 2736048128000 33 NB (by decide +kernel) rfl (by decide))

private theorem near847 : Good 3 3954782797 147319091392000 43 NB :=
  (chkN_sound [] sk_nil 3 3954782797 147319091392000 43 NB (by decide +kernel) rfl (by decide))

private theorem near848 : Good 3 101163391 3762066176000 45 NB :=
  (chkN_sound [] sk_nil 3 101163391 3762066176000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near849 : Good 4 2352637 85501504000 21 NB :=
  (good_split (chkN_sound [(3, 54110651, 2052036096000, 25), (3, 1244544973, 47282331712000, 25), (3, 28624534379, 1087579130880000, 25), (3, 68226473, 2565045120000, 31), (3, 1978567717, 74471809984000, 31), (3, 72931747, 2736048128000, 33), (3, 3954782797, 147319091392000, 43), (3, 101163391, 3762066176000, 45)] (sk_cons near838 (sk_cons near841 (sk_cons near842 (sk_cons near844 (sk_cons near845 (sk_cons near846 (sk_cons near847 (sk_cons near848 sk_nil)))))))) 4 2352637 85501504000 21 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2352637 85501504000 47 NB (by decide +kernel) rfl (by decide)))

private theorem near850 : Good 2 988006376609 38716046469619200 33 NB :=
  (chkN_sound [] sk_nil 2 988006376609 38716046469619200 33 NB (by decide +kernel) rfl (by decide))

private theorem near851 : Good 2 1728240082289 67177994025331200 43 NB :=
  (chkN_sound [] sk_nil 2 1728240082289 67177994025331200 43 NB (by decide +kernel) rfl (by decide))

private theorem near852 : Good 2 44208401867 1715514647193600 45 NB :=
  (chkN_sound [] sk_nil 2 44208401867 1715514647193600 45 NB (by decide +kernel) rfl (by decide))

private theorem near853 : Good 2 1900961280281 73806118798579200 45 NB :=
  (chkN_sound [] sk_nil 2 1900961280281 73806118798579200 45 NB (by decide +kernel) rfl (by decide))

private theorem near854 : Good 2 48320811343 1871470524211200 49 NB :=
  (chkN_sound [] sk_nil 2 48320811343 1871470524211200 49 NB (by decide +kernel) rfl (by decide))

private theorem near855 : Good 2 2271078133121 87998103607180800 49 NB :=
  (chkN_sound [] sk_nil 2 2271078133121 87998103607180800 49 NB (by decide +kernel) rfl (by decide))

private theorem near856 : Good 2 2887939554521 111625418975347200 55 NB :=
  (chkN_sound [] sk_nil 2 2887939554521 111625418975347200 55 NB (by decide +kernel) rfl (by decide))

private theorem near857 : Good 2 60658039771 2339338155264000 61 NB :=
  (chkN_sound [] sk_nil 2 60658039771 2339338155264000 61 NB (by decide +kernel) rfl (by decide))

private theorem near858 : Good 2 3578824346489 138059940129830400 61 NB :=
  (chkN_sound [] sk_nil 2 3578824346489 138059940129830400 61 NB (by decide +kernel) rfl (by decide))

private theorem near859 : Good 2 68882858723 2651249909299200 69 NB :=
  (chkN_sound [] sk_nil 2 68882858723 2651249909299200 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near860 : Good 3 1028102369 38988969254400 25 NB :=
  (good_split (chkN_sound [(2, 988006376609, 38716046469619200, 33), (2, 1728240082289, 67177994025331200, 43), (2, 44208401867, 1715514647193600, 45), (2, 1900961280281, 73806118798579200, 45), (2, 48320811343, 1871470524211200, 49), (2, 2271078133121, 87998103607180800, 49), (2, 2887939554521, 111625418975347200, 55), (2, 60658039771, 2339338155264000, 61), (2, 3578824346489, 138059940129830400, 61), (2, 68882858723, 2651249909299200, 69)] (sk_cons near850 (sk_cons near851 (sk_cons near852 (sk_cons near853 (sk_cons near854 (sk_cons near855 (sk_cons near856 (sk_cons near857 (sk_cons near858 (sk_cons near859 sk_nil)))))))))) 3 1028102369 38988969254400 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1028102369 38988969254400 69 NB (by decide +kernel) rfl (by decide)))

private theorem near861 : Good 3 23646354487 898370833236800 25 NB :=
  (chkN_sound [] sk_nil 3 23646354487 898370833236800 25 NB (by decide +kernel) rfl (by decide))

private theorem near862 : Good 3 1296302987 48736211568000 31 NB :=
  (chkN_sound [] sk_nil 3 1296302987 48736211568000 31 NB (by decide +kernel) rfl (by decide))

private theorem near863 : Good 3 1385703193 51985292339200 33 NB :=
  (chkN_sound [] sk_nil 3 1385703193 51985292339200 33 NB (by decide +kernel) rfl (by decide))

private theorem near864 : Good 4 44700103 1624540385600 21 NB :=
  (chkN_sound [(3, 1028102369, 38988969254400, 25), (3, 23646354487, 898370833236800, 25), (3, 1296302987, 48736211568000, 31), (3, 1385703193, 51985292339200, 33)] (sk_cons near860 (sk_cons near861 (sk_cons near862 (sk_cons near863 sk_nil)))) 4 44700103 1624540385600 21 NB (by decide +kernel) rfl (by decide))

private theorem near865 : Good 4 16136737183 586459315393600 21 NB :=
  (chkN_sound [] sk_nil 4 16136737183 586459315393600 21 NB (by decide +kernel) rfl (by decide))

private theorem near866 : Good 2 882408317 34573846369920 31 NB :=
  (chkN_sound [] sk_nil 2 882408317 34573846369920 31 NB (by decide +kernel) rfl (by decide))

private theorem near867 : Good 2 32526347 1270221680640 33 NB :=
  (chkN_sound [] sk_nil 2 32526347 1270221680640 33 NB (by decide +kernel) rfl (by decide))

private theorem near868 : Good 2 1008316757 39416566527360 33 NB :=
  (chkN_sound [] sk_nil 2 1008316757 39416566527360 33 NB (by decide +kernel) rfl (by decide))

private theorem near869 : Good 2 31257819467 1221953256775680 33 NB :=
  (chkN_sound [] sk_nil 2 31257819467 1221953256775680 33 NB (by decide +kernel) rfl (by decide))

private theorem near870 : Good 2 1966439065157 76460239872001920 39 NB :=
  (chkN_sound [] sk_nil 2 1966439065157 76460239872001920 39 NB (by decide +kernel) rfl (by decide))

private theorem near871 : Good 2 1763767397 68393498616960 43 NB :=
  (chkN_sound [] sk_nil 2 1763767397 68393498616960 43 NB (by decide +kernel) rfl (by decide))

private theorem near872 : Good 2 2964892994357 114971138341065600 43 NB :=
  (chkN_sound [] sk_nil 2 2964892994357 114971138341065600 43 NB (by decide +kernel) rfl (by decide))

private theorem near873 : Good 2 45117191 1746554810880 45 NB :=
  (chkN_sound [] sk_nil 2 45117191 1746554810880 45 NB (by decide +kernel) rfl (by decide))

private theorem near874 : Good 2 1940039213 75141551295360 45 NB :=
  (chkN_sound [] sk_nil 2 1940039213 75141551295360 45 NB (by decide +kernel) rfl (by decide))

private theorem near875 : Good 2 83421686159 3231126400128000 45 NB :=
  (chkN_sound [] sk_nil 2 83421686159 3231126400128000 45 NB (by decide +kernel) rfl (by decide))

private theorem near876 : Good 2 3587132504837 138938474899931520 45 NB :=
  (chkN_sound [] sk_nil 2 3587132504837 138938474899931520 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near877 : Good 3 1049237 39694427520 25 NB :=
  (good_split (chkN_sound [(2, 882408317, 34573846369920, 31), (2, 32526347, 1270221680640, 33), (2, 1008316757, 39416566527360, 33), (2, 31257819467, 1221953256775680, 33), (2, 1966439065157, 76460239872001920, 39), (2, 1763767397, 68393498616960, 43), (2, 2964892994357, 114971138341065600, 43), (2, 45117191, 1746554810880, 45), (2, 1940039213, 75141551295360, 45), (2, 83421686159, 3231126400128000, 45), (2, 3587132504837, 138938474899931520, 45)] (sk_cons near866 (sk_cons near867 (sk_cons near868 (sk_cons near869 (sk_cons near870 (sk_cons near871 (sk_cons near872 (sk_cons near873 (sk_cons near874 (sk_cons near875 (sk_cons near876 sk_nil))))))))))) 3 1049237 39694427520 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1049237 39694427520 45 NB (by decide +kernel) rfl (by decide)))

private theorem near878 : Good 2 20295391291 796639043440240 31 NB :=
  (chkN_sound [] sk_nil 2 20295391291 796639043440240 31 NB (by decide +kernel) rfl (by decide))

private theorem near879 : Good 2 748105981 29268024558080 33 NB :=
  (chkN_sound [] sk_nil 2 748105981 29268024558080 33 NB (by decide +kernel) rfl (by decide))

private theorem near880 : Good 2 718929847741 28155839624872960 33 NB :=
  (chkN_sound [] sk_nil 2 718929847741 28155839624872960 33 NB (by decide +kernel) rfl (by decide))

private theorem near881 : Good 2 40566650131 1575900197299120 43 NB :=
  (chkN_sound [] sk_nil 2 40566650131 1575900197299120 43 NB (by decide +kernel) rfl (by decide))

private theorem near882 : Good 2 1037695393 40243533767360 45 NB :=
  (chkN_sound [] sk_nil 2 1037695393 40243533767360 45 NB (by decide +kernel) rfl (by decide))

private theorem near883 : Good 2 1918698781657 74450537469616000 45 NB :=
  (chkN_sound [] sk_nil 2 1918698781657 74450537469616000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near884 : Good 3 24132451 914625767440 25 NB :=
  (good_split (chkN_sound [(2, 20295391291, 796639043440240, 31), (2, 748105981, 29268024558080, 33), (2, 718929847741, 28155839624872960, 33), (2, 40566650131, 1575900197299120, 43), (2, 1037695393, 40243533767360, 45), (2, 1918698781657, 74450537469616000, 45)] (sk_cons near878 (sk_cons near879 (sk_cons near880 (sk_cons near881 (sk_cons near882 (sk_cons near883 sk_nil)))))) 3 24132451 914625767440 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24132451 914625767440 45 NB (by decide +kernel) rfl (by decide)))

private theorem near885 : Good 2 533399564453 20890780259500800 33 NB :=
  (chkN_sound [] sk_nil 2 533399564453 20890780259500800 33 NB (by decide +kernel) rfl (by decide))

private theorem near886 : Good 2 933032953013 36248554266988800 43 NB :=
  (chkN_sound [] sk_nil 2 933032953013 36248554266988800 43 NB (by decide +kernel) rfl (by decide))

private theorem near887 : Good 2 23866994039 925674049766400 45 NB :=
  (chkN_sound [] sk_nil 2 23866994039 925674049766400 45 NB (by decide +kernel) rfl (by decide))

private theorem near888 : Good 2 1026280743677 39825022186540800 45 NB :=
  (chkN_sound [] sk_nil 2 1026280743677 39825022186540800 45 NB (by decide +kernel) rfl (by decide))

private theorem near889 : Good 2 26087179531 1009826236108800 49 NB :=
  (chkN_sound [] sk_nil 2 26087179531 1009826236108800 49 NB (by decide +kernel) rfl (by decide))

private theorem near890 : Good 2 1226097437957 47482871143699200 49 NB :=
  (chkN_sound [] sk_nil 2 1226097437957 47482871143699200 49 NB (by decide +kernel) rfl (by decide))

private theorem near891 : Good 2 1932116424413 74495722959609600 61 NB :=
  (chkN_sound [] sk_nil 2 1932116424413 74495722959609600 61 NB (by decide +kernel) rfl (by decide))

private theorem near892 : Good 2 37188106991 1430587167820800 69 NB :=
  (chkN_sound [] sk_nil 2 37188106991 1430587167820800 69 NB (by decide +kernel) rfl (by decide))

private theorem near893 : Good 2 2797988766293 107567532192172800 73 NB :=
  (chkN_sound [] sk_nil 2 2797988766293 107567532192172800 73 NB (by decide +kernel) rfl (by decide))

private theorem near894 : Good 2 40518385229 1556815447334400 75 NB :=
  (chkN_sound [] sk_nil 2 40518385229 1556815447334400 75 NB (by decide +kernel) rfl (by decide))

private theorem near895 : Good 2 2957842121717 113668565701996800 75 NB :=
  (chkN_sound [] sk_nil 2 2957842121717 113668565701996800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near896 : Good 3 555046373 21038046585600 25 NB :=
  (good_split (chkN_sound [(2, 533399564453, 20890780259500800, 33), (2, 933032953013, 36248554266988800, 43), (2, 23866994039, 925674049766400, 45), (2, 1026280743677, 39825022186540800, 45), (2, 26087179531, 1009826236108800, 49), (2, 1226097437957, 47482871143699200, 49), (2, 1932116424413, 74495722959609600, 61), (2, 37188106991, 1430587167820800, 69), (2, 2797988766293, 107567532192172800, 73), (2, 40518385229, 1556815447334400, 75), (2, 2957842121717, 113668565701996800, 75)] (sk_cons near885 (sk_cons near886 (sk_cons near887 (sk_cons near888 (sk_cons near889 (sk_cons near890 (sk_cons near891 (sk_cons near892 (sk_cons near893 (sk_cons near894 (sk_cons near895 sk_nil))))))))))) 3 555046373 21038046585600 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 555046373 21038046585600 75 NB (by decide +kernel) rfl (by decide)))

private theorem near897 : Good 2 600005129213 23226082819357440 49 NB :=
  (chkN_sound [] sk_nil 2 600005129213 23226082819357440 49 NB (by decide +kernel) rfl (by decide))

private theorem near898 : Good 2 855326460793 32903617327423040 69 NB :=
  (chkN_sound [] sk_nil 2 855326460793 32903617327423040 69 NB (by decide +kernel) rfl (by decide))

private theorem near899 : Good 2 906390727109 34839124229036160 73 NB :=
  (chkN_sound [] sk_nil 2 906390727109 34839124229036160 73 NB (by decide +kernel) rfl (by decide))

private theorem near900 : Good 2 931922860267 35806877679842720 75 NB :=
  (chkN_sound [] sk_nil 2 931922860267 35806877679842720 75 NB (by decide +kernel) rfl (by decide))

private theorem near901 : Good 3 12766066579 483876725403280 25 NB :=
  (chkN_sound [(2, 600005129213, 23226082819357440, 49), (2, 855326460793, 32903617327423040, 69), (2, 906390727109, 34839124229036160, 73), (2, 931922860267, 35806877679842720, 75)] (sk_cons near897 (sk_cons near898 (sk_cons near899 (sk_cons near900 sk_nil)))) 3 12766066579 483876725403280 25 NB (by decide +kernel) rfl (by decide))

private theorem near902 : Good 2 56886893 2183193513600 45 NB :=
  (chkN_sound [] sk_nil 2 56886893 2183193513600 45 NB (by decide +kernel) rfl (by decide))

private theorem near903 : Good 2 105183865157 4038908000160000 45 NB :=
  (chkN_sound [] sk_nil 2 105183865157 4038908000160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near904 : Good 2 62178697 2381665651200 49 NB :=
  (chkN_sound [] sk_nil 2 62178697 2381665651200 49 NB (by decide +kernel) rfl (by decide))

private theorem near905 : Good 2 2922398759 111987903640800 49 NB :=
  (chkN_sound [] sk_nil 2 2922398759 111987903640800 49 NB (by decide +kernel) rfl (by decide))

private theorem near906 : Good 2 137352741673 5263481089152000 49 NB :=
  (chkN_sound [] sk_nil 2 137352741673 5263481089152000 49 NB (by decide +kernel) rfl (by decide))

private theorem near907 : Good 2 6455578858631 247383660808178400 49 NB :=
  (chkN_sound [] sk_nil 2 6455578858631 247383660808178400 49 NB (by decide +kernel) rfl (by decide))

private theorem near908 : Good 2 3716169359 142056432487200 55 NB :=
  (chkN_sound [] sk_nil 2 3716169359 142056432487200 55 NB (by decide +kernel) rfl (by decide))

private theorem near909 : Good 2 10438719729431 399039198230402400 55 NB :=
  (chkN_sound [] sk_nil 2 10438719729431 399039198230402400 55 NB (by decide +kernel) rfl (by decide))

private theorem near910 : Good 2 271706353429 10366199746848000 61 NB :=
  (chkN_sound [] sk_nil 2 271706353429 10366199746848000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near911 : Good 3 1322951 49618034400 31 NB :=
  (good_split (chkN_sound [(2, 56886893, 2183193513600, 45), (2, 105183865157, 4038908000160000, 45), (2, 62178697, 2381665651200, 49), (2, 2922398759, 111987903640800, 49), (2, 137352741673, 5263481089152000, 49), (2, 6455578858631, 247383660808178400, 49), (2, 3716169359, 142056432487200, 55), (2, 10438719729431, 399039198230402400, 55), (2, 271706353429, 10366199746848000, 61)] (sk_cons near902 (sk_cons near903 (sk_cons near904 (sk_cons near905 (sk_cons near906 (sk_cons near907 (sk_cons near908 (sk_cons near909 (sk_cons near910 sk_nil))))))))) 3 1322951 49618034400 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1322951 49618034400 61 NB (by decide +kernel) rfl (by decide)))

private theorem near912 : Good 2 3050332089553 117262962271312000 45 NB :=
  (chkN_sound [] sk_nil 2 3050332089553 117262962271312000 45 NB (by decide +kernel) rfl (by decide))

private theorem near913 : Good 2 1803182213 69147692739840 49 NB :=
  (chkN_sound [] sk_nil 2 1803182213 69147692739840 49 NB (by decide +kernel) rfl (by decide))

private theorem near914 : Good 2 84749564011 3251382135704560 49 NB :=
  (chkN_sound [] sk_nil 2 84749564011 3251382135704560 49 NB (by decide +kernel) rfl (by decide))

private theorem near915 : Good 2 3983229508517 152816400955046400 49 NB :=
  (chkN_sound [] sk_nil 2 3983229508517 152816400955046400 49 NB (by decide +kernel) rfl (by decide))

private theorem near916 : Good 2 107768911411 4124371756545040 55 NB :=
  (chkN_sound [] sk_nil 2 107768911411 4124371756545040 55 NB (by decide +kernel) rfl (by decide))

private theorem near917 : Good 2 7879484249441 300965332650153600 61 NB :=
  (chkN_sound [] sk_nil 2 7879484249441 300965332650153600 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near918 : Good 3 38365579 1440576932080 31 NB :=
  (good_split (chkN_sound [(2, 3050332089553, 117262962271312000, 45), (2, 1803182213, 69147692739840, 49), (2, 84749564011, 3251382135704560, 49), (2, 3983229508517, 152816400955046400, 49), (2, 107768911411, 4124371756545040, 55), (2, 7879484249441, 300965332650153600, 61)] (sk_cons near912 (sk_cons near913 (sk_cons near914 (sk_cons near915 (sk_cons near916 (sk_cons near917 sk_nil)))))) 3 38365579 1440576932080 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38365579 1440576932080 61 NB (by decide +kernel) rfl (by decide)))

private theorem near919 : Good 3 1112601791 41778384964800 31 NB :=
  (chkN_sound [] sk_nil 3 1112601791 41778384964800 31 NB (by decide +kernel) rfl (by decide))

private theorem near920 : Good 2 146825344547 5614379828428800 49 NB :=
  (chkN_sound [] sk_nil 2 146825344547 5614379828428800 49 NB (by decide +kernel) rfl (by decide))

private theorem near921 : Good 2 3972456901 151526861319680 55 NB :=
  (chkN_sound [] sk_nil 2 3972456901 151526861319680 55 NB (by decide +kernel) rfl (by decide))

private theorem near922 : Good 3 1414189 52925903360 33 NB :=
  (chkN_sound [(2, 146825344547, 5614379828428800, 49), (2, 3972456901, 151526861319680, 55)] (sk_cons near920 (sk_cons near921 sk_nil)) 3 1414189 52925903360 33 NB (by decide +kernel) rfl (by decide))

private theorem near923 : Good 3 1359035629 50914719032320 33 NB :=
  (chkN_sound [] sk_nil 3 1359035629 50914719032320 33 NB (by decide +kernel) rfl (by decide))

private theorem near924 : Good 3 85497350659 3185843328000080 39 NB :=
  (chkN_sound [] sk_nil 3 85497350659 3185843328000080 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near925 : Good 4 45619 1653934480 21 NB :=
  (good_split (chkN_sound [(3, 1049237, 39694427520, 25), (3, 24132451, 914625767440, 25), (3, 555046373, 21038046585600, 25), (3, 12766066579, 483876725403280, 25), (3, 1322951, 49618034400, 31), (3, 38365579, 1440576932080, 31), (3, 1112601791, 41778384964800, 31), (3, 1414189, 52925903360, 33), (3, 1359035629, 50914719032320, 33), (3, 85497350659, 3185843328000080, 39)] (sk_cons near877 (sk_cons near884 (sk_cons near896 (sk_cons near901 (sk_cons near911 (sk_cons near918 (sk_cons near919 (sk_cons near922 (sk_cons near923 (sk_cons near924 sk_nil)))))))))) 4 45619 1653934480 21 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 45619 1653934480 39 NB (by decide +kernel) rfl (by decide)))

private theorem near926 : Good 2 16765758023 658631773346976 31 NB :=
  (chkN_sound [] sk_nil 2 16765758023 658631773346976 31 NB (by decide +kernel) rfl (by decide))

private theorem near927 : Good 2 69395485943 2677629287510496 61 NB :=
  (chkN_sound [] sk_nil 2 69395485943 2677629287510496 61 NB (by decide +kernel) rfl (by decide))

private theorem near928 : Good 2 1335678701 51420161409408 69 NB :=
  (chkN_sound [] sk_nil 2 1335678701 51420161409408 69 NB (by decide +kernel) rfl (by decide))

private theorem near929 : Good 2 5995861688789 230876524728241920 69 NB :=
  (chkN_sound [] sk_nil 2 5995861688789 230876524728241920 69 NB (by decide +kernel) rfl (by decide))

private theorem near930 : Good 2 100494870623 3866342430680928 73 NB :=
  (chkN_sound [] sk_nil 2 100494870623 3866342430680928 73 NB (by decide +kernel) rfl (by decide))

private theorem near931 : Good 2 1455291719 55957234474944 75 NB :=
  (chkN_sound [] sk_nil 2 1455291719 55957234474944 75 NB (by decide +kernel) rfl (by decide))

private theorem near932 : Good 2 7755249570551 298252059751451520 75 NB :=
  (chkN_sound [] sk_nil 2 7755249570551 298252059751451520 75 NB (by decide +kernel) rfl (by decide))

private theorem near933 : Good 2 1574904737 60494307540480 81 NB :=
  (chkN_sound [] sk_nil 2 1574904737 60494307540480 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near934 : Good 3 19935503 756178844256 25 NB :=
  (good_split (chkN_sound [(2, 16765758023, 658631773346976, 31), (2, 69395485943, 2677629287510496, 61), (2, 1335678701, 51420161409408, 69), (2, 5995861688789, 230876524728241920, 69), (2, 100494870623, 3866342430680928, 73), (2, 1455291719, 55957234474944, 75), (2, 7755249570551, 298252059751451520, 75), (2, 1574904737, 60494307540480, 81)] (sk_cons near926 (sk_cons near927 (sk_cons near928 (sk_cons near929 (sk_cons near930 (sk_cons near931 (sk_cons near932 (sk_cons near933 sk_nil)))))))) 3 19935503 756178844256 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 19935503 756178844256 81 NB (by decide +kernel) rfl (by decide)))

private theorem near935 : Good 2 1596096176689 61697041499721012 61 NB :=
  (chkN_sound [] sk_nil 2 1596096176689 61697041499721012 61 NB (by decide +kernel) rfl (by decide))

private theorem near936 : Good 2 30720610123 1184806219141776 69 NB :=
  (chkN_sound [] sk_nil 2 30720610123 1184806219141776 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near937 : Good 3 458516569 17423620869732 25 NB :=
  (good_split (chkN_sound [(2, 1596096176689, 61697041499721012, 61), (2, 30720610123, 1184806219141776, 69)] (sk_cons near935 (sk_cons near936 sk_nil)) 3 458516569 17423620869732 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 458516569 17423620869732 73 NB (by decide +kernel) rfl (by decide)))

private theorem near938 : Good 3 25136069 945223555320 31 NB :=
  (chkN_sound [] sk_nil 3 25136069 945223555320 31 NB (by decide +kernel) rfl (by decide))

private theorem near939 : Good 3 728946001 27442990556124 31 NB :=
  (chkN_sound [] sk_nil 3 728946001 27442990556124 31 NB (by decide +kernel) rfl (by decide))

private theorem near940 : Good 3 26869591 1008238459008 33 NB :=
  (chkN_sound [] sk_nil 3 26869591 1008238459008 33 NB (by decide +kernel) rfl (by decide))

private theorem near941 : Good 3 25821676951 969925397565696 33 NB :=
  (chkN_sound [] sk_nil 3 25821676951 969925397565696 33 NB (by decide +kernel) rfl (by decide))

private theorem near942 : Good 3 1457025241 54287339527212 43 NB :=
  (chkN_sound [] sk_nil 3 1457025241 54287339527212 43 NB (by decide +kernel) rfl (by decide))

private theorem near943 : Good 3 1602641089 59643606340692 45 NB :=
  (chkN_sound [] sk_nil 3 1602641089 59643606340692 45 NB (by decide +kernel) rfl (by decide))

private theorem near944 : Good 3 68913566827 2564706580101600 45 NB :=
  (chkN_sound [] sk_nil 3 68913566827 2564706580101600 45 NB (by decide +kernel) rfl (by decide))

private theorem near945 : Good 3 40737767 1512357688512 49 NB :=
  (chkN_sound [] sk_nil 3 40737767 1512357688512 49 NB (by decide +kernel) rfl (by decide))

private theorem near946 : Good 3 1914675049 71112318811908 49 NB :=
  (chkN_sound [] sk_nil 3 1914675049 71112318811908 49 NB (by decide +kernel) rfl (by decide))

private theorem near947 : Good 3 89989727303 3342310491611520 49 NB :=
  (chkN_sound [] sk_nil 3 89989727303 3342310491611520 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near948 : Good 4 866761 31507451844 21 NB :=
  (good_split (chkN_sound [(3, 19935503, 756178844256, 25), (3, 458516569, 17423620869732, 25), (3, 25136069, 945223555320, 31), (3, 728946001, 27442990556124, 31), (3, 26869591, 1008238459008, 33), (3, 25821676951, 969925397565696, 33), (3, 1457025241, 54287339527212, 43), (3, 1602641089, 59643606340692, 45), (3, 68913566827, 2564706580101600, 45), (3, 40737767, 1512357688512, 49), (3, 1914675049, 71112318811908, 49), (3, 89989727303, 3342310491611520, 49)] (sk_cons near934 (sk_cons near937 (sk_cons near938 (sk_cons near939 (sk_cons near940 (sk_cons near941 (sk_cons near942 (sk_cons near943 (sk_cons near944 (sk_cons near945 (sk_cons near946 (sk_cons near947 sk_nil)))))))))))) 4 866761 31507451844 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 866761 31507451844 49 NB (by decide +kernel) rfl (by decide)))

private theorem near949 : Good 2 10984462153 431081482867200 31 NB :=
  (chkN_sound [] sk_nil 2 10984462153 431081482867200 31 NB (by decide +kernel) rfl (by decide))

private theorem near950 : Good 2 636720030317 24758446499339520 43 NB :=
  (chkN_sound [] sk_nil 2 636720030317 24758446499339520 43 NB (by decide +kernel) rfl (by decide))

private theorem near951 : Good 2 16287305951 632252841538560 45 NB :=
  (chkN_sound [] sk_nil 2 16287305951 632252841538560 45 NB (by decide +kernel) rfl (by decide))

private theorem near952 : Good 2 700354155893 27201241568920320 45 NB :=
  (chkN_sound [] sk_nil 2 700354155893 27201241568920320 45 NB (by decide +kernel) rfl (by decide))

private theorem near953 : Good 2 17802404179 689730372587520 49 NB :=
  (chkN_sound [] sk_nil 2 17802404179 689730372587520 49 NB (by decide +kernel) rfl (by decide))

private theorem near954 : Good 2 836712996413 32431696894375680 49 NB :=
  (chkN_sound [] sk_nil 2 836712996413 32431696894375680 49 NB (by decide +kernel) rfl (by decide))

private theorem near955 : Good 2 22347698863 862162965734400 61 NB :=
  (chkN_sound [] sk_nil 2 22347698863 862162965734400 61 NB (by decide +kernel) rfl (by decide))

private theorem near956 : Good 2 1318514232917 50881984361091840 61 NB :=
  (chkN_sound [] sk_nil 2 1318514232917 50881984361091840 61 NB (by decide +kernel) rfl (by decide))

private theorem near957 : Good 2 25377895319 977118027832320 69 NB :=
  (chkN_sound [] sk_nil 2 25377895319 977118027832320 69 NB (by decide +kernel) rfl (by decide))

private theorem near958 : Good 2 1909402541837 73470654063333120 73 NB :=
  (chkN_sound [] sk_nil 2 1909402541837 73470654063333120 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near959 : Good 3 378774557 14369382762240 25 NB :=
  (good_split (chkN_sound [(2, 10984462153, 431081482867200, 31), (2, 636720030317, 24758446499339520, 43), (2, 16287305951, 632252841538560, 45), (2, 700354155893, 27201241568920320, 45), (2, 17802404179, 689730372587520, 49), (2, 836712996413, 32431696894375680, 49), (2, 22347698863, 862162965734400, 61), (2, 1318514232917, 50881984361091840, 61), (2, 25377895319, 977118027832320, 69), (2, 1909402541837, 73470654063333120, 73)] (sk_cons near949 (sk_cons near950 (sk_cons near951 (sk_cons near952 (sk_cons near953 (sk_cons near954 (sk_cons near955 (sk_cons near956 (sk_cons near957 (sk_cons near958 sk_nil)))))))))) 3 378774557 14369382762240 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 378774557 14369382762240 73 NB (by decide +kernel) rfl (by decide)))

private theorem near960 : Good 3 8711814811 331094527813280 25 NB :=
  (chkN_sound [] sk_nil 3 8711814811 331094527813280 25 NB (by decide +kernel) rfl (by decide))

private theorem near961 : Good 3 477585311 17961728452800 31 NB :=
  (chkN_sound [] sk_nil 3 477585311 17961728452800 31 NB (by decide +kernel) rfl (by decide))

private theorem near962 : Good 3 510522229 19159177016320 33 NB :=
  (chkN_sound [] sk_nil 3 510522229 19159177016320 33 NB (by decide +kernel) rfl (by decide))

private theorem near963 : Good 4 16468459 598724281760 21 NB :=
  (chkN_sound [(3, 378774557, 14369382762240, 25), (3, 8711814811, 331094527813280, 25), (3, 477585311, 17961728452800, 31), (3, 510522229, 19159177016320, 33)] (sk_cons near959 (sk_cons near960 (sk_cons near961 (sk_cons near962 sk_nil)))) 4 16468459 598724281760 21 NB (by decide +kernel) rfl (by decide))

private theorem near964 : Good 2 338245679401 13104972345788928 49 NB :=
  (chkN_sound [] sk_nil 2 338245679401 13104972345788928 49 NB (by decide +kernel) rfl (by decide))

private theorem near965 : Good 2 482180011061 18565377489867648 69 NB :=
  (chkN_sound [] sk_nil 2 482180011061 18565377489867648 69 NB (by decide +kernel) rfl (by decide))

private theorem near966 : Good 2 525360310559 20203499033091264 75 NB :=
  (chkN_sound [] sk_nil 2 525360310559 20203499033091264 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near967 : Good 3 7196716583 273020257203936 25 NB :=
  (good_split (chkN_sound [(2, 338245679401, 13104972345788928, 49), (2, 482180011061, 18565377489867648, 69), (2, 525360310559, 20203499033091264, 75)] (sk_cons near964 (sk_cons near965 (sk_cons near966 sk_nil))) 3 7196716583 273020257203936 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7196716583 273020257203936 75 NB (by decide +kernel) rfl (by decide)))

private theorem near968 : Good 4 312900721 11375844050164 21 NB :=
  (chkN_sound [(3, 7196716583, 273020257203936, 25)] (sk_cons near967 sk_nil) 4 312900721 11375844050164 21 NB (by decide +kernel) rfl (by decide))

private theorem near969 : Good 4 112957160281 4106681356043684 21 NB :=
  (chkN_sound [] sk_nil 4 112957160281 4106681356043684 21 NB (by decide +kernel) rfl (by decide))

private theorem near970 : Good 2 95061921437 3682150626971520 45 NB :=
  (chkN_sound [] sk_nil 2 95061921437 3682150626971520 45 NB (by decide +kernel) rfl (by decide))

private theorem near971 : Good 2 4087662621791 158334422100096000 45 NB :=
  (chkN_sound [] sk_nil 2 4087662621791 158334422100096000 45 NB (by decide +kernel) rfl (by decide))

private theorem near972 : Good 2 2416392811 93366735390720 49 NB :=
  (chkN_sound [] sk_nil 2 2416392811 93366735390720 49 NB (by decide +kernel) rfl (by decide))

private theorem near973 : Good 2 113570462117 4390181703684480 49 NB :=
  (chkN_sound [] sk_nil 2 113570462117 4390181703684480 49 NB (by decide +kernel) rfl (by decide))

private theorem near974 : Good 2 5337811719499 206340485213491200 49 NB :=
  (chkN_sound [] sk_nil 2 5337811719499 206340485213491200 49 NB (by decide +kernel) rfl (by decide))

private theorem near975 : Good 2 144418029917 5568936737992320 55 NB :=
  (chkN_sound [] sk_nil 2 144418029917 5568936737992320 55 NB (by decide +kernel) rfl (by decide))

private theorem near976 : Good 2 3033344167 116708419238400 61 NB :=
  (chkN_sound [] sk_nil 2 3033344167 116708419238400 61 NB (by decide +kernel) rfl (by decide))

private theorem near977 : Good 2 178967305853 6887741875386240 61 NB :=
  (chkN_sound [] sk_nil 2 178967305853 6887741875386240 61 NB (by decide +kernel) rfl (by decide))

private theorem near978 : Good 2 3444645071 132269541803520 69 NB :=
  (chkN_sound [] sk_nil 2 3444645071 132269541803520 69 NB (by decide +kernel) rfl (by decide))

private theorem near979 : Good 2 259170982133 9945502459432320 73 NB :=
  (chkN_sound [] sk_nil 2 259170982133 9945502459432320 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near980 : Good 3 51412613 1945140320640 25 NB :=
  (good_split (chkN_sound [(2, 95061921437, 3682150626971520, 45), (2, 4087662621791, 158334422100096000, 45), (2, 2416392811, 93366735390720, 49), (2, 113570462117, 4390181703684480, 49), (2, 5337811719499, 206340485213491200, 49), (2, 144418029917, 5568936737992320, 55), (2, 3033344167, 116708419238400, 61), (2, 178967305853, 6887741875386240, 61), (2, 3444645071, 132269541803520, 69), (2, 259170982133, 9945502459432320, 73)] (sk_cons near970 (sk_cons near971 (sk_cons near972 (sk_cons near973 (sk_cons near974 (sk_cons near975 (sk_cons near976 (sk_cons near977 (sk_cons near978 (sk_cons near979 sk_nil)))))))))) 3 51412613 1945140320640 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51412613 1945140320640 73 NB (by decide +kernel) rfl (by decide)))

private theorem near981 : Good 2 4116248034619 158705052378691280 61 NB :=
  (chkN_sound [] sk_nil 2 4116248034619 158705052378691280 61 NB (by decide +kernel) rfl (by decide))

private theorem near982 : Good 2 79226836633 3047710692389440 69 NB :=
  (chkN_sound [] sk_nil 2 79226836633 3047710692389440 69 NB (by decide +kernel) rfl (by decide))

private theorem near983 : Good 2 6301489737571 242158542220296240 75 NB :=
  (chkN_sound [] sk_nil 2 6301489737571 242158542220296240 75 NB (by decide +kernel) rfl (by decide))

private theorem near984 : Good 3 1182490099 44819274888080 25 NB :=
  (chkN_sound [(2, 4116248034619, 158705052378691280, 61), (2, 79226836633, 3047710692389440, 69), (2, 6301489737571, 242158542220296240, 75)] (sk_cons near981 (sk_cons near982 (sk_cons near983 sk_nil))) 3 1182490099 44819274888080 25 NB (by decide +kernel) rfl (by decide))

private theorem near985 : Good 3 69295261 2593520427520 33 NB :=
  (chkN_sound [] sk_nil 3 69295261 2593520427520 33 NB (by decide +kernel) rfl (by decide))

private theorem near986 : Good 3 91648571 3403995561120 43 NB :=
  (chkN_sound [] sk_nil 3 91648571 3403995561120 43 NB (by decide +kernel) rfl (by decide))

private theorem near987 : Good 3 3757591411 139644865519280 43 NB :=
  (chkN_sound [] sk_nil 3 3757591411 139644865519280 43 NB (by decide +kernel) rfl (by decide))

private theorem near988 : Good 3 154061247851 5725520533803840 43 NB :=
  (chkN_sound [] sk_nil 3 154061247851 5725520533803840 43 NB (by decide +kernel) rfl (by decide))

private theorem near989 : Good 3 96119233 3566090587840 45 NB :=
  (chkN_sound [] sk_nil 3 96119233 3566090587840 45 NB (by decide +kernel) rfl (by decide))

private theorem near990 : Good 3 4133127019 153422942790480 45 NB :=
  (chkN_sound [] sk_nil 3 4133127019 153422942790480 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near991 : Good 4 2235331 81047513360 21 NB :=
  (good_split (chkN_sound [(3, 51412613, 1945140320640, 25), (3, 1182490099, 44819274888080, 25), (3, 69295261, 2593520427520, 33), (3, 91648571, 3403995561120, 43), (3, 3757591411, 139644865519280, 43), (3, 154061247851, 5725520533803840, 43), (3, 96119233, 3566090587840, 45), (3, 4133127019, 153422942790480, 45)] (sk_cons near980 (sk_cons near984 (sk_cons near985 (sk_cons near986 (sk_cons near987 (sk_cons near988 (sk_cons near989 (sk_cons near990 sk_nil)))))))) 4 2235331 81047513360 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2235331 81047513360 45 NB (by decide +kernel) rfl (by decide)))

private theorem near992 : Good 3 976839647 37054923108192 25 NB :=
  (chkN_sound [] sk_nil 3 976839647 37054923108192 25 NB (by decide +kernel) rfl (by decide))

private theorem near993 : Good 4 42471289 1543955129508 21 NB :=
  (chkN_sound [(3, 976839647, 37054923108192, 25)] (sk_cons near992 sk_nil) 4 42471289 1543955129508 21 NB (by decide +kernel) rfl (by decide))

private theorem near994 : Good 3 18559953293 704140796071680 25 NB :=
  (chkN_sound [] sk_nil 3 18559953293 704140796071680 25 NB (by decide +kernel) rfl (by decide))

private theorem near995 : Good 4 806954491 29339199836320 21 NB :=
  (chkN_sound [(3, 18559953293, 704140796071680, 25)] (sk_cons near994 sk_nil) 4 806954491 29339199836320 21 NB (by decide +kernel) rfl (by decide))

private theorem near996 : Good 4 15332135329 557448849265748 21 NB :=
  (chkN_sound [] sk_nil 4 15332135329 557448849265748 21 NB (by decide +kernel) rfl (by decide))

private theorem near997 : Good 2 345852647651 13520684441088000 33 NB :=
  (chkN_sound [] sk_nil 2 345852647651 13520684441088000 33 NB (by decide +kernel) rfl (by decide))

private theorem near998 : Good 2 604972217171 23460361824768000 43 NB :=
  (chkN_sound [] sk_nil 2 604972217171 23460361824768000 43 NB (by decide +kernel) rfl (by decide))

private theorem near999 : Good 2 15475196513 599103842304000 45 NB :=
  (chkN_sound [] sk_nil 2 15475196513 599103842304000 45 NB (by decide +kernel) rfl (by decide))

private theorem near1000 : Good 2 665433450059 25775081215488000 45 NB :=
  (chkN_sound [] sk_nil 2 665433450059 25775081215488000 45 NB (by decide +kernel) rfl (by decide))

private theorem near1001 : Good 2 16914749677 653567827968000 49 NB :=
  (chkN_sound [] sk_nil 2 16914749677 653567827968000 49 NB (by decide +kernel) rfl (by decide))

private theorem near1002 : Good 2 794993234819 30731303910912000 49 NB :=
  (chkN_sound [] sk_nil 2 794993234819 30731303910912000 49 NB (by decide +kernel) rfl (by decide))

private theorem near1003 : Good 2 1010926209419 38982597739008000 55 NB :=
  (chkN_sound [] sk_nil 2 1010926209419 38982597739008000 55 NB (by decide +kernel) rfl (by decide))

private theorem near1004 : Good 2 21233409169 816959784960000 61 NB :=
  (chkN_sound [] sk_nil 2 21233409169 816959784960000 61 NB (by decide +kernel) rfl (by decide))

private theorem near1005 : Good 2 1252771140971 48214243309056000 61 NB :=
  (chkN_sound [] sk_nil 2 1252771140971 48214243309056000 61 NB (by decide +kernel) rfl (by decide))

private theorem near1006 : Good 2 24112515497 925887756288000 69 NB :=
  (chkN_sound [] sk_nil 2 24112515497 925887756288000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1007 : Good 3 359888291 13615996416000 25 NB :=
  (good_split (chkN_sound [(2, 345852647651, 13520684441088000, 33), (2, 604972217171, 23460361824768000, 43), (2, 15475196513, 599103842304000, 45), (2, 665433450059, 25775081215488000, 45), (2, 16914749677, 653567827968000, 49), (2, 794993234819, 30731303910912000, 49), (2, 1010926209419, 38982597739008000, 55), (2, 21233409169, 816959784960000, 61), (2, 1252771140971, 48214243309056000, 61), (2, 24112515497, 925887756288000, 69)] (sk_cons near997 (sk_cons near998 (sk_cons near999 (sk_cons near1000 (sk_cons near1001 (sk_cons near1002 (sk_cons near1003 (sk_cons near1004 (sk_cons near1005 (sk_cons near1006 sk_nil)))))))))) 3 359888291 13615996416000 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 359888291 13615996416000 69 NB (by decide +kernel) rfl (by decide)))

private theorem near1008 : Good 3 8277430693 313735250752000 25 NB :=
  (chkN_sound [] sk_nil 3 8277430693 313735250752000 25 NB (by decide +kernel) rfl (by decide))

private theorem near1009 : Good 3 453772193 17019995520000 31 NB :=
  (chkN_sound [] sk_nil 3 453772193 17019995520000 31 NB (by decide +kernel) rfl (by decide))

private theorem near1010 : Good 3 15037071637 563361851712000 33 NB :=
  (chkN_sound [] sk_nil 3 15037071637 563361851712000 33 NB (by decide +kernel) rfl (by decide))

private theorem near1011 : Good 3 21421176973 798237789888000 39 NB :=
  (chkN_sound [] sk_nil 3 21421176973 798237789888000 39 NB (by decide +kernel) rfl (by decide))

private theorem near1012 : Good 3 641539997 23827993728000 43 NB :=
  (chkN_sound [] sk_nil 3 641539997 23827993728000 43 NB (by decide +kernel) rfl (by decide))

private theorem near1013 : Good 3 26303139877 977515076032000 43 NB :=
  (chkN_sound [] sk_nil 3 26303139877 977515076032000 43 NB (by decide +kernel) rfl (by decide))

private theorem near1014 : Good 3 28931889133 1073961717312000 45 NB :=
  (chkN_sound [] sk_nil 3 28931889133 1073961717312000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1015 : Good 4 15647317 567333184000 21 NB :=
  (good_split (chkN_sound [(3, 359888291, 13615996416000, 25), (3, 8277430693, 313735250752000, 25), (3, 453772193, 17019995520000, 31), (3, 15037071637, 563361851712000, 33), (3, 21421176973, 798237789888000, 39), (3, 641539997, 23827993728000, 43), (3, 26303139877, 977515076032000, 43), (3, 28931889133, 1073961717312000, 45)] (sk_cons near1007 (sk_cons near1008 (sk_cons near1009 (sk_cons near1010 (sk_cons near1011 (sk_cons near1012 (sk_cons near1013 (sk_cons near1014 sk_nil)))))))) 4 15647317 567333184000 21 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 15647317 567333184000 47 NB (by decide +kernel) rfl (by decide)))

private theorem near1016 : Good 3 6837877529 259384731724800 25 NB :=
  (chkN_sound [] sk_nil 3 6837877529 259384731724800 25 NB (by decide +kernel) rfl (by decide))

private theorem near1017 : Good 4 297299023 10807697155200 21 NB :=
  (chkN_sound [(3, 6837877529, 259384731724800, 25)] (sk_cons near1016 sk_nil) 4 297299023 10807697155200 21 NB (by decide +kernel) rfl (by decide))

private theorem near1018 : Good 4 5648681437 205374612608000 21 NB :=
  (chkN_sound [] sk_nil 4 5648681437 205374612608000 21 NB (by decide +kernel) rfl (by decide))

private theorem near1019 : Good 4 107324947303 3902146006211200 21 NB :=
  (chkN_sound [] sk_nil 4 107324947303 3902146006211200 21 NB (by decide +kernel) rfl (by decide))

private theorem near1020 : Good 3 17634526259 667183937756160 25 NB :=
  (chkN_sound [] sk_nil 3 17634526259 667183937756160 25 NB (by decide +kernel) rfl (by decide))

private theorem near1021 : Good 4 766718533 27799330739840 21 NB :=
  (chkN_sound [(3, 17634526259, 667183937756160, 25)] (sk_cons near1020 sk_nil) 4 766718533 27799330739840 21 NB (by decide +kernel) rfl (by decide))

private theorem near1022 : Good 4 14567652127 529577250593952 21 NB :=
  (chkN_sound [] sk_nil 4 14567652127 529577250593952 21 NB (by decide +kernel) rfl (by decide))

private theorem near1023 : Good 4 5367029731 194595315769360 21 NB :=
  (chkN_sound [] sk_nil 4 5367029731 194595315769360 21 NB (by decide +kernel) rfl (by decide))

private theorem near1024 : Good 4 101973564889 3707040765406308 21 NB :=
  (chkN_sound [] sk_nil 4 101973564889 3707040765406308 21 NB (by decide +kernel) rfl (by decide))

private theorem near1025 : Good 4 161 5668608 25 NB :=
  (chkN_sound [] sk_nil 4 161 5668608 25 NB (by decide +kernel) rfl (by decide))

private theorem near1026 : Good 4 3703 130614176 25 NB :=
  (chkN_sound [] sk_nil 4 3703 130614176 25 NB (by decide +kernel) rfl (by decide))

private theorem near1027 : Good 4 85169 3004362240 25 NB :=
  (chkN_sound [] sk_nil 4 85169 3004362240 25 NB (by decide +kernel) rfl (by decide))

private theorem near1028 : Good 4 1958887 69100567712 25 NB :=
  (chkN_sound [] sk_nil 4 1958887 69100567712 25 NB (by decide +kernel) rfl (by decide))

private theorem near1029 : Good 4 1036251223 36554205988256 25 NB :=
  (chkN_sound [] sk_nil 4 1036251223 36554205988256 25 NB (by decide +kernel) rfl (by decide))

private theorem near1030 : Good 4 23833778129 840746737966080 25 NB :=
  (chkN_sound [] sk_nil 4 23833778129 840746737966080 25 NB (by decide +kernel) rfl (by decide))

private theorem near1031 : Good 3 41699 1534775616 39 NB :=
  (chkN_sound [] sk_nil 3 41699 1534775616 39 NB (by decide +kernel) rfl (by decide))

private theorem near1032 : Good 3 2112179447 77797816363872 39 NB :=
  (chkN_sound [] sk_nil 3 2112179447 77797816363872 39 NB (by decide +kernel) rfl (by decide))

private theorem near1033 : Good 3 1894487 69589957536 43 NB :=
  (chkN_sound [] sk_nil 3 1894487 69589957536 43 NB (by decide +kernel) rfl (by decide))

private theorem near1034 : Good 3 3184632647 116982414948960 43 NB :=
  (chkN_sound [] sk_nil 3 3184632647 116982414948960 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1035 : Good 4 1127 40388832 25 NB :=
  (good_split (chkN_sound [(3, 41699, 1534775616, 39), (3, 2112179447, 77797816363872, 39), (3, 1894487, 69589957536, 43), (3, 3184632647, 116982414948960, 43)] (sk_cons near1031 (sk_cons near1032 (sk_cons near1033 (sk_cons near1034 sk_nil)))) 4 1127 40388832 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1127 40388832 43 NB (by decide +kernel) rfl (by decide)))

private theorem near1036 : Good 4 25921 930626004 25 NB :=
  (chkN_sound [] sk_nil 4 25921 930626004 25 NB (by decide +kernel) rfl (by decide))

private theorem near1037 : Good 4 596183 21406080960 25 NB :=
  (chkN_sound [] sk_nil 4 596183 21406080960 25 NB (by decide +kernel) rfl (by decide))

private theorem near1038 : Good 4 13712209 492341544948 25 NB :=
  (chkN_sound [] sk_nil 4 13712209 492341544948 25 NB (by decide +kernel) rfl (by decide))

private theorem near1039 : Good 4 7253758561 260448717666324 25 NB :=
  (chkN_sound [] sk_nil 4 7253758561 260448717666324 25 NB (by decide +kernel) rfl (by decide))

private theorem near1040 : Good 3 228781 8502912000 31 NB :=
  (chkN_sound [] sk_nil 3 228781 8502912000 31 NB (by decide +kernel) rfl (by decide))

private theorem near1041 : Good 3 6634649 246867878400 31 NB :=
  (chkN_sound [] sk_nil 3 6634649 246867878400 31 NB (by decide +kernel) rfl (by decide))

private theorem near1042 : Good 3 244559 9069772800 33 NB :=
  (chkN_sound [] sk_nil 3 244559 9069772800 33 NB (by decide +kernel) rfl (by decide))

private theorem near1043 : Good 3 7285657169 270479047872000 33 NB :=
  (chkN_sound [] sk_nil 3 7285657169 270479047872000 33 NB (by decide +kernel) rfl (by decide))

private theorem near1044 : Good 3 291893 10770355200 39 NB :=
  (chkN_sound [] sk_nil 3 291893 10770355200 39 NB (by decide +kernel) rfl (by decide))

private theorem near1045 : Good 3 399601517 14755386624000 39 NB :=
  (chkN_sound [] sk_nil 3 399601517 14755386624000 39 NB (by decide +kernel) rfl (by decide))

private theorem near1046 : Good 4 7889 283430400 25 NB :=
  (chkN_sound [(3, 228781, 8502912000, 31), (3, 6634649, 246867878400, 31), (3, 244559, 9069772800, 33), (3, 7285657169, 270479047872000, 33), (3, 291893, 10770355200, 39), (3, 399601517, 14755386624000, 39)] (sk_cons near1040 (sk_cons near1041 (sk_cons near1042 (sk_cons near1043 (sk_cons near1044 (sk_cons near1045 sk_nil)))))) 4 7889 283430400 25 NB (by decide +kernel) rfl (by decide))

private theorem near1047 : Good 3 152596927 5688247364800 31 NB :=
  (chkN_sound [] sk_nil 3 152596927 5688247364800 31 NB (by decide +kernel) rfl (by decide))

private theorem near1048 : Good 3 5624857 208982681600 33 NB :=
  (chkN_sound [] sk_nil 3 5624857 208982681600 33 NB (by decide +kernel) rfl (by decide))

private theorem near1049 : Good 3 5405487577 201041339699200 33 NB :=
  (chkN_sound [] sk_nil 3 5405487577 201041339699200 33 NB (by decide +kernel) rfl (by decide))

private theorem near1050 : Good 3 167570114887 6232288061384000 33 NB :=
  (chkN_sound [] sk_nil 3 167570114887 6232288061384000 33 NB (by decide +kernel) rfl (by decide))

private theorem near1051 : Good 3 6713539 248166934400 39 NB :=
  (chkN_sound [] sk_nil 3 6713539 248166934400 39 NB (by decide +kernel) rfl (by decide))

private theorem near1052 : Good 3 9190834891 339988700128000 39 NB :=
  (chkN_sound [] sk_nil 3 9190834891 339988700128000 39 NB (by decide +kernel) rfl (by decide))

private theorem near1053 : Good 3 340060890967 12579588435444800 39 NB :=
  (chkN_sound [] sk_nil 3 340060890967 12579588435444800 39 NB (by decide +kernel) rfl (by decide))

private theorem near1054 : Good 3 305012407 11252411262400 43 NB :=
  (chkN_sound [] sk_nil 3 305012407 11252411262400 43 NB (by decide +kernel) rfl (by decide))

private theorem near1055 : Good 3 512725856167 18915577621864000 43 NB :=
  (chkN_sound [] sk_nil 3 512725856167 18915577621864000 43 NB (by decide +kernel) rfl (by decide))

private theorem near1056 : Good 4 181447 6530708800 25 NB :=
  (chkN_sound [(3, 152596927, 5688247364800, 31), (3, 5624857, 208982681600, 33), (3, 5405487577, 201041339699200, 33), (3, 167570114887, 6232288061384000, 33), (3, 6713539, 248166934400, 39), (3, 9190834891, 339988700128000, 39), (3, 340060890967, 12579588435444800, 39), (3, 305012407, 11252411262400, 43), (3, 512725856167, 18915577621864000, 43)] (sk_cons near1047 (sk_cons near1048 (sk_cons near1049 (sk_cons near1050 (sk_cons near1051 (sk_cons near1052 (sk_cons near1053 (sk_cons near1054 (sk_cons near1055 sk_nil))))))))) 4 181447 6530708800 25 NB (by decide +kernel) rfl (by decide))

private theorem near1057 : Good 3 129371711 4806979584000 33 NB :=
  (chkN_sound [] sk_nil 3 129371711 4806979584000 33 NB (by decide +kernel) rfl (by decide))

private theorem near1058 : Good 3 7015285361 258825806976000 43 NB :=
  (chkN_sound [] sk_nil 3 7015285361 258825806976000 43 NB (by decide +kernel) rfl (by decide))

private theorem near1059 : Good 4 4173281 150218112000 25 NB :=
  (chkN_sound [(3, 129371711, 4806979584000, 33), (3, 7015285361, 258825806976000, 43)] (sk_cons near1057 (sk_cons near1058 sk_nil)) 4 4173281 150218112000 25 NB (by decide +kernel) rfl (by decide))

private theorem near1060 : Good 4 95985463 3455028385600 25 NB :=
  (chkN_sound [] sk_nil 4 95985463 3455028385600 25 NB (by decide +kernel) rfl (by decide))

private theorem near1061 : Good 4 50776309927 1827710299412800 25 NB :=
  (chkN_sound [] sk_nil 4 50776309927 1827710299412800 25 NB (by decide +kernel) rfl (by decide))

private theorem near1062 : Good 3 1601467 59541641280 31 NB :=
  (chkN_sound [] sk_nil 3 1601467 59541641280 31 NB (by decide +kernel) rfl (by decide))

private theorem near1063 : Good 3 46442543 1728692318496 31 NB :=
  (chkN_sound [] sk_nil 3 46442543 1728692318496 31 NB (by decide +kernel) rfl (by decide))

private theorem near1064 : Good 3 50999600183 1894029532723680 33 NB :=
  (chkN_sound [] sk_nil 3 50999600183 1894029532723680 33 NB (by decide +kernel) rfl (by decide))

private theorem near1065 : Good 3 2043251 75419412288 39 NB :=
  (chkN_sound [] sk_nil 3 2043251 75419412288 39 NB (by decide +kernel) rfl (by decide))

private theorem near1066 : Good 3 2797210619 103324594834560 39 NB :=
  (chkN_sound [] sk_nil 3 2797210619 103324594834560 39 NB (by decide +kernel) rfl (by decide))

private theorem near1067 : Good 3 103496792903 3823011993600096 39 NB :=
  (chkN_sound [] sk_nil 3 103496792903 3823011993600096 39 NB (by decide +kernel) rfl (by decide))

private theorem near1068 : Good 3 92829863 3419674930848 43 NB :=
  (chkN_sound [] sk_nil 3 92829863 3419674930848 43 NB (by decide +kernel) rfl (by decide))

private theorem near1069 : Good 3 156046999703 5748556917053280 43 NB :=
  (chkN_sound [] sk_nil 3 156046999703 5748556917053280 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1070 : Good 4 55223 1984721376 25 NB :=
  (good_split (chkN_sound [(3, 1601467, 59541641280, 31), (3, 46442543, 1728692318496, 31), (3, 50999600183, 1894029532723680, 33), (3, 2043251, 75419412288, 39), (3, 2797210619, 103324594834560, 39), (3, 103496792903, 3823011993600096, 39), (3, 92829863, 3419674930848, 43), (3, 156046999703, 5748556917053280, 43)] (sk_cons near1062 (sk_cons near1063 (sk_cons near1064 (sk_cons near1065 (sk_cons near1066 (sk_cons near1067 (sk_cons near1068 (sk_cons near1069 sk_nil)))))))) 4 55223 1984721376 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 55223 1984721376 43 NB (by decide +kernel) rfl (by decide)))

private theorem near1071 : Good 3 39373999 1463401227904 33 NB :=
  (chkN_sound [] sk_nil 3 39373999 1463401227904 33 NB (by decide +kernel) rfl (by decide))

private theorem near1072 : Good 3 46994773 1737788958136 39 NB :=
  (chkN_sound [] sk_nil 3 46994773 1737788958136 39 NB (by decide +kernel) rfl (by decide))

private theorem near1073 : Good 3 2135086849 78795009864956 43 NB :=
  (chkN_sound [] sk_nil 3 2135086849 78795009864956 43 NB (by decide +kernel) rfl (by decide))

private theorem near1074 : Good 4 1270129 45731288372 25 NB :=
  (chkN_sound [(3, 39373999, 1463401227904, 33), (3, 46994773, 1737788958136, 39), (3, 2135086849, 78795009864956, 43)] (sk_cons near1071 (sk_cons near1072 (sk_cons near1073 sk_nil))) 4 1270129 45731288372 25 NB (by decide +kernel) rfl (by decide))

private theorem near1075 : Good 4 29212967 1051902329280 25 NB :=
  (chkN_sound [] sk_nil 4 29212967 1051902329280 25 NB (by decide +kernel) rfl (by decide))

private theorem near1076 : Good 4 671898241 24193836270164 25 NB :=
  (chkN_sound [] sk_nil 4 671898241 24193836270164 25 NB (by decide +kernel) rfl (by decide))

private theorem near1077 : Good 4 386561 13893758208 25 NB :=
  (chkN_sound [] sk_nil 4 386561 13893758208 25 NB (by decide +kernel) rfl (by decide))

private theorem near1078 : Good 4 8890903 320135345376 25 NB :=
  (chkN_sound [] sk_nil 4 8890903 320135345376 25 NB (by decide +kernel) rfl (by decide))

private theorem near1079 : Good 4 204490769 7363691850240 25 NB :=
  (chkN_sound [] sk_nil 4 204490769 7363691850240 25 NB (by decide +kernel) rfl (by decide))

private theorem near1080 : Good 4 4703287687 169365491462112 25 NB :=
  (chkN_sound [] sk_nil 4 4703287687 169365491462112 25 NB (by decide +kernel) rfl (by decide))

private theorem near1081 : Good 4 2705927 97257016032 25 NB :=
  (chkN_sound [] sk_nil 4 2705927 97257016032 25 NB (by decide +kernel) rfl (by decide))

private theorem near1082 : Good 4 62236321 2240963744404 25 NB :=
  (chkN_sound [] sk_nil 4 62236321 2240963744404 25 NB (by decide +kernel) rfl (by decide))

private theorem near1083 : Good 4 1431435383 51546218496960 25 NB :=
  (chkN_sound [] sk_nil 4 1431435383 51546218496960 25 NB (by decide +kernel) rfl (by decide))

private theorem near1084 : Good 4 32923013809 1185567077805748 25 NB :=
  (chkN_sound [] sk_nil 4 32923013809 1185567077805748 25 NB (by decide +kernel) rfl (by decide))

private theorem near1085 : Good 4 18941489 680799820800 25 NB :=
  (chkN_sound [] sk_nil 4 18941489 680799820800 25 NB (by decide +kernel) rfl (by decide))

private theorem near1086 : Good 4 435654247 15686762537600 25 NB :=
  (chkN_sound [] sk_nil 4 435654247 15686762537600 25 NB (by decide +kernel) rfl (by decide))

private theorem near1087 : Good 4 10020047681 360823905024000 25 NB :=
  (chkN_sound [] sk_nil 4 10020047681 360823905024000 25 NB (by decide +kernel) rfl (by decide))

private theorem near1088 : Good 4 928132961 33359196887808 25 NB :=
  (chkN_sound [] sk_nil 4 928132961 33359196887808 25 NB (by decide +kernel) rfl (by decide))

private theorem near1089 : Good 4 21347058103 768651494956576 25 NB :=
  (chkN_sound [] sk_nil 4 21347058103 768651494956576 25 NB (by decide +kernel) rfl (by decide))

private theorem near1090 : Good 4 6496930727 233514378923232 25 NB :=
  (chkN_sound [] sk_nil 4 6496930727 233514378923232 25 NB (by decide +kernel) rfl (by decide))

private theorem near1091 : Good 4 45478515089 1634600653171200 25 NB :=
  (chkN_sound [] sk_nil 4 45478515089 1634600653171200 25 NB (by decide +kernel) rfl (by decide))

private theorem near1092 : Good 4 203 7085760 31 NB :=
  (chkN_sound [] sk_nil 4 203 7085760 31 NB (by decide +kernel) rfl (by decide))

private theorem near1093 : Good 4 5887 205723232 31 NB :=
  (chkN_sound [] sk_nil 4 5887 205723232 31 NB (by decide +kernel) rfl (by decide))

private theorem near1094 : Good 4 170723 5966209920 31 NB :=
  (chkN_sound [] sk_nil 4 170723 5966209920 31 NB (by decide +kernel) rfl (by decide))

private theorem near1095 : Good 4 4950967 173020323872 31 NB :=
  (chkN_sound [] sk_nil 4 4950967 173020323872 31 NB (by decide +kernel) rfl (by decide))

private theorem near1096 : Good 4 143578043 5017589628480 31 NB :=
  (chkN_sound [] sk_nil 4 143578043 5017589628480 31 NB (by decide +kernel) rfl (by decide))

private theorem near1097 : Good 4 4163763247 145510099462112 31 NB :=
  (chkN_sound [] sk_nil 4 4163763247 145510099462112 31 NB (by decide +kernel) rfl (by decide))

private theorem near1098 : Good 4 1421 50486040 31 NB :=
  (chkN_sound [] sk_nil 4 1421 50486040 31 NB (by decide +kernel) rfl (by decide))

private theorem near1099 : Good 4 41209 1465778028 31 NB :=
  (chkN_sound [] sk_nil 4 41209 1465778028 31 NB (by decide +kernel) rfl (by decide))

private theorem near1100 : Good 4 1195061 42509245680 31 NB :=
  (chkN_sound [] sk_nil 4 1195061 42509245680 31 NB (by decide +kernel) rfl (by decide))

private theorem near1101 : Good 4 34656769 1232769807588 31 NB :=
  (chkN_sound [] sk_nil 4 34656769 1232769807588 31 NB (by decide +kernel) rfl (by decide))

private theorem near1102 : Good 4 29146342729 1036759458667548 31 NB :=
  (chkN_sound [] sk_nil 4 29146342729 1036759458667548 31 NB (by decide +kernel) rfl (by decide))

private theorem near1103 : Good 4 9947 354288000 31 NB :=
  (chkN_sound [] sk_nil 4 9947 354288000 31 NB (by decide +kernel) rfl (by decide))

private theorem near1104 : Good 4 288463 10286161600 31 NB :=
  (chkN_sound [] sk_nil 4 288463 10286161600 31 NB (by decide +kernel) rfl (by decide))

private theorem near1105 : Good 4 8365427 298310496000 31 NB :=
  (chkN_sound [] sk_nil 4 8365427 298310496000 31 NB (by decide +kernel) rfl (by decide))

private theorem near1106 : Good 4 242597383 8651016193600 31 NB :=
  (chkN_sound [] sk_nil 4 242597383 8651016193600 31 NB (by decide +kernel) rfl (by decide))

private theorem near1107 : Good 4 7035324107 250879481424000 31 NB :=
  (chkN_sound [] sk_nil 4 7035324107 250879481424000 31 NB (by decide +kernel) rfl (by decide))

private theorem near1108 : Good 4 69629 2480901720 31 NB :=
  (chkN_sound [] sk_nil 4 69629 2480901720 31 NB (by decide +kernel) rfl (by decide))

private theorem near1109 : Good 4 2019241 72028846604 31 NB :=
  (chkN_sound [] sk_nil 4 2019241 72028846604 31 NB (by decide +kernel) rfl (by decide))

private theorem near1110 : Good 4 58557989 2088919248240 31 NB :=
  (chkN_sound [] sk_nil 4 58557989 2088919248240 31 NB (by decide +kernel) rfl (by decide))

private theorem near1111 : Good 4 1698181681 60578740895684 31 NB :=
  (chkN_sound [] sk_nil 4 1698181681 60578740895684 31 NB (by decide +kernel) rfl (by decide))

private theorem near1112 : Good 4 49247268749 1756783568671560 31 NB :=
  (chkN_sound [] sk_nil 4 49247268749 1756783568671560 31 NB (by decide +kernel) rfl (by decide))

private theorem near1113 : Good 4 487403 17367197760 31 NB :=
  (chkN_sound [] sk_nil 4 487403 17367197760 31 NB (by decide +kernel) rfl (by decide))

private theorem near1114 : Good 4 14134687 504227641632 31 NB :=
  (chkN_sound [] sk_nil 4 14134687 504227641632 31 NB (by decide +kernel) rfl (by decide))

private theorem near1115 : Good 4 409905923 14623180513920 31 NB :=
  (chkN_sound [] sk_nil 4 409905923 14623180513920 31 NB (by decide +kernel) rfl (by decide))

private theorem near1116 : Good 4 11887271767 424072813810272 31 NB :=
  (chkN_sound [] sk_nil 4 11887271767 424072813810272 31 NB (by decide +kernel) rfl (by decide))

private theorem near1117 : Good 4 23882747 850999776000 31 NB :=
  (chkN_sound [] sk_nil 4 23882747 850999776000 31 NB (by decide +kernel) rfl (by decide))

private theorem near1118 : Good 4 692599663 24707360163200 31 NB :=
  (chkN_sound [] sk_nil 4 692599663 24707360163200 31 NB (by decide +kernel) rfl (by decide))

private theorem near1119 : Good 4 20085390227 716541811392000 31 NB :=
  (chkN_sound [] sk_nil 4 20085390227 716541811392000 31 NB (by decide +kernel) rfl (by decide))

private theorem near1120 : Good 4 4848197641 172951546857804 31 NB :=
  (chkN_sound [] sk_nil 4 4848197641 172951546857804 31 NB (by decide +kernel) rfl (by decide))

private theorem near1121 : Good 4 1170254603 41698996109760 31 NB :=
  (chkN_sound [] sk_nil 4 1170254603 41698996109760 31 NB (by decide +kernel) rfl (by decide))

private theorem near1122 : Good 4 33937383487 1210660853720032 31 NB :=
  (chkN_sound [] sk_nil 4 33937383487 1210660853720032 31 NB (by decide +kernel) rfl (by decide))

private theorem near1123 : Good 4 8191782221 291892973654040 31 NB :=
  (chkN_sound [] sk_nil 4 8191782221 291892973654040 31 NB (by decide +kernel) rfl (by decide))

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
  let s := 29524 * sigmaPE 7 a * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p a b u s : ℕ} (hu : 7 ^ a * p ^ b = u)
    (hs : 29524 * sigmaPE 7 a * sigmaPE p b = s) (hinv : 34595 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j p : ℕ} (hp : 0 < p) (ha : i ≤ a) (hb : j ≤ b) :
    19683 * (7 ^ i * p ^ j) * (p+2) ^ 4 ≤ 19683 * (7 ^ a * p ^ b) * (p+2) ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right hp hb)))

private lemma seeds17 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 19683 * (7 ^ a * 17 ^ b) * (17+2) ^ 4 < NB) : Seed 17 a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 13 * 17 ^ 1) * (17+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 17) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 1 * 17 ^ 9) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 119) (s := 4251456) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near30 (by decide +kernel)
    · exact seed_of_checks (u := 2023) (s := 72510944) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near130 (by decide +kernel)
    · exact seed_of_checks (u := 34391) (s := 1232922240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near139 (by decide +kernel)
    · exact seed_of_checks (u := 584647) (s := 20959914272) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near181 (by decide +kernel)
    · exact seed_of_checks (u := 9938999) (s := 356318778816) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 168962983) (s := 6057419476064) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near191 (by decide +kernel)
    · exact seed_of_checks (u := 2872370711) (s := 102976131329280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near192 (by decide +kernel)
    · exact seed_of_checks (u := 48830302087) (s := 1750594232833952) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near193 (by decide +kernel)
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 2 * 17 ^ 9) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 833) (s := 30291624) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 14161) (s := 516640476) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near247 (by decide +kernel)
    · exact seed_of_checks (u := 240737) (s := 8784570960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4092529) (s := 149339389188) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near260 (by decide +kernel)
    · exact seed_of_checks (u := 69572993) (s := 2538771299064) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1182740881) (s := 43159113766956) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near262 (by decide +kernel)
    · exact seed_of_checks (u := 20106594977) (s := 733704935721120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 341812114609) (s := 12472983908941908) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near263 (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 3 * 17 ^ 8) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 5831) (s := 212572800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near289 (by decide +kernel)
    · exact seed_of_checks (u := 99127) (s := 3625547200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near402 (by decide +kernel)
    · exact seed_of_checks (u := 1685159) (s := 61646112000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near412 (by decide +kernel)
    · exact seed_of_checks (u := 28647703) (s := 1047995713600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near442 (by decide +kernel)
    · exact seed_of_checks (u := 487010951) (s := 17815938940800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 8279186167) (s := 302870973803200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near443 (by decide +kernel)
    · exact seed_of_checks (u := 140746164839) (s := 5148806566464000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near444 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 4 * 17 ^ 7) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 40817) (s := 1488541032) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near461 (by decide +kernel)
    · exact seed_of_checks (u := 693889) (s := 25387894268) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near548 (by decide +kernel)
    · exact seed_of_checks (u := 11796113) (s := 431676899280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near550 (by decide +kernel)
    · exact seed_of_checks (u := 200533921) (s := 7338589984484) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near567 (by decide +kernel)
    · exact seed_of_checks (u := 3409076657) (s := 124756112432952) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 57954303169) (s := 2120853994056908) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near568 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 5 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 285719) (s := 10420318656) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4857223) (s := 177724323744) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near579 (by decide +kernel)
    · exact seed_of_checks (u := 82572791) (s := 3021892410240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1403737447) (s := 51372749880672) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near580 (by decide +kernel)
    · exact seed_of_checks (u := 23863536599) (s := 873337326878016) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 6 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2000033) (s := 72942762024) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near589 (by decide +kernel)
    · exact seed_of_checks (u := 34000561) (s := 1244079330076) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near616 (by decide +kernel)
    · exact seed_of_checks (u := 578009537) (s := 21153400986960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near617 (by decide +kernel)
    · exact seed_of_checks (u := 9826162129) (s := 359611869153988) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near618 (by decide +kernel)
    · exact seed_of_checks (u := 167044756193) (s := 6113405827993464) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 7 * 17 ^ 5) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 14000231) (s := 510599865600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near622 (by decide +kernel)
    · exact seed_of_checks (u := 238003927) (s := 8708564374400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near639 (by decide +kernel)
    · exact seed_of_checks (u := 4046066759) (s := 148073961024000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near640 (by decide +kernel)
    · exact seed_of_checks (u := 68783134903) (s := 2517285704067200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near641 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 8 * 17 ^ 4) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 98001617) (s := 3574199590632) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1666027489) (s := 60959959684668) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near642 (by decide +kernel)
    · exact seed_of_checks (u := 28322467313) (s := 1036517881283280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 9 * 17 ^ 4) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 686011319) (s := 25019397665856) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near643 (by decide +kernel)
    · exact seed_of_checks (u := 11662192423) (s := 426719726856544) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near644 (by decide +kernel)
    · exact seed_of_checks (u := 198257271191) (s := 7255625323098240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near645 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 10 * 17 ^ 3) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 4802079233) (s := 175135784192424) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near646 (by decide +kernel)
    · exact seed_of_checks (u := 81635346961) (s := 2987038097059676) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near647 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 11 * 17 ^ 2) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 33614554631) (s := 1225950489878400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 12 * 17 ^ 2) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 235301882417) (s := 8581653429680232) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near648 (by decide +kernel)

private lemma seeds19 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 19683 * (7 ^ a * 19 ^ b) * (19+2) ^ 4 < NB) : Seed 19 a b := by
  have hmax : a ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 12 * 19 ^ 1) * (19+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 19) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 1 * 19 ^ 9) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 133) (s := 4723840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near688 (by decide +kernel)
    · exact seed_of_checks (u := 2527) (s := 89989152) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near698 (by decide +kernel)
    · exact seed_of_checks (u := 48013) (s := 1710030080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near716 (by decide +kernel)
    · exact seed_of_checks (u := 912247) (s := 32490807712) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near724 (by decide +kernel)
    · exact seed_of_checks (u := 17332693) (s := 617325582720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near725 (by decide +kernel)
    · exact seed_of_checks (u := 329321167) (s := 11729186307872) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near726 (by decide +kernel)
    · exact seed_of_checks (u := 6257102173) (s := 222854540085760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near727 (by decide +kernel)
    · exact seed_of_checks (u := 118884941287) (s := 4234236261865632) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near728 (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 2 * 19 ^ 8) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 931) (s := 33657360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 17689) (s := 641172708) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 336091) (s := 12183964320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6385729) (s := 231497004948) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 121328851) (s := 4398444776880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2305248169) (s := 83570452443588) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 43799715211) (s := 1587838598111040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 3 * 19 ^ 7) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 6517) (s := 236192000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near803 (by decide +kernel)
    · exact seed_of_checks (u := 123823) (s := 4499457600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near827 (by decide +kernel)
    · exact seed_of_checks (u := 2352637) (s := 85501504000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near849 (by decide +kernel)
    · exact seed_of_checks (u := 44700103) (s := 1624540385600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near864 (by decide +kernel)
    · exact seed_of_checks (u := 849301957) (s := 30866279136000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 16136737183) (s := 586459315393600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near865 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 4 * 19 ^ 7) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 45619) (s := 1653934480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near925 (by decide +kernel)
    · exact seed_of_checks (u := 866761) (s := 31507451844) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near948 (by decide +kernel)
    · exact seed_of_checks (u := 16468459) (s := 598724281760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near963 (by decide +kernel)
    · exact seed_of_checks (u := 312900721) (s := 11375844050164) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near968 (by decide +kernel)
    · exact seed_of_checks (u := 5945113699) (s := 216141119649840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 112957160281) (s := 4106681356043684) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near969 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 5 * 19 ^ 6) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 319333) (s := 11578131840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6067327) (s := 220563411552) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 115279213) (s := 4191283726080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2190305047) (s := 79634969702112) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 41615795893) (s := 1513065003246720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 6 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2235331) (s := 81047513360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near991 (by decide +kernel)
    · exact seed_of_checks (u := 42471289) (s := 1543955129508) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near993 (by decide +kernel)
    · exact seed_of_checks (u := 806954491) (s := 29339199836320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near995 (by decide +kernel)
    · exact seed_of_checks (u := 15332135329) (s := 557448849265748) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near996 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 7 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 15647317) (s := 567333184000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1015 (by decide +kernel)
    · exact seed_of_checks (u := 297299023) (s := 10807697155200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1017 (by decide +kernel)
    · exact seed_of_checks (u := 5648681437) (s := 205374612608000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1018 (by decide +kernel)
    · exact seed_of_checks (u := 107324947303) (s := 3902146006211200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1019 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 8 * 19 ^ 4) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 109531219) (s := 3971332878480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2081093161) (s := 75653891335044) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 39540770059) (s := 1437622502009760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 9 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 766718533) (s := 27799330739840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1021 (by decide +kernel)
    · exact seed_of_checks (u := 14567652127) (s := 529577250593952) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1022 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 10 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 5367029731) (s := 194595315769360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1023 (by decide +kernel)
    · exact seed_of_checks (u := 101973564889) (s := 3707040765406308) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1024 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 11 * 19 ^ 2) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 37569208117) (s := 1362167210976000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma seeds23 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 19683 * (7 ^ a * 23 ^ b) * (23+2) ^ 4 < NB) : Seed 23 a b := by
  have hmax : a ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 12 * 23 ^ 1) * (23+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 23) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 1 * 23 ^ 8) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 161) (s := 5668608) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1025 (by decide +kernel)
    · exact seed_of_checks (u := 3703) (s := 130614176) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1026 (by decide +kernel)
    · exact seed_of_checks (u := 85169) (s := 3004362240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1027 (by decide +kernel)
    · exact seed_of_checks (u := 1958887) (s := 69100567712) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1028 (by decide +kernel)
    · exact seed_of_checks (u := 45054401) (s := 1589313293568) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1036251223) (s := 36554205988256) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1029 (by decide +kernel)
    · exact seed_of_checks (u := 23833778129) (s := 840746737966080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1030 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 2 * 23 ^ 7) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1127) (s := 40388832) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1035 (by decide +kernel)
    · exact seed_of_checks (u := 25921) (s := 930626004) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1036 (by decide +kernel)
    · exact seed_of_checks (u := 596183) (s := 21406080960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1037 (by decide +kernel)
    · exact seed_of_checks (u := 13712209) (s := 492341544948) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1038 (by decide +kernel)
    · exact seed_of_checks (u := 315380807) (s := 11323857216672) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 7253758561) (s := 260448717666324) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1039 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 3 * 23 ^ 7) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 7889) (s := 283430400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1046 (by decide +kernel)
    · exact seed_of_checks (u := 181447) (s := 6530708800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1056 (by decide +kernel)
    · exact seed_of_checks (u := 4173281) (s := 150218112000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1059 (by decide +kernel)
    · exact seed_of_checks (u := 95985463) (s := 3455028385600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1060 (by decide +kernel)
    · exact seed_of_checks (u := 2207665649) (s := 79465664678400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 50776309927) (s := 1827710299412800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1061 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 4 * 23 ^ 6) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 55223) (s := 1984721376) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1070 (by decide +kernel)
    · exact seed_of_checks (u := 1270129) (s := 45731288372) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1074 (by decide +kernel)
    · exact seed_of_checks (u := 29212967) (s := 1051902329280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1075 (by decide +kernel)
    · exact seed_of_checks (u := 671898241) (s := 24193836270164) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1076 (by decide +kernel)
    · exact seed_of_checks (u := 15453659543) (s := 556458316910496) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 5 * 23 ^ 6) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 386561) (s := 13893758208) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1077 (by decide +kernel)
    · exact seed_of_checks (u := 8890903) (s := 320135345376) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1078 (by decide +kernel)
    · exact seed_of_checks (u := 204490769) (s := 7363691850240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1079 (by decide +kernel)
    · exact seed_of_checks (u := 4703287687) (s := 169365491462112) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1080 (by decide +kernel)
    · exact seed_of_checks (u := 108175616801) (s := 3895406882535168) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 6 * 23 ^ 5) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2705927) (s := 97257016032) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1081 (by decide +kernel)
    · exact seed_of_checks (u := 62236321) (s := 2240963744404) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1082 (by decide +kernel)
    · exact seed_of_checks (u := 1431435383) (s := 51546218496960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1083 (by decide +kernel)
    · exact seed_of_checks (u := 32923013809) (s := 1185567077805748) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1084 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 7 * 23 ^ 4) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 18941489) (s := 680799820800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1085 (by decide +kernel)
    · exact seed_of_checks (u := 435654247) (s := 15686762537600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1086 (by decide +kernel)
    · exact seed_of_checks (u := 10020047681) (s := 360823905024000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1087 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 8 * 23 ^ 4) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 132590423) (s := 4765599454176) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 3049579729) (s := 109807354089972) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 70140333767) (s := 2525767710713280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 9 * 23 ^ 3) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 928132961) (s := 33359196887808) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1088 (by decide +kernel)
    · exact seed_of_checks (u := 21347058103) (s := 768651494956576) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1089 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 10 * 23 ^ 2) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 6496930727) (s := 233514378923232) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1090 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 11 * 23 ^ 2) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 45478515089) (s := 1634600653171200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1091 (by decide +kernel)

private lemma seeds29 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 19683 * (7 ^ a * 29 ^ b) * (29+2) ^ 4 < NB) : Seed 29 a b := by
  have hmax : a ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 11 * 29 ^ 1) * (29+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 29) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 1 * 29 ^ 7) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 203) (s := 7085760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1092 (by decide +kernel)
    · exact seed_of_checks (u := 5887) (s := 205723232) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1093 (by decide +kernel)
    · exact seed_of_checks (u := 170723) (s := 5966209920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1094 (by decide +kernel)
    · exact seed_of_checks (u := 4950967) (s := 173020323872) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1095 (by decide +kernel)
    · exact seed_of_checks (u := 143578043) (s := 5017589628480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1096 (by decide +kernel)
    · exact seed_of_checks (u := 4163763247) (s := 145510099462112) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1097 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 2 * 29 ^ 7) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1421) (s := 50486040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1098 (by decide +kernel)
    · exact seed_of_checks (u := 41209) (s := 1465778028) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1099 (by decide +kernel)
    · exact seed_of_checks (u := 1195061) (s := 42509245680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1100 (by decide +kernel)
    · exact seed_of_checks (u := 34656769) (s := 1232769807588) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1101 (by decide +kernel)
    · exact seed_of_checks (u := 1005046301) (s := 35750326102920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 29146342729) (s := 1036759458667548) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1102 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 3 * 29 ^ 6) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 9947) (s := 354288000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1103 (by decide +kernel)
    · exact seed_of_checks (u := 288463) (s := 10286161600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1104 (by decide +kernel)
    · exact seed_of_checks (u := 8365427) (s := 298310496000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1105 (by decide +kernel)
    · exact seed_of_checks (u := 242597383) (s := 8651016193600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1106 (by decide +kernel)
    · exact seed_of_checks (u := 7035324107) (s := 250879481424000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1107 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 4 * 29 ^ 6) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 69629) (s := 2480901720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1108 (by decide +kernel)
    · exact seed_of_checks (u := 2019241) (s := 72028846604) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1109 (by decide +kernel)
    · exact seed_of_checks (u := 58557989) (s := 2088919248240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1110 (by decide +kernel)
    · exact seed_of_checks (u := 1698181681) (s := 60578740895684) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1111 (by decide +kernel)
    · exact seed_of_checks (u := 49247268749) (s := 1756783568671560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1112 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 5 * 29 ^ 5) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 487403) (s := 17367197760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1113 (by decide +kernel)
    · exact seed_of_checks (u := 14134687) (s := 504227641632) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1114 (by decide +kernel)
    · exact seed_of_checks (u := 409905923) (s := 14623180513920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1115 (by decide +kernel)
    · exact seed_of_checks (u := 11887271767) (s := 424072813810272) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1116 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 6 * 29 ^ 4) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 3411821) (s := 121571270040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 98942809) (s := 3529619206828) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2869341461) (s := 102363009373680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 7 * 29 ^ 4) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 23882747) (s := 850999776000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1117 (by decide +kernel)
    · exact seed_of_checks (u := 692599663) (s := 24707360163200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1118 (by decide +kernel)
    · exact seed_of_checks (u := 20085390227) (s := 716541811392000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1119 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 8 * 29 ^ 3) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 167179229) (s := 5956999317720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4848197641) (s := 172951546857804) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1120 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 9 * 29 ^ 3) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1170254603) (s := 41698996109760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1121 (by decide +kernel)
    · exact seed_of_checks (u := 33937383487) (s := 1210660853720032) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1122 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 10 * 29 ^ 2) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 8191782221) (s := 291892973654040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near1123 (by decide +kernel)

private lemma sig37 (a : ℕ) : ∑ d ∈ (19683 * 7 ^ a).divisors, d = 29524 * sigmaPE 7 a := by
  rw [sig_mul_pow (by decide) (by decide), show (19683 : ℕ) = 3 ^ 9 by decide,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma nd250 {a : ℕ} (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 19683 * 7 ^ a := by
  rw [show 19683 * 7 ^ a = 3 ^ 9 * 7 ^ a by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (137781 * p ^ (k+1)))
    (seeds : ∀ {a b}, 1 ≤ a → 1 ≤ b → 19683 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB → Seed p a b)
    (ha : 1 ≤ a)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 19683 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (19683 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (19683 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * p ^ b := by
    have h7 : 7 ^ 1 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide) ha
    exact le_trans (by decide : 91 ≤ 7 ^ 1 * 17) (Nat.mul_le_mul h7 (hp17.trans (pow_ge_self hp.pos hb)))
  have hbase : 137781 ∣ 19683 * (7 ^ a * p ^ b) :=
    Nat.mul_dvd_mul_left 19683 (dvd_mul_of_dvd_left (pow_dvd_pow 7 ha) _)
  have hcov : Cov (19683 * (7 ^ a * p ^ b)) := by
    have hstart : Cov (19683 * p ^ b * 7 ^ 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
      rw [show 19683 * p ^ (j + 1) * 7 ^ 1 = 137781 * p ^ (j + 1) by ring]
      exact hcov_p j
    have hnd : ¬ 7 ∣ 19683 * p ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 19683) h
      · exact not_dvd_pow (by decide) hp (by omega) h
    have hp0 := hp.pos
    have h200 : 200 ≤ 19683 * p ^ b := by
      have : 0 < p ^ b := by positivity
      omega
    obtain ⟨j, rfl⟩ : ∃ j, a = 1 + j := ⟨a-1, by omega⟩
    rw [show 19683 * (7 ^ (1+j) * p ^ b) = 19683 * p ^ b * 7 ^ (1+j) by ring]
    exact covSeven (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 19683) _) h200 hnd hstart j
  have hsig : ∑ d ∈ (19683 * (7 ^ a * p ^ b)).divisors, d = 29524 * sigmaPE 7 a * sigmaPE p b :=
    sig_step hp (nd250 p hp hp17) (sig37 a)
  have small : 19683 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 19683 * (7 ^ a * p ^ b) * (p+2) ^ 4 =
      19683 * (7 ^ a * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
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
    (hW : (19683 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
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
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 29524 b7) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (29524 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 ≤ (2 * (19683 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by
    calc (29524 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 =
          (29524 * (sigmaPE 7 a * (7 - 1))) * ((sigmaPE q0 e0 * (31 - 1)) * (sigmaPE q1 e1 * (37 - 1)) * (sigmaPE q2 e2 * (41 - 1)) * (sigmaPE q3 e3 * (43 - 1)) * (sigmaPE q4 e4 * (47 - 1))) := by norm_num; ring
      _ ≤ (29524 * (7 * 7 ^ a)) * ((q0 ^ e0 * 31) * (q1 ^ e1 * 37) * (q2 ^ e2 * 41) * (q3 ^ e3 * 43) * (q4 ^ e4 * 47)) := hprod
      _ = (29524 * 7 * 95041567) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (39366 * 500774400) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (19683 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 19683 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨hp7, rfl, ha, _⟩
  have he3 : e3 = 9 := (he3_eq rfl).symm
  subst e3
  change 1 ≤ a at ha
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 19683 * (7 ^ a * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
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
