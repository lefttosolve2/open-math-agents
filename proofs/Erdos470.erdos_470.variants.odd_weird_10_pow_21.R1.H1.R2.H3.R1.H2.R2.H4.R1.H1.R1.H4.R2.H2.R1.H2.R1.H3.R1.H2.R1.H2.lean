import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1

/-
At exponent 13, abundancy bounds the first free prime by 79.
Certify an interval at 405 times this prime and lift it through all powers
using the size bound. Search the remaining small excesses after the prefix
3^e·5^a, using divisibility filters and deficiency of the proper divisors.

Uses the checked interval and near-perfect search of S105 by @adammcarter, PR #242664.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace FiveValuations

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

private def Ds : List ℕ := [2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 103, 107]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (1594323 * u) + D ∧ 1594323 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (1594323 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (1594323 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (1594323 * (u * T)) + D ∧ 1594323 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (1594323 * (u * q ^ e * T)) + D := hW
        _ = 2 * (1594323 * (u * (q ^ e * T))) + D := by ring
    · calc 1594323 * (u * (q ^ e * T)) = 1594323 * (u * q ^ e * T) := by ring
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
    2 * (1594323 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 1594323 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (1594323 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (1594323 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (1594323 * u) * (q - 1) ^ ys.length)
          = 2 * (1594323 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 1594323 * u * q ^ ys.length ≤ 1594323 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 1594323 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (1594323 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (1594323 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (1594323 * (u * T)) := by
    rw [show 2 * (1594323 * (u * T)) = 2 * (1594323 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (1594323 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (1594323 * u))) 0) && Nat.blt s (2 * (1594323 * u))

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
  let m := 1594323 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (1594323 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (1594323 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (1594323 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (1594323 * u)) ∣ D)
    (hlt : s < 2 * (1594323 * u)) : okB u s = true := by
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨List.any_eq_true.mpr ⟨D,hD,by simp only [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd⟩, hlt⟩

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 7 → q % p ≠ 0 := by
    intro p hp hp7 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7]; rfl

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
    have heq' : s * sigmaPE q e = 2 * (1594323 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 1594323 * u * q ^ e < NB := by
      calc 1594323 * u * q ^ e = 1594323 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (1594323 * u) - s) - 1) / (2 * (1594323 * u) - s)) = true then
        (s - D + (2 * (1594323 * u) - s) - 1) / (2 * (1594323 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (1594323 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (1594323 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 1594323 * (u * q ^ j * T) := by
          have hp : 0 < 1594323 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 1594323 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 1594323 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 1594323 * u * q ^ j * q ^ k' ≤ 1594323 * (u * q ^ e * T) := by
        calc 1594323 * u * q ^ j * q ^ k' ≤ 1594323 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 1594323 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : 0 < u)
    (hnext : ∀ q u' s', q % 2 = 1 → 11 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 11 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h11, h => by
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
        rw [if_pos (wheelB_of hq h11)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq hu (hnext q · · hodd h11) 80 1 q (1 + q) (pow_one q).symm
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
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 11 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h11 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd h11 h D hD ys hlen hhd hsol
    intro q u' s' hq hq11 hn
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

private theorem near0 : Good 2 400171075 1275820726948768 573 NB :=
  (chkN_sound [] sk_nil 2 400171075 1275820726948768 573 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 408580975 1302586196744896 585 NB :=
  (chkN_sound [] sk_nil 2 408580975 1302586196744896 585 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 421195825 1342734401439088 603 NB :=
  (chkN_sound [] sk_nil 2 421195825 1342734401439088 603 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 425400775 1356117136337152 609 NB :=
  (chkN_sound [] sk_nil 2 425400775 1356117136337152 609 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 429605725 1369499871235216 615 NB :=
  (chkN_sound [] sk_nil 2 429605725 1369499871235216 615 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 442220575 1409648075929408 633 NB :=
  (chkN_sound [] sk_nil 2 442220575 1409648075929408 633 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 450630475 1436413545725536 645 NB :=
  (chkN_sound [] sk_nil 2 450630475 1436413545725536 645 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 463245325 1476561750419728 663 NB :=
  (chkN_sound [] sk_nil 2 463245325 1476561750419728 663 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 467450275 1489944485317792 669 NB :=
  (chkN_sound [] sk_nil 2 467450275 1489944485317792 669 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 471655225 1503327220215856 675 NB :=
  (chkN_sound [] sk_nil 2 471655225 1503327220215856 675 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 509499775 1623771834298432 729 NB :=
  (chkN_sound [] sk_nil 2 509499775 1623771834298432 729 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 513704725 1637154569196496 735 NB :=
  (chkN_sound [] sk_nil 2 513704725 1637154569196496 735 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 526319575 1677302773890688 753 NB :=
  (chkN_sound [] sk_nil 2 526319575 1677302773890688 753 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 589393825 1878043797361648 843 NB :=
  (chkN_sound [] sk_nil 2 589393825 1878043797361648 843 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 597803725 1904809267157776 855 NB :=
  (chkN_sound [] sk_nil 2 597803725 1904809267157776 855 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 610418575 1944957471851968 873 NB :=
  (chkN_sound [] sk_nil 2 610418575 1944957471851968 873 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 614623525 1958340206750032 879 NB :=
  (chkN_sound [] sk_nil 2 614623525 1958340206750032 879 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 618828475 1971722941648096 885 NB :=
  (chkN_sound [] sk_nil 2 618828475 1971722941648096 885 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 631443325 2011871146342288 903 NB :=
  (chkN_sound [] sk_nil 2 631443325 2011871146342288 903 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 635648275 2025253881240352 909 NB :=
  (chkN_sound [] sk_nil 2 635648275 2025253881240352 909 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 639853225 2038636616138416 915 NB :=
  (chkN_sound [] sk_nil 2 639853225 2038636616138416 915 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 656673025 2092167555730672 939 NB :=
  (chkN_sound [] sk_nil 2 656673025 2092167555730672 939 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 660877975 2105550290628736 945 NB :=
  (chkN_sound [] sk_nil 2 660877975 2105550290628736 945 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 3 700825 2230455816344 99 NB :=
  (good_split (chkN_sound [(2, 400171075, 1275820726948768, 573), (2, 408580975, 1302586196744896, 585), (2, 421195825, 1342734401439088, 603), (2, 425400775, 1356117136337152, 609), (2, 429605725, 1369499871235216, 615), (2, 442220575, 1409648075929408, 633), (2, 450630475, 1436413545725536, 645), (2, 463245325, 1476561750419728, 663), (2, 467450275, 1489944485317792, 669), (2, 471655225, 1503327220215856, 675)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 700825 2230455816344 99 675 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 509499775, 1623771834298432, 729), (2, 513704725, 1637154569196496, 735), (2, 526319575, 1677302773890688, 753)] (sk_cons near10 (sk_cons near11 (sk_cons near12 sk_nil))) 3 700825 2230455816344 675 759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 589393825, 1878043797361648, 843), (2, 597803725, 1904809267157776, 855), (2, 610418575, 1944957471851968, 873), (2, 614623525, 1958340206750032, 879), (2, 618828475, 1971722941648096, 885), (2, 631443325, 2011871146342288, 903), (2, 635648275, 2025253881240352, 909), (2, 639853225, 2038636616138416, 915), (2, 656673025, 2092167555730672, 939), (2, 660877975, 2105550290628736, 945)] (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 sk_nil)))))))))) 3 700825 2230455816344 759 945 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 700825 2230455816344 945 NB (by decide +kernel) rfl (by decide)))))

private theorem near24 : Good 2 313297675 998880049670464 423 NB :=
  (chkN_sound [] sk_nil 2 313297675 998880049670464 423 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 322227775 1027284221699008 435 NB :=
  (chkN_sound [] sk_nil 2 322227775 1027284221699008 435 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 335622925 1069890479741824 453 NB :=
  (chkN_sound [] sk_nil 2 335622925 1069890479741824 453 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 340087975 1084092565756096 459 NB :=
  (chkN_sound [] sk_nil 2 340087975 1084092565756096 459 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 344553025 1098294651770368 465 NB :=
  (chkN_sound [] sk_nil 2 344553025 1098294651770368 465 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 362413225 1155102995827456 489 NB :=
  (chkN_sound [] sk_nil 2 362413225 1155102995827456 489 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 366878275 1169305081841728 495 NB :=
  (chkN_sound [] sk_nil 2 366878275 1169305081841728 495 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 384738475 1226113425898816 519 NB :=
  (chkN_sound [] sk_nil 2 384738475 1226113425898816 519 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 389203525 1240315511913088 525 NB :=
  (chkN_sound [] sk_nil 2 389203525 1240315511913088 525 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 402598675 1282921769955904 543 NB :=
  (chkN_sound [] sk_nil 2 402598675 1282921769955904 543 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 447249175 1424942630098624 603 NB :=
  (chkN_sound [] sk_nil 2 447249175 1424942630098624 603 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 451714225 1439144716112896 609 NB :=
  (chkN_sound [] sk_nil 2 451714225 1439144716112896 609 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 456179275 1453346802127168 615 NB :=
  (chkN_sound [] sk_nil 2 456179275 1453346802127168 615 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 469574425 1495953060169984 633 NB :=
  (chkN_sound [] sk_nil 2 469574425 1495953060169984 633 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 478504525 1524357232198528 645 NB :=
  (chkN_sound [] sk_nil 2 478504525 1524357232198528 645 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 491899675 1566963490241344 663 NB :=
  (chkN_sound [] sk_nil 2 491899675 1566963490241344 663 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 496364725 1581165576255616 669 NB :=
  (chkN_sound [] sk_nil 2 496364725 1581165576255616 669 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 500829775 1595367662269888 675 NB :=
  (chkN_sound [] sk_nil 2 500829775 1595367662269888 675 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 514224925 1637973920312704 693 NB :=
  (chkN_sound [] sk_nil 2 514224925 1637973920312704 693 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 518689975 1652176006326976 699 NB :=
  (chkN_sound [] sk_nil 2 518689975 1652176006326976 699 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 558875425 1779994780455424 753 NB :=
  (chkN_sound [] sk_nil 2 558875425 1779994780455424 753 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 563340475 1794196866469696 759 NB :=
  (chkN_sound [] sk_nil 2 563340475 1794196866469696 759 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 581200675 1851005210526784 783 NB :=
  (chkN_sound [] sk_nil 2 581200675 1851005210526784 783 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 585665725 1865207296541056 789 NB :=
  (chkN_sound [] sk_nil 2 585665725 1865207296541056 789 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 590130775 1879409382555328 795 NB :=
  (chkN_sound [] sk_nil 2 590130775 1879409382555328 795 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 603525925 1922015640598144 813 NB :=
  (chkN_sound [] sk_nil 2 603525925 1922015640598144 813 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 607990975 1936217726612416 819 NB :=
  (chkN_sound [] sk_nil 2 607990975 1936217726612416 819 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 625851175 1993026070669504 843 NB :=
  (chkN_sound [] sk_nil 2 625851175 1993026070669504 843 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 634781275 2021430242698048 855 NB :=
  (chkN_sound [] sk_nil 2 634781275 2021430242698048 855 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 3 744175 2367014335712 105 NB :=
  (good_split (chkN_sound [(2, 313297675, 998880049670464, 423), (2, 322227775, 1027284221699008, 435), (2, 335622925, 1069890479741824, 453), (2, 340087975, 1084092565756096, 459), (2, 344553025, 1098294651770368, 465), (2, 362413225, 1155102995827456, 489), (2, 366878275, 1169305081841728, 495), (2, 384738475, 1226113425898816, 519), (2, 389203525, 1240315511913088, 525), (2, 402598675, 1282921769955904, 543)] (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 sk_nil)))))))))) 3 744175 2367014335712 105 543 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 447249175, 1424942630098624, 603), (2, 451714225, 1439144716112896, 609), (2, 456179275, 1453346802127168, 615), (2, 469574425, 1495953060169984, 633), (2, 478504525, 1524357232198528, 645), (2, 491899675, 1566963490241344, 663), (2, 496364725, 1581165576255616, 669), (2, 500829775, 1595367662269888, 675), (2, 514224925, 1637973920312704, 693), (2, 518689975, 1652176006326976, 699)] (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 sk_nil)))))))))) 3 744175 2367014335712 543 699 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 558875425, 1779994780455424, 753), (2, 563340475, 1794196866469696, 759), (2, 581200675, 1851005210526784, 783), (2, 585665725, 1865207296541056, 789), (2, 590130775, 1879409382555328, 795), (2, 603525925, 1922015640598144, 813), (2, 607990975, 1936217726612416, 819), (2, 625851175, 1993026070669504, 843), (2, 634781275, 2021430242698048, 855)] (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 sk_nil))))))))) 3 744175 2367014335712 699 863 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 744175 2367014335712 863 NB (by decide +kernel) rfl (by decide)))))

private theorem near54 : Good 2 236914975 755259651117952 273 NB :=
  (chkN_sound [] sk_nil 2 236914975 755259651117952 273 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 242160325 771919790480848 279 NB :=
  (chkN_sound [] sk_nil 2 242160325 771919790480848 279 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 247405675 788579929843744 285 NB :=
  (chkN_sound [] sk_nil 2 247405675 788579929843744 285 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 273632425 871880626658224 315 NB :=
  (chkN_sound [] sk_nil 2 273632425 871880626658224 315 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 289368475 921861044746912 333 NB :=
  (chkN_sound [] sk_nil 2 289368475 921861044746912 333 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 294613825 938521184109808 339 NB :=
  (chkN_sound [] sk_nil 2 294613825 938521184109808 339 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 315595225 1005161741561392 363 NB :=
  (chkN_sound [] sk_nil 2 315595225 1005161741561392 363 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 320840575 1021821880924288 369 NB :=
  (chkN_sound [] sk_nil 2 320840575 1021821880924288 369 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 341821975 1088462438375872 393 NB :=
  (chkN_sound [] sk_nil 2 341821975 1088462438375872 393 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 347067325 1105122577738768 399 NB :=
  (chkN_sound [] sk_nil 2 347067325 1105122577738768 399 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 368048725 1171763135190352 423 NB :=
  (chkN_sound [] sk_nil 2 368048725 1171763135190352 423 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 378539425 1205083413916144 435 NB :=
  (chkN_sound [] sk_nil 2 378539425 1205083413916144 435 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 394275475 1255063832004832 453 NB :=
  (chkN_sound [] sk_nil 2 394275475 1255063832004832 453 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 399520825 1271723971367728 459 NB :=
  (chkN_sound [] sk_nil 2 399520825 1271723971367728 459 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 404766175 1288384110730624 465 NB :=
  (chkN_sound [] sk_nil 2 404766175 1288384110730624 465 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 420502225 1338364528819312 483 NB :=
  (chkN_sound [] sk_nil 2 420502225 1338364528819312 483 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 425747575 1355024668182208 489 NB :=
  (chkN_sound [] sk_nil 2 425747575 1355024668182208 489 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 430992925 1371684807545104 495 NB :=
  (chkN_sound [] sk_nil 2 430992925 1371684807545104 495 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 451974325 1438325364996688 519 NB :=
  (chkN_sound [] sk_nil 2 451974325 1438325364996688 519 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 457219675 1454985504359584 525 NB :=
  (chkN_sound [] sk_nil 2 457219675 1454985504359584 525 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 509673175 1621586897988544 585 NB :=
  (chkN_sound [] sk_nil 2 509673175 1621586897988544 585 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 525409225 1671567316077232 603 NB :=
  (chkN_sound [] sk_nil 2 525409225 1671567316077232 603 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 530654575 1688227455440128 609 NB :=
  (chkN_sound [] sk_nil 2 530654575 1688227455440128 609 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 535899925 1704887594803024 615 NB :=
  (chkN_sound [] sk_nil 2 535899925 1704887594803024 615 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 551635975 1754868012891712 633 NB :=
  (chkN_sound [] sk_nil 2 551635975 1754868012891712 633 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 562126675 1788188291617504 645 NB :=
  (chkN_sound [] sk_nil 2 562126675 1788188291617504 645 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 577862725 1838168709706192 663 NB :=
  (chkN_sound [] sk_nil 2 577862725 1838168709706192 663 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 583108075 1854828849069088 669 NB :=
  (chkN_sound [] sk_nil 2 583108075 1854828849069088 669 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 588353425 1871488988431984 675 NB :=
  (chkN_sound [] sk_nil 2 588353425 1871488988431984 675 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 604089475 1921469406520672 693 NB :=
  (chkN_sound [] sk_nil 2 604089475 1921469406520672 693 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 3 874225 2776689893816 123 NB :=
  (good_split (chkN_sound [(2, 236914975, 755259651117952, 273), (2, 242160325, 771919790480848, 279), (2, 247405675, 788579929843744, 285), (2, 273632425, 871880626658224, 315), (2, 289368475, 921861044746912, 333), (2, 294613825, 938521184109808, 339), (2, 315595225, 1005161741561392, 363), (2, 320840575, 1021821880924288, 369), (2, 341821975, 1088462438375872, 393), (2, 347067325, 1105122577738768, 399)] (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 sk_nil)))))))))) 3 874225 2776689893816 123 399 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 368048725, 1171763135190352, 423), (2, 378539425, 1205083413916144, 435), (2, 394275475, 1255063832004832, 453), (2, 399520825, 1271723971367728, 459), (2, 404766175, 1288384110730624, 465), (2, 420502225, 1338364528819312, 483), (2, 425747575, 1355024668182208, 489), (2, 430992925, 1371684807545104, 495), (2, 451974325, 1438325364996688, 519), (2, 457219675, 1454985504359584, 525)] (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 sk_nil)))))))))) 3 874225 2776689893816 399 525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 509673175, 1621586897988544, 585), (2, 525409225, 1671567316077232, 603), (2, 530654575, 1688227455440128, 609), (2, 535899925, 1704887594803024, 615), (2, 551635975, 1754868012891712, 633), (2, 562126675, 1788188291617504, 645), (2, 577862725, 1838168709706192, 663), (2, 583108075, 1854828849069088, 669), (2, 588353425, 1871488988431984, 675), (2, 604089475, 1921469406520672, 693)] (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 sk_nil)))))))))) 3 874225 2776689893816 525 693 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 874225 2776689893816 693 NB (by decide +kernel) rfl (by decide)))))

private theorem near85 : Good 2 221135575 705006115990528 243 NB :=
  (chkN_sound [] sk_nil 2 221135575 705006115990528 243 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 226641025 722485606469632 249 NB :=
  (chkN_sound [] sk_nil 2 226641025 722485606469632 249 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 248662825 792403568386048 273 NB :=
  (chkN_sound [] sk_nil 2 248662825 792403568386048 273 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 254168275 809883058865152 279 NB :=
  (chkN_sound [] sk_nil 2 254168275 809883058865152 279 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 259673725 827362549344256 285 NB :=
  (chkN_sound [] sk_nil 2 259673725 827362549344256 285 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 287200975 914760001739776 315 NB :=
  (chkN_sound [] sk_nil 2 287200975 914760001739776 315 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 303717325 967198473177088 333 NB :=
  (chkN_sound [] sk_nil 2 303717325 967198473177088 333 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 309222775 984677963656192 339 NB :=
  (good_split (chkN_sound [] sk_nil 2 309222775 984677963656192 339 1419 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 309222775 984677963656192 1419 NB (by decide +kernel) rfl (by decide)))

private theorem near93 : Good 2 331244575 1054595925572608 363 NB :=
  (chkN_sound [] sk_nil 2 331244575 1054595925572608 363 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 336750025 1072075416051712 369 NB :=
  (chkN_sound [] sk_nil 2 336750025 1072075416051712 369 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 342255475 1089554906530816 375 NB :=
  (chkN_sound [] sk_nil 2 342255475 1089554906530816 375 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 358771825 1141993377968128 393 NB :=
  (chkN_sound [] sk_nil 2 358771825 1141993377968128 393 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 364277275 1159472868447232 399 NB :=
  (chkN_sound [] sk_nil 2 364277275 1159472868447232 399 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 386299075 1229390830363648 423 NB :=
  (chkN_sound [] sk_nil 2 386299075 1229390830363648 423 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 397309975 1264349811321856 435 NB :=
  (chkN_sound [] sk_nil 2 397309975 1264349811321856 435 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 413826325 1316788282759168 453 NB :=
  (chkN_sound [] sk_nil 2 413826325 1316788282759168 453 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 419331775 1334267773238272 459 NB :=
  (chkN_sound [] sk_nil 2 419331775 1334267773238272 459 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 424837225 1351747263717376 465 NB :=
  (chkN_sound [] sk_nil 2 424837225 1351747263717376 465 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 452364475 1439144716112896 495 NB :=
  (chkN_sound [] sk_nil 2 452364475 1439144716112896 495 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 474386275 1509062678029312 519 NB :=
  (chkN_sound [] sk_nil 2 474386275 1509062678029312 519 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 534946225 1701337073299456 585 NB :=
  (chkN_sound [] sk_nil 2 534946225 1701337073299456 585 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 551462575 1753775544736768 603 NB :=
  (chkN_sound [] sk_nil 2 551462575 1753775544736768 603 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 556968025 1771255035215872 609 NB :=
  (chkN_sound [] sk_nil 2 556968025 1771255035215872 609 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 562473475 1788734525694976 615 NB :=
  (chkN_sound [] sk_nil 2 562473475 1788734525694976 615 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 578989825 1841172997132288 633 NB :=
  (chkN_sound [] sk_nil 2 578989825 1841172997132288 633 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 590000725 1876131978090496 645 NB :=
  (chkN_sound [] sk_nil 2 590000725 1876131978090496 645 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 606517075 1928570449527808 663 NB :=
  (chkN_sound [] sk_nil 2 606517075 1928570449527808 663 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 612022525 1946049940006912 669 NB :=
  (chkN_sound [] sk_nil 2 612022525 1946049940006912 669 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 617527975 1963529430486016 675 NB :=
  (chkN_sound [] sk_nil 2 617527975 1963529430486016 675 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 3 917575 2913248413184 129 NB :=
  (good_split (chkN_sound [(2, 221135575, 705006115990528, 243), (2, 226641025, 722485606469632, 249), (2, 248662825, 792403568386048, 273), (2, 254168275, 809883058865152, 279), (2, 259673725, 827362549344256, 285), (2, 287200975, 914760001739776, 315), (2, 303717325, 967198473177088, 333), (2, 309222775, 984677963656192, 339), (2, 331244575, 1054595925572608, 363), (2, 336750025, 1072075416051712, 369)] (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 sk_nil)))))))))) 3 917575 2913248413184 129 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 342255475, 1089554906530816, 375), (2, 358771825, 1141993377968128, 393), (2, 364277275, 1159472868447232, 399), (2, 386299075, 1229390830363648, 423), (2, 397309975, 1264349811321856, 435), (2, 413826325, 1316788282759168, 453), (2, 419331775, 1334267773238272, 459), (2, 424837225, 1351747263717376, 465), (2, 452364475, 1439144716112896, 495), (2, 474386275, 1509062678029312, 519)] (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 sk_nil)))))))))) 3 917575 2913248413184 369 519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 534946225, 1701337073299456, 585), (2, 551462575, 1753775544736768, 603), (2, 556968025, 1771255035215872, 609), (2, 562473475, 1788734525694976, 615), (2, 578989825, 1841172997132288, 633), (2, 590000725, 1876131978090496, 645), (2, 606517075, 1928570449527808, 663), (2, 612022525, 1946049940006912, 669), (2, 617527975, 1963529430486016, 675)] (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 sk_nil))))))))) 3 917575 2913248413184 519 693 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 917575 2913248413184 693 NB (by decide +kernel) rfl (by decide)))))

private theorem near115 : Good 2 197466475 629625813299392 183 NB :=
  (chkN_sound [] sk_nil 2 197466475 629625813299392 183 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 204012325 650382708243328 189 NB :=
  (chkN_sound [] sk_nil 2 204012325 650382708243328 189 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 210558175 671139603187264 195 NB :=
  (chkN_sound [] sk_nil 2 210558175 671139603187264 195 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 230195725 733410288019072 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 230195725 733410288019072 213 1585 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 230195725 733410288019072 1585 NB (by decide +kernel) rfl (by decide)))

private theorem near119 : Good 2 243287425 774924077906944 225 NB :=
  (good_split (chkN_sound [] sk_nil 2 243287425 774924077906944 225 1455 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 243287425 774924077906944 1455 NB (by decide +kernel) rfl (by decide)))

private theorem near120 : Good 2 262924975 837194762738752 243 NB :=
  (good_split (chkN_sound [] sk_nil 2 262924975 837194762738752 243 1365 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 262924975 837194762738752 1365 NB (by decide +kernel) rfl (by decide)))

private theorem near121 : Good 2 269470825 857951657682688 249 NB :=
  (chkN_sound [] sk_nil 2 269470825 857951657682688 249 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 276016675 878708552626624 255 NB :=
  (chkN_sound [] sk_nil 2 276016675 878708552626624 255 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 295654225 940979237458432 273 NB :=
  (chkN_sound [] sk_nil 2 295654225 940979237458432 273 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 302200075 961736132402368 279 NB :=
  (chkN_sound [] sk_nil 2 302200075 961736132402368 279 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 308745925 982493027346304 285 NB :=
  (chkN_sound [] sk_nil 2 308745925 982493027346304 285 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 341475175 1086277502065984 315 NB :=
  (chkN_sound [] sk_nil 2 341475175 1086277502065984 315 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 393841975 1252332661617472 363 NB :=
  (chkN_sound [] sk_nil 2 393841975 1252332661617472 363 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 400387825 1273089556561408 369 NB :=
  (chkN_sound [] sk_nil 2 400387825 1273089556561408 369 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 406933675 1293846451505344 375 NB :=
  (chkN_sound [] sk_nil 2 406933675 1293846451505344 375 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 426571225 1356117136337152 393 NB :=
  (chkN_sound [] sk_nil 2 426571225 1356117136337152 393 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 498575575 1584442980720448 459 NB :=
  (chkN_sound [] sk_nil 2 498575575 1584442980720448 459 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 505121425 1605199875664384 465 NB :=
  (chkN_sound [] sk_nil 2 505121425 1605199875664384 465 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 524758975 1667470560496192 483 NB :=
  (chkN_sound [] sk_nil 2 524758975 1667470560496192 483 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 531304825 1688227455440128 489 NB :=
  (chkN_sound [] sk_nil 2 531304825 1688227455440128 489 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 564034075 1792011930159808 519 NB :=
  (chkN_sound [] sk_nil 2 564034075 1792011930159808 519 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 3 1090975 3459482490656 153 NB :=
  (good_split (chkN_sound [(2, 197466475, 629625813299392, 183), (2, 204012325, 650382708243328, 189), (2, 210558175, 671139603187264, 195), (2, 230195725, 733410288019072, 213), (2, 243287425, 774924077906944, 225), (2, 262924975, 837194762738752, 243), (2, 269470825, 857951657682688, 249), (2, 276016675, 878708552626624, 255), (2, 295654225, 940979237458432, 273), (2, 302200075, 961736132402368, 279)] (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 sk_nil)))))))))) 3 1090975 3459482490656 153 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 308745925, 982493027346304, 285), (2, 341475175, 1086277502065984, 315), (2, 393841975, 1252332661617472, 363), (2, 400387825, 1273089556561408, 369), (2, 406933675, 1293846451505344, 375), (2, 426571225, 1356117136337152, 393)] (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 sk_nil)))))) 3 1090975 3459482490656 279 397 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 498575575, 1584442980720448, 459), (2, 505121425, 1605199875664384, 465), (2, 524758975, 1667470560496192, 483), (2, 531304825, 1688227455440128, 489), (2, 564034075, 1792011930159808, 519)] (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 sk_nil))))) 3 1090975 3459482490656 397 521 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1090975 3459482490656 521 NB (by decide +kernel) rfl (by decide)))))

private theorem near137 : Good 2 205312825 654479463824368 183 NB :=
  (chkN_sound [] sk_nil 2 205312825 654479463824368 183 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 212118775 676055709884512 189 NB :=
  (chkN_sound [] sk_nil 2 212118775 676055709884512 189 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 218924725 697631955944656 195 NB :=
  (chkN_sound [] sk_nil 2 218924725 697631955944656 195 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 239342575 762360694125088 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 239342575 762360694125088 213 1453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 239342575 762360694125088 1453 NB (by decide +kernel) rfl (by decide)))

private theorem near141 : Good 2 252954475 805513186245376 225 NB :=
  (good_split (chkN_sound [] sk_nil 2 252954475 805513186245376 225 1369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 252954475 805513186245376 1369 NB (by decide +kernel) rfl (by decide)))

private theorem near142 : Good 2 273372325 870241924425808 243 NB :=
  (chkN_sound [] sk_nil 2 273372325 870241924425808 243 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 280178275 891818170485952 249 NB :=
  (chkN_sound [] sk_nil 2 280178275 891818170485952 249 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 286984225 913394416546096 255 NB :=
  (chkN_sound [] sk_nil 2 286984225 913394416546096 255 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 307402075 978123154726528 273 NB :=
  (chkN_sound [] sk_nil 2 307402075 978123154726528 273 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 314208025 999699400786672 279 NB :=
  (chkN_sound [] sk_nil 2 314208025 999699400786672 279 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 321013975 1021275646846816 285 NB :=
  (chkN_sound [] sk_nil 2 321013975 1021275646846816 285 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 409491325 1301766845628688 363 NB :=
  (chkN_sound [] sk_nil 2 409491325 1301766845628688 363 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 416297275 1323343091688832 369 NB :=
  (chkN_sound [] sk_nil 2 416297275 1323343091688832 369 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 423103225 1344919337748976 375 NB :=
  (chkN_sound [] sk_nil 2 423103225 1344919337748976 375 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 443521075 1409648075929408 393 NB :=
  (chkN_sound [] sk_nil 2 443521075 1409648075929408 393 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 450327025 1431224321989552 399 NB :=
  (chkN_sound [] sk_nil 2 450327025 1431224321989552 399 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 477550825 1517529306230128 423 NB :=
  (chkN_sound [] sk_nil 2 477550825 1517529306230128 423 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 491162725 1560681798350416 435 NB :=
  (chkN_sound [] sk_nil 2 491162725 1560681798350416 435 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 511580575 1625410536530848 453 NB :=
  (chkN_sound [] sk_nil 2 511580575 1625410536530848 453 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 518386525 1646986782590992 459 NB :=
  (chkN_sound [] sk_nil 2 518386525 1646986782590992 459 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 3 1134325 3596041010024 159 NB :=
  (good_split (chkN_sound [(2, 205312825, 654479463824368, 183), (2, 212118775, 676055709884512, 189), (2, 218924725, 697631955944656, 195), (2, 239342575, 762360694125088, 213), (2, 252954475, 805513186245376, 225), (2, 273372325, 870241924425808, 243), (2, 280178275, 891818170485952, 249), (2, 286984225, 913394416546096, 255), (2, 307402075, 978123154726528, 273), (2, 314208025, 999699400786672, 279)] (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 sk_nil)))))))))) 3 1134325 3596041010024 159 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 321013975, 1021275646846816, 285), (2, 409491325, 1301766845628688, 363), (2, 416297275, 1323343091688832, 369), (2, 423103225, 1344919337748976, 375), (2, 443521075, 1409648075929408, 393), (2, 450327025, 1431224321989552, 399), (2, 477550825, 1517529306230128, 423), (2, 491162725, 1560681798350416, 435), (2, 511580575, 1625410536530848, 453), (2, 518386525, 1646986782590992, 459)] (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 sk_nil)))))))))) 3 1134325 3596041010024 279 459 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1134325 3596041010024 459 NB (by decide +kernel) rfl (by decide))))

private theorem near158 : Good 2 213159175 679333114349344 183 NB :=
  (chkN_sound [] sk_nil 2 213159175 679333114349344 183 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 220225225 701728711525696 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 220225225 701728711525696 189 1665 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 220225225 701728711525696 1665 NB (by decide +kernel) rfl (by decide)))

private theorem near160 : Good 2 227291275 724124308702048 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 227291275 724124308702048 195 1555 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 227291275 724124308702048 1555 NB (by decide +kernel) rfl (by decide)))

private theorem near161 : Good 2 248489425 791311100231104 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 248489425 791311100231104 213 1383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 248489425 791311100231104 1383 NB (by decide +kernel) rfl (by decide)))

private theorem near162 : Good 2 262621525 836102294583808 225 NB :=
  (chkN_sound [] sk_nil 2 262621525 836102294583808 225 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 283819675 903289086112864 243 NB :=
  (chkN_sound [] sk_nil 2 283819675 903289086112864 243 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 290885725 925684683289216 249 NB :=
  (chkN_sound [] sk_nil 2 290885725 925684683289216 249 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 297951775 948080280465568 255 NB :=
  (chkN_sound [] sk_nil 2 297951775 948080280465568 255 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 319149925 1015267071994624 273 NB :=
  (chkN_sound [] sk_nil 2 319149925 1015267071994624 273 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 326215975 1037662669170976 279 NB :=
  (chkN_sound [] sk_nil 2 326215975 1037662669170976 279 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 389810425 1239223043758144 333 NB :=
  (chkN_sound [] sk_nil 2 389810425 1239223043758144 333 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 396876475 1261618640934496 339 NB :=
  (chkN_sound [] sk_nil 2 396876475 1261618640934496 339 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 425140675 1351201029639904 363 NB :=
  (chkN_sound [] sk_nil 2 425140675 1351201029639904 363 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 432206725 1373596626816256 369 NB :=
  (chkN_sound [] sk_nil 2 432206725 1373596626816256 369 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 439272775 1395992223992608 375 NB :=
  (chkN_sound [] sk_nil 2 439272775 1395992223992608 375 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 460470925 1463179015521664 393 NB :=
  (chkN_sound [] sk_nil 2 460470925 1463179015521664 393 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 467536975 1485574612698016 399 NB :=
  (chkN_sound [] sk_nil 2 467536975 1485574612698016 399 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 495801175 1575157001403424 423 NB :=
  (chkN_sound [] sk_nil 2 495801175 1575157001403424 423 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 509933275 1619948195756128 435 NB :=
  (chkN_sound [] sk_nil 2 509933275 1619948195756128 435 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 3 1177675 3732599529392 165 NB :=
  (good_split (chkN_sound [(2, 213159175, 679333114349344, 183), (2, 220225225, 701728711525696, 189), (2, 227291275, 724124308702048, 195), (2, 248489425, 791311100231104, 213), (2, 262621525, 836102294583808, 225), (2, 283819675, 903289086112864, 243), (2, 290885725, 925684683289216, 249), (2, 297951775, 948080280465568, 255), (2, 319149925, 1015267071994624, 273), (2, 326215975, 1037662669170976, 279)] (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 sk_nil)))))))))) 3 1177675 3732599529392 165 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 389810425, 1239223043758144, 333), (2, 396876475, 1261618640934496, 339), (2, 425140675, 1351201029639904, 363), (2, 432206725, 1373596626816256, 369), (2, 439272775, 1395992223992608, 375), (2, 460470925, 1463179015521664, 393), (2, 467536975, 1485574612698016, 399), (2, 495801175, 1575157001403424, 423), (2, 509933275, 1619948195756128, 435)] (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 sk_nil))))))))) 3 1177675 3732599529392 279 435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1177675 3732599529392 435 NB (by decide +kernel) rfl (by decide))))

private theorem near178 : Good 2 244544575 778747716449248 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 244544575 778747716449248 189 1359 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 244544575 778747716449248 1359 NB (by decide +kernel) rfl (by decide)))

private theorem near179 : Good 2 252390925 803601366974224 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 252390925 803601366974224 195 1315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 252390925 803601366974224 1315 NB (by decide +kernel) rfl (by decide)))

private theorem near180 : Good 2 275929975 878162318549152 213 NB :=
  (chkN_sound [] sk_nil 2 275929975 878162318549152 213 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 291622675 927869619599104 225 NB :=
  (chkN_sound [] sk_nil 2 291622675 927869619599104 225 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 315161725 1002430571174032 243 NB :=
  (chkN_sound [] sk_nil 2 315161725 1002430571174032 243 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 330854425 1052137872223984 255 NB :=
  (chkN_sound [] sk_nil 2 330854425 1052137872223984 255 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 362239825 1151552474323888 279 NB :=
  (chkN_sound [] sk_nil 2 362239825 1151552474323888 279 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 370086175 1176406124848864 285 NB :=
  (chkN_sound [] sk_nil 2 370086175 1176406124848864 285 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 409317925 1300674377473744 315 NB :=
  (chkN_sound [] sk_nil 2 409317925 1300674377473744 315 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 432856975 1375235329048672 333 NB :=
  (chkN_sound [] sk_nil 2 432856975 1375235329048672 333 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 3 1307725 4142275087496 183 NB :=
  (good_split (chkN_sound [(2, 244544575, 778747716449248, 189), (2, 252390925, 803601366974224, 195), (2, 275929975, 878162318549152, 213), (2, 291622675, 927869619599104, 225), (2, 315161725, 1002430571174032, 243), (2, 330854425, 1052137872223984, 255), (2, 362239825, 1151552474323888, 279), (2, 370086175, 1176406124848864, 285), (2, 409317925, 1300674377473744, 315), (2, 432856975, 1375235329048672, 333)] (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 sk_nil)))))))))) 3 1307725 4142275087496 183 333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1307725 4142275087496 333 NB (by decide +kernel) rfl (by decide)))

private theorem near189 : Good 2 260757475 830093719731616 195 NB :=
  (chkN_sound [] sk_nil 2 260757475 830093719731616 195 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 285076825 907112724655168 213 NB :=
  (chkN_sound [] sk_nil 2 285076825 907112724655168 213 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 301289725 958458727937536 225 NB :=
  (chkN_sound [] sk_nil 2 301289725 958458727937536 225 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 341821975 1086823736143456 255 NB :=
  (chkN_sound [] sk_nil 2 341821975 1086823736143456 255 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 366141325 1163842741067008 273 NB :=
  (chkN_sound [] sk_nil 2 366141325 1163842741067008 273 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 374247775 1189515742708192 279 NB :=
  (chkN_sound [] sk_nil 2 374247775 1189515742708192 279 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 382354225 1215188744349376 285 NB :=
  (chkN_sound [] sk_nil 2 382354225 1215188744349376 285 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 422886475 1343553752555296 315 NB :=
  (chkN_sound [] sk_nil 2 422886475 1343553752555296 315 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 447205825 1420572757478848 333 NB :=
  (chkN_sound [] sk_nil 2 447205825 1420572757478848 333 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 455312275 1446245759120032 339 NB :=
  (chkN_sound [] sk_nil 2 455312275 1446245759120032 339 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 3 1351075 4278833606864 189 NB :=
  (good_split (chkN_sound [(2, 260757475, 830093719731616, 195), (2, 285076825, 907112724655168, 213), (2, 301289725, 958458727937536, 225), (2, 341821975, 1086823736143456, 255), (2, 366141325, 1163842741067008, 273), (2, 374247775, 1189515742708192, 279), (2, 382354225, 1215188744349376, 285), (2, 422886475, 1343553752555296, 315), (2, 447205825, 1420572757478848, 333), (2, 455312275, 1446245759120032, 339)] (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 sk_nil)))))))))) 3 1351075 4278833606864 189 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1351075 4278833606864 339 NB (by decide +kernel) rfl (by decide)))

private theorem near200 : Good 2 294223675 936063130761184 213 NB :=
  (chkN_sound [] sk_nil 2 294223675 936063130761184 213 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 310956775 989047836275968 225 NB :=
  (chkN_sound [] sk_nil 2 310956775 989047836275968 225 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 352789525 1121509600062928 255 NB :=
  (chkN_sound [] sk_nil 2 352789525 1121509600062928 255 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 377889175 1200986658335104 273 NB :=
  (chkN_sound [] sk_nil 2 377889175 1200986658335104 273 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 386255725 1227479011092496 279 NB :=
  (chkN_sound [] sk_nil 2 386255725 1227479011092496 279 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 394622275 1253971363849888 285 NB :=
  (chkN_sound [] sk_nil 2 394622275 1253971363849888 285 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 436455025 1386433127636848 315 NB :=
  (chkN_sound [] sk_nil 2 436455025 1386433127636848 315 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 461554675 1465910185909024 333 NB :=
  (chkN_sound [] sk_nil 2 461554675 1465910185909024 333 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 469921225 1492402538666416 339 NB :=
  (chkN_sound [] sk_nil 2 469921225 1492402538666416 339 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 503387425 1598371949695984 363 NB :=
  (chkN_sound [] sk_nil 2 503387425 1598371949695984 363 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 3 1394425 4415392126232 195 NB :=
  (good_split (chkN_sound [(2, 294223675, 936063130761184, 213), (2, 310956775, 989047836275968, 225), (2, 352789525, 1121509600062928, 255), (2, 377889175, 1200986658335104, 273), (2, 386255725, 1227479011092496, 279), (2, 394622275, 1253971363849888, 285), (2, 436455025, 1386433127636848, 315), (2, 461554675, 1465910185909024, 333), (2, 469921225, 1492402538666416, 339), (2, 503387425, 1598371949695984, 363)] (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 sk_nil)))))))))) 3 1394425 4415392126232 195 363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1394425 4415392126232 363 NB (by decide +kernel) rfl (by decide)))

private theorem near211 : Good 2 376545325 1196616785715328 249 NB :=
  (chkN_sound [] sk_nil 2 376545325 1196616785715328 249 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 385692175 1225567191821344 255 NB :=
  (chkN_sound [] sk_nil 2 385692175 1225567191821344 255 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 413132725 1312418410139392 273 NB :=
  (chkN_sound [] sk_nil 2 413132725 1312418410139392 273 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 422279575 1341368816245408 279 NB :=
  (chkN_sound [] sk_nil 2 422279575 1341368816245408 279 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 431426425 1370319222351424 285 NB :=
  (chkN_sound [] sk_nil 2 431426425 1370319222351424 285 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 477160675 1515071252881504 315 NB :=
  (chkN_sound [] sk_nil 2 477160675 1515071252881504 315 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 513748075 1630872877305568 339 NB :=
  (chkN_sound [] sk_nil 2 513748075 1630872877305568 339 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 550335475 1746674501729632 363 NB :=
  (chkN_sound [] sk_nil 2 550335475 1746674501729632 363 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 3 1524475 4825067684336 213 NB :=
  (good_split (chkN_sound [(2, 376545325, 1196616785715328, 249), (2, 385692175, 1225567191821344, 255), (2, 413132725, 1312418410139392, 273), (2, 422279575, 1341368816245408, 279), (2, 431426425, 1370319222351424, 285), (2, 477160675, 1515071252881504, 315), (2, 513748075, 1630872877305568, 339), (2, 550335475, 1746674501729632, 363)] (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 sk_nil)))))))) 3 1524475 4825067684336 213 363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1524475 4825067684336 363 NB (by decide +kernel) rfl (by decide)))

private theorem near220 : Good 2 436628425 1386706244675584 273 NB :=
  (chkN_sound [] sk_nil 2 436628425 1386706244675584 273 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 446295475 1417295353014016 279 NB :=
  (chkN_sound [] sk_nil 2 446295475 1417295353014016 279 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 455962525 1447884461352448 285 NB :=
  (chkN_sound [] sk_nil 2 455962525 1447884461352448 285 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 504297775 1600830003044608 315 NB :=
  (chkN_sound [] sk_nil 2 504297775 1600830003044608 315 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 533298925 1692597328059904 333 NB :=
  (chkN_sound [] sk_nil 2 533298925 1692597328059904 333 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 542965975 1723186436398336 339 NB :=
  (chkN_sound [] sk_nil 2 542965975 1723186436398336 339 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 3 1611175 5098184723072 225 NB :=
  (good_split (chkN_sound [(2, 436628425, 1386706244675584, 273), (2, 446295475, 1417295353014016, 279), (2, 455962525, 1447884461352448, 285), (2, 504297775, 1600830003044608, 315), (2, 533298925, 1692597328059904, 333), (2, 542965975, 1723186436398336, 339)] (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 sk_nil)))))) 3 1611175 5098184723072 225 341 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1611175 5098184723072 341 NB (by decide +kernel) rfl (by decide)))

private theorem near227 : Good 2 492766675 1564232319853984 285 NB :=
  (chkN_sound [] sk_nil 2 492766675 1564232319853984 285 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 545003425 1729468128289264 315 NB :=
  (chkN_sound [] sk_nil 2 545003425 1729468128289264 315 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 576345475 1828609613350432 333 NB :=
  (chkN_sound [] sk_nil 2 576345475 1828609613350432 333 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 586792825 1861656775037488 339 NB :=
  (chkN_sound [] sk_nil 2 586792825 1861656775037488 339 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 3 1741225 5507860281176 243 NB :=
  (good_split (chkN_sound [(2, 492766675, 1564232319853984, 285), (2, 545003425, 1729468128289264, 315), (2, 576345475, 1828609613350432, 333), (2, 586792825, 1861656775037488, 339)] (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 sk_nil)))) 3 1741225 5507860281176 243 375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1741225 5507860281176 375 NB (by decide +kernel) rfl (by decide)))

private theorem near232 : Good 2 601401775 1907813554583872 339 NB :=
  (chkN_sound [] sk_nil 2 601401775 1907813554583872 339 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 644231575 2043279605796928 363 NB :=
  (chkN_sound [] sk_nil 2 644231575 2043279605796928 363 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 3 1784575 5644418800544 249 NB :=
  (chkN_sound [(2, 601401775, 1907813554583872, 339), (2, 644231575, 2043279605796928, 363)] (sk_cons near232 (sk_cons near233 sk_nil)) 3 1784575 5644418800544 249 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 3 1827925 5780977319912 255 NB :=
  (chkN_sound [] sk_nil 3 1827925 5780977319912 255 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 4 7225 22759753228 19 NB :=
  (good_split (chkN_sound [(3, 700825, 2230455816344, 99), (3, 744175, 2367014335712, 105), (3, 874225, 2776689893816, 123), (3, 917575, 2913248413184, 129), (3, 1090975, 3459482490656, 153), (3, 1134325, 3596041010024, 159), (3, 1177675, 3732599529392, 165), (3, 1307725, 4142275087496, 183), (3, 1351075, 4278833606864, 189), (3, 1394425, 4415392126232, 195)] (sk_cons near23 (sk_cons near53 (sk_cons near84 (sk_cons near114 (sk_cons near136 (sk_cons near157 (sk_cons near177 (sk_cons near188 (sk_cons near199 (sk_cons near210 sk_nil)))))))))) 4 7225 22759753228 19 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 1524475, 4825067684336, 213), (3, 1611175, 5098184723072, 225), (3, 1741225, 5507860281176, 243), (3, 1784575, 5644418800544, 249), (3, 1827925, 5780977319912, 255)] (sk_cons near219 (sk_cons near226 (sk_cons near231 (sk_cons near234 (sk_cons near235 sk_nil))))) 4 7225 22759753228 195 NB (by decide +kernel) rfl (by decide)))

private theorem near237 : Good 2 326379775 1040673184021408 669 NB :=
  (chkN_sound [] sk_nil 2 326379775 1040673184021408 669 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 329315725 1050020547949744 675 NB :=
  (chkN_sound [] sk_nil 2 329315725 1050020547949744 675 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 338123575 1078062639734752 693 NB :=
  (chkN_sound [] sk_nil 2 338123575 1078062639734752 693 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 341059525 1087410003663088 699 NB :=
  (chkN_sound [] sk_nil 2 341059525 1087410003663088 699 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 343995475 1096757367591424 705 NB :=
  (chkN_sound [] sk_nil 2 343995475 1096757367591424 705 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 355739275 1134146823304768 729 NB :=
  (chkN_sound [] sk_nil 2 355739275 1134146823304768 729 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 358675225 1143494187233104 735 NB :=
  (chkN_sound [] sk_nil 2 358675225 1143494187233104 735 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 367483075 1171536279018112 753 NB :=
  (chkN_sound [] sk_nil 2 367483075 1171536279018112 753 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 370419025 1180883642946448 759 NB :=
  (chkN_sound [] sk_nil 2 370419025 1180883642946448 759 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 385098775 1227620462588128 789 NB :=
  (chkN_sound [] sk_nil 2 385098775 1227620462588128 789 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 402714475 1283704646158144 825 NB :=
  (chkN_sound [] sk_nil 2 402714475 1283704646158144 825 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 411522325 1311746737943152 843 NB :=
  (chkN_sound [] sk_nil 2 411522325 1311746737943152 843 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 417394225 1330441465799824 855 NB :=
  (chkN_sound [] sk_nil 2 417394225 1330441465799824 855 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 426202075 1358483557584832 873 NB :=
  (chkN_sound [] sk_nil 2 426202075 1358483557584832 873 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 429138025 1367830921513168 879 NB :=
  (chkN_sound [] sk_nil 2 429138025 1367830921513168 879 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 432073975 1377178285441504 885 NB :=
  (chkN_sound [] sk_nil 2 432073975 1377178285441504 885 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 440881825 1405220377226512 903 NB :=
  (chkN_sound [] sk_nil 2 440881825 1405220377226512 903 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 443817775 1414567741154848 909 NB :=
  (chkN_sound [] sk_nil 2 443817775 1414567741154848 909 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 446753725 1423915105083184 915 NB :=
  (chkN_sound [] sk_nil 2 446753725 1423915105083184 915 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 458497525 1461304560796528 939 NB :=
  (chkN_sound [] sk_nil 2 458497525 1461304560796528 939 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 3 489325 1557893988056 39 NB :=
  (good_split (chkN_sound [(2, 326379775, 1040673184021408, 669), (2, 329315725, 1050020547949744, 675), (2, 338123575, 1078062639734752, 693), (2, 341059525, 1087410003663088, 699), (2, 343995475, 1096757367591424, 705), (2, 355739275, 1134146823304768, 729), (2, 358675225, 1143494187233104, 735), (2, 367483075, 1171536279018112, 753), (2, 370419025, 1180883642946448, 759), (2, 385098775, 1227620462588128, 789)] (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 sk_nil)))))))))) 3 489325 1557893988056 39 789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 402714475, 1283704646158144, 825), (2, 411522325, 1311746737943152, 843), (2, 417394225, 1330441465799824, 855), (2, 426202075, 1358483557584832, 873), (2, 429138025, 1367830921513168, 879), (2, 432073975, 1377178285441504, 885), (2, 440881825, 1405220377226512, 903), (2, 443817775, 1414567741154848, 909), (2, 446753725, 1423915105083184, 915), (2, 458497525, 1461304560796528, 939)] (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 sk_nil)))))))))) 3 489325 1557893988056 789 939 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 489325 1557893988056 939 NB (by decide +kernel) rfl (by decide))))

private theorem near258 : Good 2 109754275 349952186369632 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 109754275 349952186369632 195 1915 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 109754275 349952186369632 1915 NB (by decide +kernel) rfl (by decide)))

private theorem near259 : Good 2 119990425 382421976857536 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 119990425 382421976857536 213 1933 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 119990425 382421976857536 1933 NB (by decide +kernel) rfl (by decide)))

private theorem near260 : Good 2 126814525 404068503849472 225 NB :=
  (good_split (chkN_sound [] sk_nil 2 126814525 404068503849472 225 1659 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 126814525 404068503849472 1659 NB (by decide +kernel) rfl (by decide)))

private theorem near261 : Good 2 137050675 436538294337376 243 NB :=
  (good_split (chkN_sound [] sk_nil 2 137050675 436538294337376 243 1483 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 137050675 436538294337376 1483 NB (by decide +kernel) rfl (by decide)))

private theorem near262 : Good 2 140462725 447361557833344 249 NB :=
  (good_split (chkN_sound [] sk_nil 2 140462725 447361557833344 249 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 140462725 447361557833344 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near263 : Good 2 143874775 458184821329312 255 NB :=
  (good_split (chkN_sound [] sk_nil 2 143874775 458184821329312 255 1413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 143874775 458184821329312 1413 NB (by decide +kernel) rfl (by decide)))

private theorem near264 : Good 2 154110925 490654611817216 273 NB :=
  (chkN_sound [] sk_nil 2 154110925 490654611817216 273 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 157522975 501477875313184 279 NB :=
  (chkN_sound [] sk_nil 2 157522975 501477875313184 279 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 160935025 512301138809152 285 NB :=
  (chkN_sound [] sk_nil 2 160935025 512301138809152 285 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 174583225 555594192793024 309 NB :=
  (chkN_sound [] sk_nil 2 174583225 555594192793024 309 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 177995275 566417456288992 315 NB :=
  (chkN_sound [] sk_nil 2 177995275 566417456288992 315 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 188231425 598887246776896 333 NB :=
  (chkN_sound [] sk_nil 2 188231425 598887246776896 333 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 191643475 609710510272864 339 NB :=
  (chkN_sound [] sk_nil 2 191643475 609710510272864 339 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 222351925 707119881736576 393 NB :=
  (chkN_sound [] sk_nil 2 222351925 707119881736576 393 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 225763975 717943145232544 399 NB :=
  (chkN_sound [] sk_nil 2 225763975 717943145232544 399 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 239412175 761236199216416 423 NB :=
  (chkN_sound [] sk_nil 2 239412175 761236199216416 423 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 246236275 782882726208352 435 NB :=
  (chkN_sound [] sk_nil 2 246236275 782882726208352 435 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 280356775 891115361168032 495 NB :=
  (chkN_sound [] sk_nil 2 280356775 891115361168032 495 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 3 568675 1803877249328 45 NB :=
  (good_split (chkN_sound [(2, 109754275, 349952186369632, 195), (2, 119990425, 382421976857536, 213), (2, 126814525, 404068503849472, 225), (2, 137050675, 436538294337376, 243), (2, 140462725, 447361557833344, 249), (2, 143874775, 458184821329312, 255), (2, 154110925, 490654611817216, 273), (2, 157522975, 501477875313184, 279), (2, 160935025, 512301138809152, 285), (2, 174583225, 555594192793024, 309)] (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 sk_nil)))))))))) 3 568675 1803877249328 45 309 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 177995275, 566417456288992, 315), (2, 188231425, 598887246776896, 333), (2, 191643475, 609710510272864, 339), (2, 222351925, 707119881736576, 393), (2, 225763975, 717943145232544, 399), (2, 239412175, 761236199216416, 423), (2, 246236275, 782882726208352, 435)] (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 sk_nil))))))) 3 568675 1803877249328 309 437 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 280356775, 891115361168032, 495)] (sk_cons near275 sk_nil) 3 568675 1803877249328 437 511 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 568675 1803877249328 511 NB (by decide +kernel) rfl (by decide)))))

private theorem near277 : Good 3 29214025 92530703448484 49 NB :=
  (chkN_sound [] sk_nil 3 29214025 92530703448484 49 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 3 37149025 117375012836956 55 NB :=
  (good_split (chkN_sound [] sk_nil 3 37149025 117375012836956 55 231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 37149025 117375012836956 231 NB (by decide +kernel) rfl (by decide)))

private theorem near279 : Good 2 7503904675 23808063903153488 165 NB :=
  (chkN_sound [] sk_nil 2 7503904675 23808063903153488 165 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 8332556725 26421144087645944 183 NB :=
  (chkN_sound [] sk_nil 2 8332556725 26421144087645944 183 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 3 46036225 145171121360692 61 NB :=
  (good_split (chkN_sound [(2, 7503904675, 23808063903153488, 165), (2, 8332556725, 26421144087645944, 183)] (sk_cons near279 (sk_cons near280 sk_nil)) 3 46036225 145171121360692 61 189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 46036225 145171121360692 189 NB (by decide +kernel) rfl (by decide)))

private theorem near282 : Good 2 78252325 249099049248112 99 NB :=
  (chkN_sound [] sk_nil 2 78252325 249099049248112 99 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 83092675 264350011446976 105 NB :=
  (chkN_sound [] sk_nil 2 83092675 264350011446976 105 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 121815475 386357709037888 153 NB :=
  (chkN_sound [] sk_nil 2 121815475 386357709037888 153 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 126655825 401608671236752 159 NB :=
  (chkN_sound [] sk_nil 2 126655825 401608671236752 159 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 131496175 416859633435616 165 NB :=
  (chkN_sound [] sk_nil 2 131496175 416859633435616 165 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 146017225 462612520032208 183 NB :=
  (chkN_sound [] sk_nil 2 146017225 462612520032208 183 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 150857575 477863482231072 189 NB :=
  (chkN_sound [] sk_nil 2 150857575 477863482231072 189 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 155697925 493114444429936 195 NB :=
  (chkN_sound [] sk_nil 2 155697925 493114444429936 195 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 170218975 538867331026528 213 NB :=
  (chkN_sound [] sk_nil 2 170218975 538867331026528 213 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 179899675 569369255424256 225 NB :=
  (chkN_sound [] sk_nil 2 179899675 569369255424256 225 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 3 806725 2541827033144 63 NB :=
  (good_split (chkN_sound [(2, 78252325, 249099049248112, 99), (2, 83092675, 264350011446976, 105), (2, 121815475, 386357709037888, 153), (2, 126655825, 401608671236752, 159), (2, 131496175, 416859633435616, 165), (2, 146017225, 462612520032208, 183), (2, 150857575, 477863482231072, 189), (2, 155697925, 493114444429936, 195), (2, 170218975, 538867331026528, 213), (2, 179899675, 569369255424256, 225)] (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 sk_nil)))))))))) 3 806725 2541827033144 63 225 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 806725 2541827033144 225 NB (by decide +kernel) rfl (by decide)))

private theorem near293 : Good 2 91265725 289932270619264 105 NB :=
  (chkN_sound [] sk_nil 2 91265725 289932270619264 105 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 11314291675 35915360022961328 115 NB :=
  (chkN_sound [] sk_nil 2 11314291675 35915360022961328 115 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 107215075 340112855918752 123 NB :=
  (chkN_sound [] sk_nil 2 107215075 340112855918752 123 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 112531525 356839717685248 129 NB :=
  (chkN_sound [] sk_nil 2 112531525 356839717685248 129 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 15205933075 48209603421335888 133 NB :=
  (chkN_sound [] sk_nil 2 15205933075 48209603421335888 133 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 16630741675 52709129236523312 139 NB :=
  (chkN_sound [] sk_nil 2 16630741675 52709129236523312 139 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 18119347675 57409377392908688 145 NB :=
  (chkN_sound [] sk_nil 2 18119347675 57409377392908688 145 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 19671751075 62310347890492016 151 NB :=
  (chkN_sound [] sk_nil 2 19671751075 62310347890492016 151 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 133797325 423747164751232 153 NB :=
  (chkN_sound [] sk_nil 2 133797325 423747164751232 153 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 139113775 440474026517728 159 NB :=
  (chkN_sound [] sk_nil 2 139113775 440474026517728 159 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 3 886075 2787810294416 69 NB :=
  (good_split (chkN_sound [(2, 91265725, 289932270619264, 105), (2, 11314291675, 35915360022961328, 115), (2, 107215075, 340112855918752, 123), (2, 112531525, 356839717685248, 129), (2, 15205933075, 48209603421335888, 133), (2, 16630741675, 52709129236523312, 139), (2, 18119347675, 57409377392908688, 145), (2, 19671751075, 62310347890492016, 151), (2, 133797325, 423747164751232, 153), (2, 139113775, 440474026517728, 159)] (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 sk_nil)))))))))) 3 886075 2787810294416 69 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 886075 2787810294416 159 NB (by decide +kernel) rfl (by decide)))

private theorem near304 : Good 2 10466754325 33119760258605048 159 NB :=
  (chkN_sound [] sk_nil 2 10466754325 33119760258605048 159 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 10866757675 34377472673488784 165 NB :=
  (chkN_sound [] sk_nil 2 10866757675 34377472673488784 165 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 3 66667225 209618735813956 73 NB :=
  (good_split (chkN_sound [(2, 10466754325, 33119760258605048, 159), (2, 10866757675, 34377472673488784, 165)] (sk_cons near304 (sk_cons near305 sk_nil)) 3 66667225 209618735813956 73 185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 66667225 209618735813956 185 NB (by decide +kernel) rfl (by decide)))

private theorem near307 : Good 2 11053150825 35061552123086216 109 NB :=
  (chkN_sound [] sk_nil 2 11053150825 35061552123086216 109 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 12327511825 39084362377928504 115 NB :=
  (chkN_sound [] sk_nil 2 12327511825 39084362377928504 115 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 186327025 588555949803472 195 NB :=
  (chkN_sound [] sk_nil 2 186327025 588555949803472 195 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 3 965425 3033793555688 75 NB :=
  (good_split (chkN_sound [(2, 11053150825, 35061552123086216, 109), (2, 12327511825, 39084362377928504, 115)] (sk_cons near307 (sk_cons near308 sk_nil)) 3 965425 3033793555688 75 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 186327025, 588555949803472, 195)] (sk_cons near309 sk_nil) 3 965425 3033793555688 115 NB (by decide +kernel) rfl (by decide)))

private theorem near311 : Good 3 91107025 285873546808276 85 NB :=
  (chkN_sound [] sk_nil 3 91107025 285873546808276 85 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 3 104755225 328428651008332 91 NB :=
  (chkN_sound [] sk_nil 3 104755225 328428651008332 91 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 3 1282825 4017726600776 99 NB :=
  (chkN_sound [] sk_nil 3 1282825 4017726600776 99 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 3 1362175 4263709862048 105 NB :=
  (chkN_sound [] sk_nil 3 1362175 4263709862048 105 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 4 13225 40997210212 25 NB :=
  (good_split (chkN_sound [(3, 489325, 1557893988056, 39), (3, 568675, 1803877249328, 45), (3, 29214025, 92530703448484, 49), (3, 37149025, 117375012836956, 55), (3, 46036225, 145171121360692, 61), (3, 806725, 2541827033144, 63), (3, 886075, 2787810294416, 69), (3, 66667225, 209618735813956, 73), (3, 965425, 3033793555688, 75), (3, 91107025, 285873546808276, 85)] (sk_cons near257 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near281 (sk_cons near292 (sk_cons near303 (sk_cons near306 (sk_cons near310 (sk_cons near311 sk_nil)))))))))) 4 13225 40997210212 25 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 104755225, 328428651008332, 91), (3, 1282825, 4017726600776, 99), (3, 1362175, 4263709862048, 105)] (sk_cons near312 (sk_cons near313 (sk_cons near314 sk_nil))) 4 13225 40997210212 85 NB (by decide +kernel) rfl (by decide)))

private theorem near316 : Good 2 75458725 240467839118416 99 NB :=
  (good_split (chkN_sound [] sk_nil 2 75458725 240467839118416 99 1749 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 75458725 240467839118416 1749 2653 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 75458725 240467839118416 2653 NB (by decide +kernel) rfl (by decide))))

private theorem near317 : Good 2 80126275 255190359880768 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 80126275 255190359880768 105 1359 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 80126275 255190359880768 1359 NB (by decide +kernel) rfl (by decide)))

private theorem near318 : Good 2 94128925 299357922167824 123 NB :=
  (chkN_sound [] sk_nil 2 94128925 299357922167824 123 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 117466675 372970525979584 153 NB :=
  (chkN_sound [] sk_nil 2 117466675 372970525979584 153 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 122134225 387693046741936 159 NB :=
  (chkN_sound [] sk_nil 2 122134225 387693046741936 159 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 126801775 402415567504288 165 NB :=
  (chkN_sound [] sk_nil 2 126801775 402415567504288 165 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 140804425 446583129791344 183 NB :=
  (chkN_sound [] sk_nil 2 140804425 446583129791344 183 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 145471975 461305650553696 189 NB :=
  (chkN_sound [] sk_nil 2 145471975 461305650553696 189 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 150139525 476028171316048 195 NB :=
  (chkN_sound [] sk_nil 2 150139525 476028171316048 195 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 164142175 520195733603104 213 NB :=
  (chkN_sound [] sk_nil 2 164142175 520195733603104 213 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 3 777925 2453753460392 39 NB :=
  (good_split (chkN_sound [(2, 75458725, 240467839118416, 99), (2, 80126275, 255190359880768, 105), (2, 94128925, 299357922167824, 123), (2, 117466675, 372970525979584, 153), (2, 122134225, 387693046741936, 159), (2, 126801775, 402415567504288, 165), (2, 140804425, 446583129791344, 183), (2, 145471975, 461305650553696, 189), (2, 150139525, 476028171316048, 195), (2, 164142175, 520195733603104, 213)] (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 sk_nil)))))))))) 3 777925 2453753460392 39 213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 777925 2453753460392 213 NB (by decide +kernel) rfl (by decide)))

private theorem near327 : Good 2 5336796775 16911268849021664 153 NB :=
  (chkN_sound [] sk_nil 2 5336796775 16911268849021664 153 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 5548854925 17578818935167256 159 NB :=
  (chkN_sound [] sk_nil 2 5548854925 17578818935167256 159 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 3 35343025 111258347690932 43 NB :=
  (good_split (chkN_sound [(2, 5336796775, 16911268849021664, 153), (2, 5548854925, 17578818935167256, 159)] (sk_cons near327 (sk_cons near328 sk_nil)) 3 35343025 111258347690932 43 171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 35343025 111258347690932 171 NB (by decide +kernel) rfl (by decide)))

private theorem near330 : Good 2 65997475 210247928079904 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 65997475 210247928079904 75 1455 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 65997475 210247928079904 1455 NB (by decide +kernel) rfl (by decide)))

private theorem near331 : Good 2 93119725 295483574598784 105 NB :=
  (chkN_sound [] sk_nil 2 93119725 295483574598784 105 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 10350754675 32835612227289872 109 NB :=
  (chkN_sound [] sk_nil 2 10350754675 32835612227289872 109 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 11544133675 36603027803424368 115 NB :=
  (chkN_sound [] sk_nil 2 11544133675 36603027803424368 115 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 109393075 346624962510112 123 NB :=
  (chkN_sound [] sk_nil 2 109393075 346624962510112 123 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 114817525 363672091813888 129 NB :=
  (chkN_sound [] sk_nil 2 114817525 363672091813888 129 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 15514831075 49132667841699728 133 NB :=
  (chkN_sound [] sk_nil 2 15514831075 49132667841699728 133 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 16968583675 53718345624415472 139 NB :=
  (chkN_sound [] sk_nil 2 16968583675 53718345624415472 139 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 136515325 431860609028992 153 NB :=
  (chkN_sound [] sk_nil 2 136515325 431860609028992 153 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 141939775 448907738332768 159 NB :=
  (chkN_sound [] sk_nil 2 141939775 448907738332768 159 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 3 904075 2841188217296 45 NB :=
  (good_split (chkN_sound [(2, 65997475, 210247928079904, 75), (2, 93119725, 295483574598784, 105), (2, 10350754675, 32835612227289872, 109), (2, 11544133675, 36603027803424368, 115), (2, 109393075, 346624962510112, 123), (2, 114817525, 363672091813888, 129), (2, 15514831075, 49132667841699728, 133), (2, 16968583675, 53718345624415472, 139), (2, 136515325, 431860609028992, 153), (2, 141939775, 448907738332768, 159)] (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 sk_nil)))))))))) 3 904075 2841188217296 45 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 904075 2841188217296 159 NB (by decide +kernel) rfl (by decide)))

private theorem near341 : Good 2 7013077975 22152486240418976 153 NB :=
  (chkN_sound [] sk_nil 2 7013077975 22152486240418976 153 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 7291743325 23026926486751304 159 NB :=
  (chkN_sound [] sk_nil 2 7291743325 23026926486751304 159 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 3 46444225 145740041055388 49 NB :=
  (good_split (chkN_sound [(2, 7013077975, 22152486240418976, 153), (2, 7291743325, 23026926486751304, 159)] (sk_cons near341 (sk_cons near342 sk_nil)) 3 46444225 145740041055388 49 161 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 46444225 145740041055388 161 NB (by decide +kernel) rfl (by decide)))

private theorem near344 : Good 2 8917942975 28100384628409184 153 NB :=
  (chkN_sound [] sk_nil 2 8917942975 28100384628409184 153 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 3 59059225 184870951502692 55 NB :=
  (chkN_sound [(2, 8917942975, 28100384628409184, 153)] (sk_cons near344 sk_nil) 3 59059225 184870951502692 55 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 3 73188025 228651079032844 61 NB :=
  (chkN_sound [] sk_nil 3 73188025 228651079032844 61 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 132100075 416363218752832 105 NB :=
  (chkN_sound [] sk_nil 2 132100075 416363218752832 105 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 3 1282525 4003492488008 63 NB :=
  (good_split (chkN_sound [(2, 132100075, 416363218752832, 105)] (sk_cons near347 sk_nil) 3 1282525 4003492488008 63 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1282525 4003492488008 111 NB (by decide +kernel) rfl (by decide)))

private theorem near349 : Good 4 21025 64572459484 31 NB :=
  (chkN_sound [(3, 777925, 2453753460392, 39), (3, 35343025, 111258347690932, 43), (3, 904075, 2841188217296, 45), (3, 46444225, 145740041055388, 49), (3, 59059225, 184870951502692, 55), (3, 73188025, 228651079032844, 61), (3, 1282525, 4003492488008, 63)] (sk_cons near326 (sk_cons near329 (sk_cons near340 (sk_cons near343 (sk_cons near345 (sk_cons near346 (sk_cons near348 sk_nil))))))) 4 21025 64572459484 31 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 26684067925 83939888692919528 133 NB :=
  (chkN_sound [] sk_nil 2 26684067925 83939888692919528 133 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 3 1554925 4853980725896 43 NB :=
  (good_split (chkN_sound [] sk_nil 3 1554925 4853980725896 43 69 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 26684067925, 83939888692919528, 133)] (sk_cons near350 sk_nil) 3 1554925 4853980725896 69 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1554925 4853980725896 133 NB (by decide +kernel) rfl (by decide))))

private theorem near352 : Good 2 2426275 7685234718656 63 NB :=
  (chkN_sound [] sk_nil 2 2426275 7685234718656 63 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 2664925 8428967110784 69 NB :=
  (chkN_sound [] sk_nil 2 2664925 8428967110784 69 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 200505775 633783953491744 73 NB :=
  (chkN_sound [] sk_nil 2 200505775 633783953491744 73 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 274009975 864340995051424 85 NB :=
  (chkN_sound [] sk_nil 2 274009975 864340995051424 85 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 315057775 993006698889568 91 NB :=
  (chkN_sound [] sk_nil 2 315057775 993006698889568 91 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 3858175 12147629071424 99 NB :=
  (chkN_sound [] sk_nil 2 3858175 12147629071424 99 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 4096825 12891361463552 105 NB :=
  (chkN_sound [] sk_nil 2 4096825 12891361463552 105 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 455383975 1432552542637216 109 NB :=
  (chkN_sound [] sk_nil 2 455383975 1432552542637216 109 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 507886975 1596917401297504 115 NB :=
  (chkN_sound [] sk_nil 2 507886975 1596917401297504 115 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 4812775 15122558639936 123 NB :=
  (chkN_sound [] sk_nil 2 4812775 15122558639936 123 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 3 39775 123955398688 45 NB :=
  (good_split (chkN_sound [(2, 2426275, 7685234718656, 63), (2, 2664925, 8428967110784, 69), (2, 200505775, 633783953491744, 73), (2, 274009975, 864340995051424, 85), (2, 315057775, 993006698889568, 91), (2, 3858175, 12147629071424, 99), (2, 4096825, 12891361463552, 105), (2, 455383975, 1432552542637216, 109), (2, 507886975, 1596917401297504, 115), (2, 4812775, 15122558639936, 123)] (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 sk_nil)))))))))) 3 39775 123955398688 45 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39775 123955398688 123 NB (by decide +kernel) rfl (by decide)))

private theorem near363 : Good 3 2598325 8065552419176 55 NB :=
  (chkN_sound [] sk_nil 3 2598325 8065552419176 55 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 3 61975 191567434336 69 NB :=
  (chkN_sound [] sk_nil 3 61975 191567434336 69 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 4 925 2817168152 39 NB :=
  (chkN_sound [(3, 1554925, 4853980725896, 43), (3, 39775, 123955398688, 45), (3, 2598325, 8065552419176, 55), (3, 61975, 191567434336, 69)] (sk_cons near351 (sk_cons near362 (sk_cons near363 (sk_cons near364 sk_nil)))) 4 925 2817168152 39 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 121074025 382187113996864 69 NB :=
  (chkN_sound [] sk_nil 2 121074025 382187113996864 69 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 9109465075 28737098733323024 73 NB :=
  (chkN_sound [] sk_nil 2 9109465075 28737098733323024 73 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 131916475 415909506408352 75 NB :=
  (chkN_sound [] sk_nil 2 131916475 415909506408352 75 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 12448939675 39191040380884304 85 NB :=
  (chkN_sound [] sk_nil 2 12448939675 39191040380884304 85 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 175286275 550799076054304 99 NB :=
  (chkN_sound [] sk_nil 2 175286275 550799076054304 99 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 18433972075 57906968169260144 103 NB :=
  (chkN_sound [] sk_nil 2 18433972075 57906968169260144 103 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 186128725 584521468465792 105 NB :=
  (chkN_sound [] sk_nil 2 186128725 584521468465792 105 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 3 1807075 5620398735248 45 NB :=
  (good_split (chkN_sound [(2, 121074025, 382187113996864, 69), (2, 9109465075, 28737098733323024, 73), (2, 131916475, 415909506408352, 75), (2, 12448939675, 39191040380884304, 85), (2, 175286275, 550799076054304, 99), (2, 18433972075, 57906968169260144, 103), (2, 186128725, 584521468465792, 105)] (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 sk_nil))))))) 3 1807075 5620398735248 45 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1807075 5620398735248 105 NB (by decide +kernel) rfl (by decide)))

private theorem near374 : Good 3 2815675 8686070772656 69 NB :=
  (chkN_sound [] sk_nil 3 2815675 8686070772656 69 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 3 211848025 653115880302796 73 NB :=
  (chkN_sound [] sk_nil 3 211848025 653115880302796 73 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 4 42025 127736334892 43 NB :=
  (good_split (chkN_sound [(3, 1807075, 5620398735248, 45), (3, 2815675, 8686070772656, 69), (3, 211848025, 653115880302796, 73)] (sk_cons near373 (sk_cons near374 (sk_cons near375 sk_nil))) 4 42025 127736334892 43 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 42025 127736334892 73 NB (by decide +kernel) rfl (by decide)))

private theorem near377 : Good 3 2374675 7362298285232 49 NB :=
  (chkN_sound [] sk_nil 3 2374675 7362298285232 49 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 3 3019675 9339060695888 55 NB :=
  (chkN_sound [] sk_nil 3 3019675 9339060695888 55 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 4 1075 3261984176 45 NB :=
  (chkN_sound [(3, 2374675, 7362298285232, 49), (3, 3019675, 9339060695888, 55)] (sk_cons near377 (sk_cons near378 sk_nil)) 4 1075 3261984176 45 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 4 55225 167324961028 49 NB :=
  (chkN_sound [] sk_nil 4 55225 167324961028 49 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 4 70225 212251379452 55 NB :=
  (chkN_sound [] sk_nil 4 70225 212251379452 55 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 5 25 74136004 11 NB :=
  (chkN_sound [(4, 7225, 22759753228, 19), (4, 13225, 40997210212, 25), (4, 21025, 64572459484, 31), (4, 925, 2817168152, 39), (4, 42025, 127736334892, 43), (4, 1075, 3261984176, 45), (4, 55225, 167324961028, 49), (4, 70225, 212251379452, 55)] (sk_cons near236 (sk_cons near315 (sk_cons near349 (sk_cons near365 (sk_cons near376 (sk_cons near379 (sk_cons near380 (sk_cons near381 sk_nil)))))))) 5 25 74136004 11 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 3 22151875 70234833546416 69 NB :=
  (chkN_sound [] sk_nil 3 22151875 70234833546416 69 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 3 24135625 76432024741688 75 NB :=
  (good_split (chkN_sound [] sk_nil 3 24135625 76432024741688 75 241 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24135625 76432024741688 241 NB (by decide +kernel) rfl (by decide)))

private theorem near385 : Good 2 5227511875 16600209481735264 165 NB :=
  (chkN_sound [] sk_nil 2 5227511875 16600209481735264 165 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 5804783125 18422183693145232 183 NB :=
  (chkN_sound [] sk_nil 2 5804783125 18422183693145232 183 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 5997206875 19029508430281888 189 NB :=
  (chkN_sound [] sk_nil 2 5997206875 19029508430281888 189 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 3 32070625 101220789522776 99 NB :=
  (good_split (chkN_sound [(2, 5227511875, 16600209481735264, 165), (2, 5804783125, 18422183693145232, 183), (2, 5997206875, 19029508430281888, 189)] (sk_cons near385 (sk_cons near386 (sk_cons near387 sk_nil))) 3 32070625 101220789522776 99 221 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32070625 101220789522776 221 NB (by decide +kernel) rfl (by decide)))

private theorem near389 : Good 2 6163841875 19550072490684736 183 NB :=
  (chkN_sound [] sk_nil 2 6163841875 19550072490684736 183 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 6368168125 20194580374993024 189 NB :=
  (chkN_sound [] sk_nil 2 6368168125 20194580374993024 189 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 6572494375 20839088259301312 195 NB :=
  (chkN_sound [] sk_nil 2 6572494375 20839088259301312 195 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 7185473125 22772611912226176 213 NB :=
  (chkN_sound [] sk_nil 2 7185473125 22772611912226176 213 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 3 34054375 107417980718048 105 NB :=
  (good_split (chkN_sound [(2, 6163841875, 19550072490684736, 183), (2, 6368168125, 20194580374993024, 189), (2, 6572494375, 20839088259301312, 195), (2, 7185473125, 22772611912226176, 213)] (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 sk_nil)))) 3 34054375 107417980718048 105 231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34054375 107417980718048 231 NB (by decide +kernel) rfl (by decide)))

private theorem near394 : Good 2 7721085625 24445853534949616 195 NB :=
  (chkN_sound [] sk_nil 2 7721085625 24445853534949616 195 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 3 40005625 126009554303864 123 NB :=
  (good_split (chkN_sound [(2, 7721085625, 24445853534949616, 195)] (sk_cons near394 sk_nil) 3 40005625 126009554303864 123 217 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40005625 126009554303864 217 NB (by decide +kernel) rfl (by decide)))

private theorem near396 : Good 3 41989375 132206745499136 129 NB :=
  (chkN_sound [] sk_nil 3 41989375 132206745499136 129 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 3 51908125 163192701475496 159 NB :=
  (chkN_sound [] sk_nil 3 51908125 163192701475496 159 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 3 53891875 169389892670768 165 NB :=
  (chkN_sound [] sk_nil 3 53891875 169389892670768 165 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 3 59843125 187981466256584 183 NB :=
  (chkN_sound [] sk_nil 3 59843125 187981466256584 183 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 4 330625 1032865199212 25 NB :=
  (good_split (chkN_sound [(3, 22151875, 70234833546416, 69), (3, 24135625, 76432024741688, 75), (3, 32070625, 101220789522776, 99), (3, 34054375, 107417980718048, 105), (3, 40005625, 126009554303864, 123), (3, 41989375, 132206745499136, 129), (3, 51908125, 163192701475496, 159), (3, 53891875, 169389892670768, 165), (3, 59843125, 187981466256584, 183)] (sk_cons near383 (sk_cons near384 (sk_cons near388 (sk_cons near393 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 sk_nil))))))))) 4 330625 1032865199212 25 193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 330625 1032865199212 193 NB (by decide +kernel) rfl (by decide)))

private theorem near401 : Good 2 5040218125 16033833273762304 225 NB :=
  (chkN_sound [] sk_nil 2 5040218125 16033833273762304 225 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 3 22601875 71579612829296 45 NB :=
  (good_split (chkN_sound [(2, 5040218125, 16033833273762304, 225)] (sk_cons near401 sk_nil) 3 22601875 71579612829296 45 235 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22601875 71579612829296 235 NB (by decide +kernel) rfl (by decide)))

private theorem near403 : Good 2 4841531875 15331051620529216 153 NB :=
  (chkN_sound [] sk_nil 2 4841531875 15331051620529216 153 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 5033910625 15936224710813264 159 NB :=
  (chkN_sound [] sk_nil 2 5033910625 15936224710813264 159 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 5803425625 18356917071949456 183 NB :=
  (chkN_sound [] sk_nil 2 5803425625 18356917071949456 183 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 5995804375 18962090162233504 189 NB :=
  (chkN_sound [] sk_nil 2 5995804375 18962090162233504 189 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 6188183125 19567263252517552 195 NB :=
  (chkN_sound [] sk_nil 2 6188183125 19567263252517552 195 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 3 32063125 100862181714008 63 NB :=
  (good_split (chkN_sound [(2, 4841531875, 15331051620529216, 153), (2, 5033910625, 15936224710813264, 159), (2, 5803425625, 18356917071949456, 183), (2, 5995804375, 18962090162233504, 189), (2, 6188183125, 19567263252517552, 195)] (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 sk_nil))))) 3 32063125 100862181714008 63 205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32063125 100862181714008 205 NB (by decide +kernel) rfl (by decide)))

private theorem near409 : Good 3 38370625 120383894303816 75 NB :=
  (chkN_sound [] sk_nil 3 38370625 120383894303816 75 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 4 525625 1626809382484 31 NB :=
  (chkN_sound [(3, 22601875, 71579612829296, 45), (3, 32063125, 100862181714008, 63), (3, 38370625, 120383894303816, 75)] (sk_cons near402 (sk_cons near408 (sk_cons near409 sk_nil))) 4 525625 1626809382484 31 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 112549375 358846880640512 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 112549375 358846880640512 159 1879 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 112549375 358846880640512 1879 NB (by decide +kernel) rfl (by decide)))

private theorem near412 : Good 2 116850625 372473977373696 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 116850625 372473977373696 165 1885 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 116850625 372473977373696 1885 NB (by decide +kernel) rfl (by decide)))

private theorem near413 : Good 2 129754375 413355267573248 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 129754375 413355267573248 183 1509 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 129754375 413355267573248 1509 NB (by decide +kernel) rfl (by decide)))

private theorem near414 : Good 2 134055625 426982364306432 189 NB :=
  (good_split (chkN_sound [] sk_nil 2 134055625 426982364306432 189 1465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 134055625 426982364306432 1465 NB (by decide +kernel) rfl (by decide)))

private theorem near415 : Good 2 138356875 440609461039616 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 138356875 440609461039616 195 1383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 138356875 440609461039616 1383 NB (by decide +kernel) rfl (by decide)))

private theorem near416 : Good 2 151260625 481490751239168 213 NB :=
  (chkN_sound [] sk_nil 2 151260625 481490751239168 213 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 159863125 508744944705536 225 NB :=
  (chkN_sound [] sk_nil 2 159863125 508744944705536 225 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 172766875 549626234905088 243 NB :=
  (chkN_sound [] sk_nil 2 172766875 549626234905088 243 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 181369375 576880428371456 255 NB :=
  (chkN_sound [] sk_nil 2 181369375 576880428371456 255 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 198574375 631388815304192 279 NB :=
  (chkN_sound [] sk_nil 2 198574375 631388815304192 279 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 224381875 713151395703296 315 NB :=
  (chkN_sound [] sk_nil 2 224381875 713151395703296 315 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 237285625 754032685902848 333 NB :=
  (chkN_sound [] sk_nil 2 237285625 754032685902848 333 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 241586875 767659782636032 339 NB :=
  (chkN_sound [] sk_nil 2 241586875 767659782636032 339 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 3 716875 2271182788864 39 NB :=
  (good_split (chkN_sound [(2, 112549375, 358846880640512, 159), (2, 116850625, 372473977373696, 165), (2, 129754375, 413355267573248, 183), (2, 134055625, 426982364306432, 189), (2, 138356875, 440609461039616, 195), (2, 151260625, 481490751239168, 213), (2, 159863125, 508744944705536, 225), (2, 172766875, 549626234905088, 243), (2, 181369375, 576880428371456, 255), (2, 198574375, 631388815304192, 279)] (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 sk_nil)))))))))) 3 716875 2271182788864 39 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 224381875, 713151395703296, 315), (2, 237285625, 754032685902848, 333), (2, 241586875, 767659782636032, 339)] (sk_cons near421 (sk_cons near422 (sk_cons near423 sk_nil))) 3 716875 2271182788864 279 363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 716875 2271182788864 363 NB (by decide +kernel) rfl (by decide))))

private theorem near425 : Good 2 7262970625 23067566834937856 225 NB :=
  (chkN_sound [] sk_nil 2 7262970625 23067566834937856 225 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 7849219375 24921210598459648 243 NB :=
  (chkN_sound [] sk_nil 2 7849219375 24921210598459648 243 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 8240051875 26156973107474176 255 NB :=
  (chkN_sound [] sk_nil 2 8240051875 26156973107474176 255 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 3 32569375 102980209084544 43 NB :=
  (chkN_sound [(2, 7262970625, 23067566834937856, 225), (2, 7849219375, 24921210598459648, 243), (2, 8240051875, 26156973107474176, 255)] (sk_cons near425 (sk_cons near426 (sk_cons near427 sk_nil))) 3 32569375 102980209084544 43 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 85811875 273498222153728 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 85811875 273498222153728 105 1825 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 85811875 273498222153728 1825 NB (by decide +kernel) rfl (by decide)))

private theorem near430 : Good 2 105806875 336613196496896 129 NB :=
  (chkN_sound [] sk_nil 2 105806875 336613196496896 129 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 130800625 415506914425856 159 NB :=
  (chkN_sound [] sk_nil 2 130800625 415506914425856 159 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 135799375 431285658011648 165 NB :=
  (chkN_sound [] sk_nil 2 135799375 431285658011648 165 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 150795625 478621888769024 183 NB :=
  (chkN_sound [] sk_nil 2 150795625 478621888769024 183 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 155794375 494400632354816 189 NB :=
  (chkN_sound [] sk_nil 2 155794375 494400632354816 189 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 160793125 510179375940608 195 NB :=
  (chkN_sound [] sk_nil 2 160793125 510179375940608 195 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 3 833125 2629790597632 45 NB :=
  (good_split (chkN_sound [(2, 85811875, 273498222153728, 105), (2, 105806875, 336613196496896, 129), (2, 130800625, 415506914425856, 159), (2, 135799375, 431285658011648, 165), (2, 150795625, 478621888769024, 183), (2, 155794375, 494400632354816, 189), (2, 160793125, 510179375940608, 195)] (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 sk_nil))))))) 3 833125 2629790597632 45 219 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 833125 2629790597632 219 NB (by decide +kernel) rfl (by decide)))

private theorem near437 : Good 2 6719501875 21313616042253568 159 NB :=
  (chkN_sound [] sk_nil 2 6719501875 21313616042253568 159 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 6976298125 22122993866642944 165 NB :=
  (chkN_sound [] sk_nil 2 6976298125 22122993866642944 165 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 3 42799375 134896304064896 49 NB :=
  (good_split (chkN_sound [(2, 6719501875, 21313616042253568, 159), (2, 6976298125, 22122993866642944, 165)] (sk_cons near437 (sk_cons near438 sk_nil)) 3 42799375 134896304064896 49 193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 42799375 134896304064896 193 NB (by decide +kernel) rfl (by decide)))

private theorem near440 : Good 2 8218080625 26009585298070528 153 NB :=
  (chkN_sound [] sk_nil 2 8218080625 26009585298070528 153 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 8544626875 27036279454573312 159 NB :=
  (chkN_sound [] sk_nil 2 8544626875 27036279454573312 159 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 8871173125 28062973611076096 165 NB :=
  (chkN_sound [] sk_nil 2 8871173125 28062973611076096 165 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 9850811875 31143056080584448 183 NB :=
  (chkN_sound [] sk_nil 2 9850811875 31143056080584448 183 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 10177358125 32169750237087232 189 NB :=
  (chkN_sound [] sk_nil 2 10177358125 32169750237087232 189 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 10503904375 33196444393590016 195 NB :=
  (chkN_sound [] sk_nil 2 10503904375 33196444393590016 195 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 3 54424375 171115692750464 55 NB :=
  (chkN_sound [(2, 8218080625, 26009585298070528, 153), (2, 8544626875, 27036279454573312, 159), (2, 8871173125, 28062973611076096, 165), (2, 9850811875, 31143056080584448, 183), (2, 10177358125, 32169750237087232, 189), (2, 10503904375, 33196444393590016, 195)] (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 sk_nil)))))) 3 54424375 171115692750464 55 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 8565435625 27089712018079744 129 NB :=
  (chkN_sound [] sk_nil 2 8565435625 27089712018079744 129 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 10184100625 32169033021469696 153 NB :=
  (chkN_sound [] sk_nil 2 10184100625 32169033021469696 153 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 10993433125 34708693523164672 165 NB :=
  (chkN_sound [] sk_nil 2 10993433125 34708693523164672 165 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 3 67444375 211638375141248 61 NB :=
  (good_split (chkN_sound [(2, 8565435625, 27089712018079744, 129), (2, 10184100625, 32169033021469696, 153), (2, 10993433125, 34708693523164672, 165)] (sk_cons near447 (sk_cons near448 (sk_cons near449 sk_nil))) 3 67444375 211638375141248 61 181 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 67444375 211638375141248 181 NB (by decide +kernel) rfl (by decide)))

private theorem near451 : Good 2 133706875 422679070601216 105 NB :=
  (chkN_sound [] sk_nil 2 133706875 422679070601216 105 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 14862233125 46970211720560128 109 NB :=
  (chkN_sound [] sk_nil 2 14862233125 46970211720560128 109 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 16575758125 52359369870725632 115 NB :=
  (chkN_sound [] sk_nil 2 16575758125 52359369870725632 115 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 157073125 495835063589888 123 NB :=
  (chkN_sound [] sk_nil 2 157073125 495835063589888 123 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 164861875 520220394586112 129 NB :=
  (chkN_sound [] sk_nil 2 164861875 520220394586112 129 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 3 1298125 4064221832704 69 NB :=
  (good_split (chkN_sound [(2, 133706875, 422679070601216, 105), (2, 14862233125, 46970211720560128, 109), (2, 16575758125, 52359369870725632, 115), (2, 157073125, 495835063589888, 123), (2, 164861875, 520220394586112, 129)] (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 (sk_cons near455 sk_nil))))) 3 1298125 4064221832704 69 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1298125 4064221832704 137 NB (by decide +kernel) rfl (by decide)))

private theorem near457 : Good 3 1414375 4422829641472 75 NB :=
  (good_split (chkN_sound [] sk_nil 3 1414375 4422829641472 75 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1414375 4422829641472 123 NB (by decide +kernel) rfl (by decide)))

private theorem near458 : Good 4 19375 59767968128 33 NB :=
  (chkN_sound [(3, 716875, 2271182788864, 39), (3, 32569375, 102980209084544, 43), (3, 833125, 2629790597632, 45), (3, 42799375, 134896304064896, 49), (3, 54424375, 171115692750464, 55), (3, 67444375, 211638375141248, 61), (3, 1298125, 4064221832704, 69), (3, 1414375, 4422829641472, 75)] (sk_cons near424 (sk_cons near428 (sk_cons near436 (sk_cons near439 (sk_cons near446 (sk_cons near450 (sk_cons near456 (sk_cons near457 sk_nil)))))))) 4 19375 59767968128 33 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 3 38873125 122288998287896 43 NB :=
  (good_split (chkN_sound [] sk_nil 3 38873125 122288998287896 43 151 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38873125 122288998287896 151 NB (by decide +kernel) rfl (by decide)))

private theorem near460 : Good 2 66623125 212355590758784 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 66623125 212355590758784 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 66623125 212355590758784 1789 3063 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 66623125 212355590758784 3063 NB (by decide +kernel) rfl (by decide))))

private theorem near461 : Good 2 11384599375 36091081799989216 109 NB :=
  (chkN_sound [] sk_nil 2 11384599375 36091081799989216 109 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 12697174375 40232015819785504 115 NB :=
  (chkN_sound [] sk_nil 2 12697174375 40232015819785504 115 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 126285625 399728170840064 129 NB :=
  (chkN_sound [] sk_nil 2 126285625 399728170840064 129 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 17064469375 54003900455759584 133 NB :=
  (chkN_sound [] sk_nil 2 17064469375 54003900455759584 133 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 22076119375 69799408956611488 151 NB :=
  (chkN_sound [] sk_nil 2 22076119375 69799408956611488 151 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 150150625 474677202872576 153 NB :=
  (chkN_sound [] sk_nil 2 150150625 474677202872576 153 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 156116875 493414460880704 159 NB :=
  (chkN_sound [] sk_nil 2 156116875 493414460880704 159 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 162083125 512151718888832 165 NB :=
  (chkN_sound [] sk_nil 2 162083125 512151718888832 165 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 3 994375 3122876334688 45 NB :=
  (good_split (chkN_sound [(2, 66623125, 212355590758784, 69), (2, 11384599375, 36091081799989216, 109), (2, 12697174375, 40232015819785504, 115), (2, 126285625, 399728170840064, 129), (2, 17064469375, 54003900455759584, 133), (2, 22076119375, 69799408956611488, 151), (2, 150150625, 474677202872576, 153), (2, 156116875, 493414460880704, 159), (2, 162083125, 512151718888832, 165)] (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 sk_nil))))))))) 3 994375 3122876334688 45 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 994375 3122876334688 165 NB (by decide +kernel) rfl (by decide)))

private theorem near470 : Good 3 64958125 203199885141176 55 NB :=
  (chkN_sound [] sk_nil 3 64958125 203199885141176 55 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 3 80498125 251320570480232 61 NB :=
  (chkN_sound [] sk_nil 3 80498125 251320570480232 61 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 3 1410625 4400416653424 63 NB :=
  (chkN_sound [] sk_nil 3 1410625 4400416653424 63 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 3 1549375 4826263426336 69 NB :=
  (chkN_sound [] sk_nil 3 1549375 4826263426336 69 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 4 23125 70974462152 39 NB :=
  (chkN_sound [(3, 38873125, 122288998287896, 43), (3, 994375, 3122876334688, 45), (3, 64958125, 203199885141176, 55), (3, 80498125, 251320570480232, 61), (3, 1410625, 4400416653424, 63), (3, 1549375, 4826263426336, 69)] (sk_cons near459 (sk_cons near469 (sk_cons near470 (sk_cons near471 (sk_cons near472 (sk_cons near473 sk_nil)))))) 4 23125 70974462152 39 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 4382156875 13876583174142304 99 NB :=
  (chkN_sound [] sk_nil 2 4382156875 13876583174142304 99 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 3 45176875 141597787491248 45 NB :=
  (good_split (chkN_sound [(2, 4382156875, 13876583174142304, 99)] (sk_cons near475 sk_nil) 3 45176875 141597787491248 45 121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 45176875 141597787491248 121 NB (by decide +kernel) rfl (by decide)))

private theorem near477 : Good 4 1050625 3218131533892 43 NB :=
  (chkN_sound [(3, 45176875, 141597787491248, 45)] (sk_cons near476 sk_nil) 4 1050625 3218131533892 43 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 3 59366875 185482418089232 49 NB :=
  (chkN_sound [] sk_nil 3 59366875 185482418089232 49 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 3 75491875 235284077531888 55 NB :=
  (chkN_sound [] sk_nil 3 75491875 235284077531888 55 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 3 1639375 5095219282912 63 NB :=
  (chkN_sound [] sk_nil 3 1639375 5095219282912 63 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 4 26875 82180956176 45 NB :=
  (chkN_sound [(3, 59366875, 185482418089232, 49), (3, 75491875, 235284077531888, 55), (3, 1639375, 5095219282912, 63)] (sk_cons near478 (sk_cons near479 (sk_cons near480 sk_nil))) 4 26875 82180956176 45 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 5 625 1867749004 11 NB :=
  (chkN_sound [(4, 330625, 1032865199212, 25), (4, 525625, 1626809382484, 31), (4, 19375, 59767968128, 33), (4, 23125, 70974462152, 39), (4, 1050625, 3218131533892, 43), (4, 26875, 82180956176, 45)] (sk_cons near400 (sk_cons near410 (sk_cons near458 (sk_cons near474 (sk_cons near477 (sk_cons near481 sk_nil)))))) 5 625 1867749004 11 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 4319171875 13744878353305088 243 NB :=
  (chkN_sound [] sk_nil 2 4319171875 13744878353305088 243 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 4534234375 14426442569171456 255 NB :=
  (chkN_sound [] sk_nil 2 4534234375 14426442569171456 255 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 4856828125 15448788892971008 273 NB :=
  (chkN_sound [] sk_nil 2 4856828125 15448788892971008 273 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 3 17921875 56797017988864 39 NB :=
  (good_split (chkN_sound [(2, 4319171875, 13744878353305088, 243), (2, 4534234375, 14426442569171456, 255), (2, 4856828125, 15448788892971008, 273)] (sk_cons near483 (sk_cons near484 (sk_cons near485 sk_nil))) 3 17921875 56797017988864 39 279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17921875 56797017988864 279 NB (by decide +kernel) rfl (by decide)))

private theorem near487 : Good 2 3270015625 10390864975225856 159 NB :=
  (chkN_sound [] sk_nil 2 3270015625 10390864975225856 159 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 3394984375 10785454784411648 165 NB :=
  (chkN_sound [] sk_nil 2 3394984375 10785454784411648 165 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 4644671875 14731352876269568 225 NB :=
  (chkN_sound [] sk_nil 2 4644671875 14731352876269568 225 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 5019578125 15915122303826944 243 NB :=
  (chkN_sound [] sk_nil 2 5019578125 15915122303826944 243 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 5644421875 17888071349755904 273 NB :=
  (chkN_sound [] sk_nil 2 5644421875 17888071349755904 273 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 3 20828125 65764968197632 45 NB :=
  (good_split (chkN_sound [(2, 3270015625, 10390864975225856, 159), (2, 3394984375, 10785454784411648, 165)] (sk_cons near487 (sk_cons near488 sk_nil)) 3 20828125 65764968197632 45 181 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4644671875, 14731352876269568, 225), (2, 5019578125, 15915122303826944, 243), (2, 5644421875, 17888071349755904, 273)] (sk_cons near489 (sk_cons near490 (sk_cons near491 sk_nil))) 3 20828125 65764968197632 181 273 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20828125 65764968197632 273 NB (by decide +kernel) rfl (by decide))))

private theorem near493 : Good 3 32453125 101636769032704 69 NB :=
  (chkN_sound [] sk_nil 3 32453125 101636769032704 69 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 4 484375 1494658368128 33 NB :=
  (chkN_sound [(3, 17921875, 56797017988864, 39), (3, 20828125, 65764968197632, 45), (3, 32453125, 101636769032704, 69)] (sk_cons near486 (sk_cons near492 (sk_cons near493 sk_nil))) 4 484375 1494658368128 33 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 3007984375 9527699767631936 123 NB :=
  (chkN_sound [] sk_nil 2 3007984375 9527699767631936 123 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 3157140625 9996275166040064 129 NB :=
  (chkN_sound [] sk_nil 2 3157140625 9996275166040064 129 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 3753765625 11870576759672576 153 NB :=
  (chkN_sound [] sk_nil 2 3753765625 11870576759672576 153 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 3902921875 12339152158080704 159 NB :=
  (chkN_sound [] sk_nil 2 3902921875 12339152158080704 159 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 4052078125 12807727556488832 165 NB :=
  (chkN_sound [] sk_nil 2 4052078125 12807727556488832 165 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 4499546875 14213453751713216 183 NB :=
  (chkN_sound [] sk_nil 2 4499546875 14213453751713216 183 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 4648703125 14682029150121344 189 NB :=
  (chkN_sound [] sk_nil 2 4648703125 14682029150121344 189 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 3 24859375 78095899734688 45 NB :=
  (good_split (chkN_sound [(2, 3007984375, 9527699767631936, 123), (2, 3157140625, 9996275166040064, 129), (2, 3753765625, 11870576759672576, 153), (2, 3902921875, 12339152158080704, 159), (2, 4052078125, 12807727556488832, 165), (2, 4499546875, 14213453751713216, 183), (2, 4648703125, 14682029150121344, 189)] (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 sk_nil))))))) 3 24859375 78095899734688 45 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24859375 78095899734688 199 NB (by decide +kernel) rfl (by decide)))

private theorem near503 : Good 4 578125 1774906812152 39 NB :=
  (chkN_sound [(3, 24859375, 78095899734688, 45)] (sk_cons near502 sk_nil) 4 578125 1774906812152 39 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 4 671875 2055155256176 45 NB :=
  (chkN_sound [] sk_nil 4 671875 2055155256176 45 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 5 15625 46708074004 11 NB :=
  (chkN_sound [(4, 484375, 1494658368128, 33), (4, 578125, 1774906812152, 39), (4, 671875, 2055155256176, 45)] (sk_cons near494 (sk_cons near503 (sk_cons near504 sk_nil))) 5 15625 46708074004 11 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 5 390625 1167716199004 11 NB :=
  (chkN_sound [] sk_nil 5 390625 1167716199004 11 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 5 9765625 29192919324004 11 NB :=
  (chkN_sound [] sk_nil 5 9765625 29192919324004 11 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 5 244140625 729822997449004 11 NB :=
  (chkN_sound [] sk_nil 5 244140625 729822997449004 11 NB (by decide +kernel) rfl (by decide))
private lemma checked {a : ℕ} (ha : 1 ≤ a)
    (h : 3^13*5^a*(11*13*17*19*21) < 10^21) :
    Good 5 (5^a) (sigmaPE 3 13 * sigmaPE 5 a) 11 NB := by
  have ha' : a ≤ 12 := by
    by_contra! hn
    have h0 : 3^13*5^13*(11*13*17*19*21) ≤ 3^13*5^a*(11*13*17*19*21) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 5) hn))
    omega
  interval_cases a
  · exact good_of_okB (by decide +kernel)
  · exact near382
  · exact good_of_okB (by decide +kernel)
  · exact near482
  · exact good_of_okB (by decide +kernel)
  · exact near505
  · exact good_of_okB (by decide +kernel)
  · exact near506
  · exact good_of_okB (by decide +kernel)
  · exact near507
  · exact good_of_okB (by decide +kernel)
  · exact near508

private def Cov (N : ℕ) : Prop :=
  ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 108 ≤ t → t < 108 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 216 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 108 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 108 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 108 ≤ x := by
        have h0 : p * 108 = 108 * p := Nat.mul_comm p 108
        have : p * 108 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 108 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 216) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 108 ≤ t → t < 108 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 216 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma no_prod {p m n : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hn : ¬ p ∣ n) : ¬ p ∣ m * n :=
  fun h => (hp.dvd_mul.mp h).elim hm hn

private def rootChk (m s : ℕ) (l : List ℕ) : Bool :=
  nodupBool l && l.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 108 && Nat.ble (s - m - 108) iv.2)

private lemma root_ok {m s : ℕ} (hm : 0 < m) (hs : ∑ d ∈ m.divisors, d = s)
    (l : List ℕ) (h : rootChk m s l = true) : Cov m := by
  simp only [rootChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  have hv := validIvs_subsetSumIvs l (nodup_of_nodupBool h1)
  have hsub : l.toFinset ⊆ m.properDivisors := by
    intro d hd
    have h := List.all_eq_true.mp h2 d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1,h.2⟩
  intro t ht hu
  have := propsum hm
  obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T,hT,he⟩ := hv iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, he⟩

private lemma repeat_three {m : ℕ} (h5 : 5 ∣ m) (h35 : 35 ≤ m) (hnd : ¬ 3 ∣ m)
    (h0 : Cov (m * 3 ^ 4)) :
    ∀ e, 4 ≤ e → Cov (m * 3 ^ e)
  | 0, he => by omega
  | k+1, he => by
    by_cases hk : k+1 = 4
    · rw [hk]; exact h0
    have ih := repeat_three h5 h35 hnd h0 k (by omega)
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hnd (dvd_zero _))
    have hmp : 0 < m * 3 ^ k := by positivity
    have hmp' : 0 < m * 3 ^ (k+1) := by positivity
    have hdiv : m * 3 ^ k ∣ m * 3 ^ (k+1) := ⟨3, by rw [pow_succ, mul_assoc]⟩
    have hbig : m * 81 ≤ m * 3 ^ k :=
      Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ k))
    have h3 : 3 ∣ m * 3 ^ k := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hprop := three_le_prop h3 hmp
    refine cov_lift (by decide) hnd hm 5 ih ?_ ?_ ?_
    · intro c hc
      interval_cases c
      · exact ⟨∅, Finset.empty_subset _, by decide⟩
      · exact ⟨{1}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩), by decide⟩
      · exact ⟨{5}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨h5,hm.ne'⟩), by decide⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono hdiv hmp'.ne'), hs⟩
    · have hh := propsum_mono (dvd_mul_right m (3 ^ k)) hmp.ne'
      have := propsum hm
      omega

private def Res (p n : ℕ) : Prop := ∀ c, c < p → ∃ R : Finset ℕ,
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ 240 ∧ (∑ d ∈ R, d) % p = c

private lemma repeat_prime {m p n : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) (hhi : p ≤ 79)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hd : n ∣ m) (hres : Res p n)
    (h3 : 3 ∣ m) (h6 : 100000 ≤ m * p) (hc : Cov (m * p)) :
    ∀ k, 1 ≤ k → Cov (m * p ^ k)
  | 0, hk => by omega
  | 1, _ => by simpa using hc
  | k + 2, _ => by
    have ih := repeat_prime hp hlo hhi hm hnd hd hres h3 h6 hc (k+1) (by omega)
    have hM : 0 < m * p ^ (k + 1) := by positivity
    have hprop := three_le_prop (dvd_mul_of_dvd_left h3 (p ^ (k + 1))) hM
    have hbig := h6.trans (Nat.mul_le_mul_left m (Nat.le_self_pow (by omega : k + 1 ≠ 0) p))
    refine cov_lift hp hnd hm 240 ih ?_ ?_ ?_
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

private def hit (ivs : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  ivs.any (fun iv => Nat.ble iv.1 t && Nat.ble t iv.2)

private lemma hit_ok {l : List ℕ} (hl : nodupBool l = true) {t : ℕ}
    (h : hit (subsetSumIvs l) t = true) : ∃ R ⊆ l.toFinset, ∑ d ∈ R, d = t := by
  obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  exact validIvs_subsetSumIvs l (nodup_of_nodupBool hl) iv hiv t hc.1 hc.2

private def resChk (p : ℕ) (l : List ℕ) : Bool :=
  let ivs := subsetSumIvs l
  (List.range p).all (fun c => (List.range 3).any (fun j => hit ivs (c + p * j)))

private lemma res_ok {p m : ℕ} (hp : p ≤ 79) (l : List ℕ) (hn : nodupBool l = true)
    (hd : ∀ d ∈ l, d ∣ m) (h : resChk p l = true) : Res p m := by
  intro c hc
  have h0 := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  obtain ⟨j,hj,ht⟩ := List.any_eq_true.mp h0
  obtain ⟨R,hR,hs⟩ := hit_ok hn ht
  refine ⟨R, fun d h => hd d (List.mem_toFinset.mp (hR h)),?_,?_⟩
  · have hj2 : j ≤ 2 := Nat.le_of_lt_succ (List.mem_range.mp hj)
    have hb := Nat.mul_le_mul hp hj2
    omega
  · rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

private def baseL : List ℕ := [405,135,81,45,27,15,9,5,3,1]

private lemma small_five {n t : ℕ} (hd : 405 ∣ n) (hb : 405 < n) (ht : t < 108) (hD : t ∉ Ds) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  have chk : ∀ j : Fin 108, j.val ∉ Ds → hit (subsetSumIvs baseL) j.val = true := by decide +kernel
  obtain ⟨T,hT,h⟩ := hit_ok (l := baseL) (by decide) (t := t) (chk ⟨t,ht⟩ hD)
  refine ⟨T, ?_, h⟩
  intro d h'
  have hdiv : ∀ d ∈ baseL, d ∣ 405 := by decide
  have hd' := hdiv d (List.mem_toFinset.mp (hT h'))
  exact Nat.mem_properDivisors.mpr ⟨hd'.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by decide) hd') hb⟩

private lemma approximate (j : ℕ) (h : j ≤ 110) :
    ∃ U ⊆ (405 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 1 := by
  have cert : ∀ i : Fin 111, (subsetSumIvs baseL.tail).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 1)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 1)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL.tail (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL.tail, 405 % d = 0 ∧ d < 405 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 405 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 2*q + 432 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 108 ≤ t) (ht' : t < 108*q + (108 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 108) / q
  have hj : j ≤ 110 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 108 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 108 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 108) q
    have hm := Nat.mod_lt (t - 108) hp.pos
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hd : 405 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 2 * q + 432 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hd hM hcov hbig k
    refine cov_lift hq hnd hM (108 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 108 < q * (108 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 108 q
        have := Nat.mod_lt 108 hq.pos
        omega
      have hhi := Nat.mul_div_le 108 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (108 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 405).trans hd) hM
      have aux : 2 * q * q + 432 * q + 4 * (∑ d ∈ M.properDivisors, d) ≤
          q * (∑ d ∈ M.properDivisors, d) + 4 * (2 * q + 432) := by
        obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 4 ≤ q by omega)
        nlinarith [Nat.mul_le_mul_left x hbig]
      nlinarith [Nat.mul_le_mul_left q h1]

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma root_test {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h79 : p ≤ 79)
    (l : List ℕ) (hr : rootChk (405*p) (726*(1+p)) l = true) (hs : resChk p baseL = true) :
    Cov (5 * p * 3 ^ 4) ∧ Res p 405 := by
  have hh : ∑ d ∈ (405*p).divisors, d = 726*(1+p) := by
    rw [show 405*p = 3 ^ 4 * 5 ^ 1 * p ^ 1 by ring,
      sig_mul_pow hp (no_prod hp (not_dvd_pow hp (by decide) (by omega)) (not_dvd_pow hp (by decide) (by omega))),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rw [sigmaPE_succ_eq p 0]
    change 726 * (1 + p * 1) = _
    rw [mul_one]
  rw [show 5 * p * 3 ^ 4 = 405*p by ring]
  exact ⟨root_ok (by omega) hh l hr, res_ok h79 baseL (by decide) (by decide) hs⟩

private lemma root_cases {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h79 : p ≤ 79) :
    Cov (5 * p * 3 ^ 4) ∧ Res p 405 := by
  have wh : ∀ p ∈ Finset.Icc 7 79, Nat.Prime p → p ∈ ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79] : List ℕ) := by decide +kernel
  have h := wh p (Finset.mem_Icc.mpr ⟨h7,h79⟩) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact root_test hp h7 h79 [945, 567, 405, 315, 189, 135, 105, 81, 63, 45, 35, 27, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [1485, 891, 495, 405, 297, 165, 135, 99, 81, 55, 45, 33, 27, 15, 11, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [1755, 1053, 585, 405, 351, 195, 135, 117, 81, 65, 45, 39, 27, 15, 13, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [2295, 1377, 765, 459, 405, 255, 153, 135, 85, 81, 51, 45, 27, 17, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [2565, 1539, 855, 513, 405, 285, 171, 135, 95, 81, 57, 45, 27, 19, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [3105, 1863, 1035, 621, 405, 345, 207, 135, 115, 81, 69, 45, 27, 23, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [3915, 2349, 1305, 783, 435, 405, 261, 145, 135, 87, 81, 45, 29, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [4185, 2511, 1395, 837, 465, 405, 279, 155, 135, 93, 81, 45, 31, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [4995, 2997, 1665, 999, 555, 405, 333, 185, 135, 111, 81, 45, 37, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [5535, 3321, 1845, 1107, 615, 405, 369, 205, 135, 123, 81, 45, 41, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [5805, 3483, 1935, 1161, 645, 405, 387, 215, 135, 129, 81, 45, 43, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [6345, 3807, 2115, 1269, 705, 423, 405, 235, 141, 135, 81, 47, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [7155, 4293, 2385, 1431, 795, 477, 405, 265, 159, 135, 81, 53, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [7965, 4779, 2655, 1593, 885, 531, 405, 295, 177, 135, 81, 59, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [8235, 4941, 2745, 1647, 915, 549, 405, 305, 183, 135, 81, 61, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [9045, 5427, 3015, 1809, 1005, 603, 405, 335, 201, 135, 81, 67, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [9585, 5751, 3195, 1917, 1065, 639, 405, 355, 213, 135, 81, 71, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [9855, 5913, 3285, 1971, 1095, 657, 405, 365, 219, 135, 81, 73, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [10665, 6399, 3555, 2133, 1185, 711, 405, 395, 237, 135, 81, 79, 45, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)

private lemma initial {e a p b : ℕ} (hp : p.Prime) (h7 : 11 ≤ p) (h79 : p ≤ 79)
    (he : 13 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Cov (3 ^ e * 5 ^ a * p ^ b) ∧ 87687765 ≤ 3 ^ e * 5 ^ a * p ^ b ∧ 405 ∣ 3 ^ e * 5 ^ a * p ^ b := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have n3p : ¬ 3 ∣ p := fun h => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq h3 hp).mp h)
  have n5p : ¬ 5 ∣ p := fun h => (by omega : 5 ≠ p) ((Nat.prime_dvd_prime_iff_eq h5 hp).mp h)
  have hp0 := hp.pos
  have he0 : 1594323 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide : 0 < 3) he
  have ha0 := pow_ge_self (q := 5) (by decide) ha
  have hb0 := pow_ge_self hp.pos hb
  have h81 : 81 ∣ 3 ^ e := pow_dvd_pow 3 (by omega : 4 ≤ e)
  have h405 : 405 ∣ 3 ^ e * 5 ^ a := Nat.mul_dvd_mul h81 (dvd_pow_self 5 (by omega : a ≠ 0))
  obtain ⟨hraw,hres⟩ := root_cases hp (by omega) h79
  have c3 := repeat_three (dvd_mul_right 5 p) (by omega) (no_prod h3 (by decide) n3p) hraw e (by omega)
  rw [show 5 * p * 3 ^ e = 3 ^ e * p * 5 by ring] at c3
  have rp : Res 5 81 := res_ok (by decide) [81,27,9,3,1] (by decide) (by decide) (by decide +kernel)
  have c5 := repeat_prime h5 le_rfl (by decide) (by positivity) (no_prod h5 (not_dvd_pow h5 h3 (by decide)) n5p)
    (dvd_mul_of_dvd_left h81 p) rp (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : e ≠ 0)) p)
    (by have := Nat.mul_le_mul he0 h7; omega) c3 a ha
  rw [show 3 ^ e * p * 5 ^ a = 3 ^ e * 5 ^ a * p by ring] at c5
  have hm := Nat.mul_le_mul he0 ha0
  have hm' := Nat.mul_le_mul hm h7
  exact ⟨repeat_prime hp (by omega) h79 (by positivity) (no_prod hp (not_dvd_pow hp h3 (by omega))
    (not_dvd_pow hp h5 (by omega))) h405 hres ((by decide : 3 ∣ 405).trans h405) (by omega) c5 b hb,
    le_trans (by omega) (Nat.mul_le_mul_left _ hb0), dvd_mul_of_dvd_left h405 _⟩

private lemma advance {M q a : ℕ} (hM : Cov M) (hm : 87687765 ≤ M) (hd : 405 ∣ M)
    (hq : q.Prime) (h9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hq1 : M * q < 10^21)
    (hbound : M * q * q < 10^21 ∨ 90000000000 ≤ M) : Cov (M * q ^ a) := by
  have pos : 0 < M := by omega
  have hs := three_le_prop ((by decide : 3 ∣ 405).trans hd) pos
  apply cov_qlift hq h9 hnd hd pos hM _ a
  rcases hbound with hi|hi
  · have hq2 : q < 4000000 := by
      by_contra! hq2
      have := Nat.mul_le_mul (Nat.mul_le_mul hm hq2) hq2
      omega
    omega
  · have := Nat.mul_le_mul_right q hi
    omega

private lemma sig_all { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 7 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z) :
    ∑ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d =
      sigmaPE 3 e * sigmaPE 5 a * sigmaPE p b * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k := by
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  have s0 := sum_divisors_prime_pow_eq_sigmaPE h3 e
  have s1 := congrArg (· * sigmaPE 5 a) s0
  rw [← sig_mul_pow h5 (not_dvd_pow h5 h3 (by omega))] at s1
  have s2 := congrArg (· * sigmaPE p b) s1
  rw [← sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h5 (by omega)))] at s2
  have s3 := congrArg (· * sigmaPE r c) s2
  rw [← sig_mul_pow hr (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))] at s3
  have s4 := congrArg (· * sigmaPE x i) s3
  rw [← sig_mul_pow hx (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))] at s4
  have s5 := congrArg (· * sigmaPE y j) s4
  rw [← sig_mul_pow hy (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))] at s5
  have s6 := congrArg (· * sigmaPE z k) s5
  rw [← sig_mul_pow hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))] at s6
  exact s6

private lemma ratio { e a p b r c x i y j z k P R X Y Z : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 7 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (hp2 : 2 ≤ P) (hr2 : 2 ≤ R) (hx2 : 2 ≤ X) (hy2 : 2 ≤ Y) (hz2 : 2 ≤ Z)
    (hp3 : P ≤ p) (hr3 : R ≤ r) (hx3 : X ≤ x) (hy3 : Y ≤ y) (hz3 : Z ≤ z)
    (hW : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird)
    (hcoef : 3 * (5 * P * R * X * Y * Z) ≤
      4 * (4 * (P-1) * (R-1) * (X-1) * (Y-1) * (Z-1))) : False := by
  have s6 := sig_all (e := e) (a := a) (b := b) (c := c) (i := i) (j := j) (k := k) hp hr hx hy hz hp1 hpr hrx hxy hyz
  have b0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) le_rfl a).le
  have b1 := (sigmaPE_mul_sub_lt_of_le hp2 hp3 b).le
  have b2 := (sigmaPE_mul_sub_lt_of_le hr2 hr3 c).le
  have b3 := (sigmaPE_mul_sub_lt_of_le hx2 hx3 i).le
  have b4 := (sigmaPE_mul_sub_lt_of_le hy2 hy3 j).le
  have b5 := (sigmaPE_mul_sub_lt_of_le hz2 hz3 k).le
  have hv := Nat.mul_le_mul_left (sigmaPE 3 e)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4) b5)
  let d := 4 * (P-1) * (R-1) * (X-1) * (Y-1) * (Z-1)
  have h3e : sigmaPE 3 e * 2 ≤ 3 ^ e * 3 :=
    (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 3) le_rfl e).le
  have hm : sigmaPE 3 e * (5 * P * R * X * Y * Z) ≤ 2 * 3 ^ e * d := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc _ = sigmaPE 3 e * 2 * (5 * P * R * X * Y * Z) := by ring
      _ ≤ 3 ^ e * 3 * (5 * P * R * X * Y * Z) := Nat.mul_le_mul_right _ h3e
      _ = 3 ^ e * (3 * (5 * P * R * X * Y * Z)) := by ring
      _ ≤ 3 ^ e * (4 * d) := Nat.mul_le_mul_left _ hcoef
      _ = _ := by ring
  have hle : (sigmaPE 3 e * sigmaPE 5 a * sigmaPE p b * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k) * d ≤ 2 * (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) * d := by
    calc _ = sigmaPE 3 e * ((sigmaPE 5 a * (5-1)) * (sigmaPE p b * (P-1)) * (sigmaPE r c * (R-1)) *
          (sigmaPE x i * (X-1)) * (sigmaPE y j * (Y-1)) * (sigmaPE z k * (Z-1))) := by unfold d; norm_num; ring
      _ ≤ _ := hv
      _ = sigmaPE 3 e * (5 * P * R * X * Y * Z) * (5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) := by ring
      _ ≤ 2 * 3 ^ e * d * (5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) := Nat.mul_le_mul_right _ hm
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
  have hs := propsum (N := 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) (by
    have := hp.pos; have := hr.pos; have := hx.pos; have := hy.pos; have := hz.pos; positivity)
  rw [s6] at hs
  omega

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

set_option maxHeartbeats 1500000 in
private lemma exclude { e a p b r c x i y j z k t : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp11 : 11 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 13) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k < 10^21) (hp79 : p ≤ 79)
    (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hgap : (∑ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d) = 2 * (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) + t)
    (hD : t ∈ Ds) : False := by
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  have s0 := sum_divisors_prime_pow_eq_sigmaPE h3 e
  have s1 := congrArg (· * sigmaPE 5 a) s0
  rw [← sig_mul_pow h5 (not_dvd_pow h5 h3 (by omega))] at s1
  have s2 := congrArg (· * sigmaPE p b) s1
  rw [← sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h5 (by omega)))] at s2
  have s3 := congrArg (· * sigmaPE r c) s2
  rw [← sig_mul_pow hr (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))] at s3
  have s4 := congrArg (· * sigmaPE x i) s3
  rw [← sig_mul_pow hx (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))] at s4
  have s5 := congrArg (· * sigmaPE y j) s4
  rw [← sig_mul_pow hy (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))] at s5
  have s6 := congrArg (· * sigmaPE z k) s5
  rw [← sig_mul_pow hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))] at s6
  have hx17 : 17 ≤ x := by
    by_contra! h
    have hh : x = 15 ∨ x = 16 := by omega
    rcases hh with rfl|rfl
    · exact (by decide : ¬ Nat.Prime 15) hx
    · exact (by decide : ¬ Nat.Prime 16) hx
  have p0 := hp.pos; have r0 := hr.pos; have x0 := hx.pos; have y0 := hy.pos; have z0 := hz.pos
  have lb0 : 11 ≤ p ^ b := le_trans (hp11) (pow_ge_self hp.pos hb)
  have lb1 : 13 ≤ r ^ c := le_trans (by omega) (pow_ge_self hr.pos hc)
  have lb2 : 17 ≤ x ^ i := le_trans (hx17) (pow_ge_self hx.pos hi)
  have lb3 : 19 ≤ y ^ j := le_trans (by omega) (pow_ge_self hy.pos hj)
  have lb4 : 21 ≤ z ^ k := le_trans (by omega) (pow_ge_self hz.pos hk)
  have hlow : 3^e*5^a*(11*13*17*19*21) < 10^21 := by
    have hh := Nat.mul_le_mul_left (3^e*5^a) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul lb0 lb1) lb2) lb3) lb4)
    exact lt_of_le_of_lt hh (by simpa only [mul_assoc] using hn)
  have hg := checked ha (by rw [he] at hlow; exact hlow)
  have heq : 1594323 * 5^a = 3^e * 5^a := by rw [he]; rfl
  rw [← he] at hg
  have m0 : 3 ^ e * 5 ^ a ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * (p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ p ^ b) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < r ^ c)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < x ^ i)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl))))
  have hd0 := def_sig (by positivity) (hdef _ m0)
  rw [s1] at hd0
  have m1 : 3 ^ e * 5 ^ a * p ^ b ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * (r ^ c * x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ r ^ c) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < x ^ i)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl)))
  have hd1 := def_sig (by positivity) (hdef _ m1)
  rw [s2] at hd1
  have m2 : 3 ^ e * 5 ^ a * p ^ b * r ^ c ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * (x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ x ^ i) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl))
  have hd2 := def_sig (by positivity) (hdef _ m2)
  rw [s3] at hd2
  have m3 : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * (y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ y ^ j) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl)
  have hd3 := def_sig (by positivity) (hdef _ m3)
  rw [s4] at hd3
  have m4 : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * (z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    omega
  have hd4 := def_sig (by positivity) (hdef _ m4)
  rw [s5] at hd4
  rw [s6] at hgap
  refine hg (by positivity) (by rw [heq]; exact hd0) t hD [(p,b),(r,c),(x,i),(y,j),(z,k)] rfl ?_
    ⟨hp11,hp,hb,fun _ => ?_,hpr,hr,hc,fun _ => ?_,hrx,hx,hi,fun _ => ?_,hxy,hy,hj,
      fun _ => ?_,hyz,hz,hk,fun h => absurd rfl h,?_,?_⟩
  · intro w hw
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    subst hw
    exact lt_of_le_of_lt hp79 (by decide)
  · rw [← heq] at hd1
    simpa only [mul_assoc] using hd1
  · rw [← heq] at hd2
    simpa only [mul_assoc] using hd2
  · rw [← heq] at hd3
    simpa only [mul_assoc] using hd3
  · rw [← heq] at hd4
    simpa only [mul_assoc] using hd4
  · rw [← heq] at hgap
    simpa only [mul_assoc] using hgap
  · rw [← heq] at hn
    simpa only [NB, mul_assoc] using hn

private lemma close { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 7 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 13) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) < 10^21)
    (hp11 : 11 ≤ p) (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hw : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  have h79 : p ≤ 79 := by
    by_contra! hl
    exact ratio hp hr hx hy hz hp1 hpr hrx hxy hyz (by decide : 2 ≤ 80) (by decide : 2 ≤ 80)
      (by decide : 2 ≤ 80) (by decide : 2 ≤ 80) (by decide : 2 ≤ 80)
      hl (by omega) (by omega) (by omega) (by omega) hw (by decide)
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  let A := 3 ^ e * 5 ^ a * p ^ b
  let B := A * r ^ c
  let C := B * x ^ i
  let D := C * y ^ j
  let N := D * z ^ k
  change N.Weird at hw
  change D * z ^ k < 10^21 at hn
  obtain ⟨cA,mA,dA⟩ := initial hp hp11 h79 (by omega : 13 ≤ e) ha hb
  change 87687765 ≤ A at mA
  have lr := pow_ge_self hr.pos hc
  have lx := pow_ge_self hx.pos hi
  have ly := pow_ge_self hy.pos hj
  have lz := pow_ge_self hz.pos hk
  have lb : A * r ≤ B := Nat.mul_le_mul_left _ lr
  have lc : B * x ≤ C := Nat.mul_le_mul_left _ lx
  have ld : C * y ≤ D := Nat.mul_le_mul_left _ ly
  have ln : D * z ≤ N := Nat.mul_le_mul_left _ lz
  have nb : B < 10^21 := by
    exact lt_of_le_of_lt ((Nat.le_mul_of_pos_right B (pow_pos hx.pos i)).trans
      ((Nat.le_mul_of_pos_right C (pow_pos hy.pos j)).trans (Nat.le_mul_of_pos_right D (pow_pos hz.pos k)))) hn
  have nd' : D < 10^21 := lt_of_le_of_lt (Nat.le_mul_of_pos_right D (pow_pos hz.pos k)) hn
  have nc : C < 10^21 := lt_of_le_of_lt (Nat.le_mul_of_pos_right C (pow_pos hy.pos j)) nd'
  have mB : 1139940945 ≤ B := le_trans (Nat.mul_le_mul mA (by omega : 13 ≤ r)) lb
  have mC : 17099114175 ≤ C := le_trans (Nat.mul_le_mul mB (by omega : 15 ≤ x)) lc
  have mD : 290684940975 ≤ D := le_trans (Nat.mul_le_mul mC (by omega : 17 ≤ y)) ld
  have dB : 405 ∣ B := dvd_mul_of_dvd_left dA _
  have dC : 405 ∣ C := dvd_mul_of_dvd_left dB _
  have dD : 405 ∣ D := dvd_mul_of_dvd_left dC _
  have dN : 405 ∣ N := dvd_mul_of_dvd_left dD _
  have nr : ¬ r ∣ A := (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))
  have nx : ¬ x ∣ B := (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))
  have ny : ¬ y ∣ C := (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))
  have nz : ¬ z ∣ D := (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))
  have cB : Cov B := advance cA mA dA hr (by omega) nr (lt_of_le_of_lt lb nb)
    (Or.inl (lt_of_le_of_lt ((Nat.mul_le_mul lb (by omega : r ≤ x)).trans lc) nc))
  have cC : Cov C := advance cB (by omega) dB hx (by omega) nx (lt_of_le_of_lt lc nc)
    (Or.inl (lt_of_le_of_lt ((Nat.mul_le_mul lc (by omega : x ≤ y)).trans ld) nd'))
  have cD : Cov D := advance cC (by omega) dC hy (by omega) ny (lt_of_le_of_lt ld nd')
    (Or.inl (lt_of_le_of_lt ((Nat.mul_le_mul ld (by omega : y ≤ z)).trans ln) hn))
  have cN : Cov N := advance cD (by omega) dD hz (by omega) nz (lt_of_le_of_lt ln hn) (Or.inr (by omega))
  have hN : 405 < N := lt_of_lt_of_le (by omega : 405 < D) (Nat.le_mul_of_pos_right D (pow_pos hz.pos k))
  have hs := propsum (by omega : 0 < N)
  have ha' := hw.1
  unfold Nat.Abundant at ha'
  have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
  let t := (∑ d ∈ N.divisors, d) - 2 * N
  have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hi' : 108 ≤ t
    · exact cN t hi' (by unfold t; omega)
    · apply small_five dN hN (by omega)
      intro hD
      exact exclude hp hr hx hy hz hp11 hpr hrx hxy hyz he ha hb hc hi hj hk hn h79 hdef
        (t := t) (by change (∑ d ∈ N.divisors, d) = 2*N+t; unfold t; omega) hD
  obtain ⟨T,hT,heq⟩ := ht
  exact hw.2 (pseudoperfect_of_complement (by omega) hab hT heq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H1.lean
-- Use the sorted support argument of OddWeirdCover.sorted_support for the first two primes.
private lemma support {n : ℕ} (hn : n ≠ 0) (ho : Odd n) (hcard : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) :
    ∃ u q r s t, n.primeFactors.sort = [3,5,u,q,r,s,t] := by
  have info (p : ℕ) (hp : p ∈ n.primeFactors.sort) :
      p.Prime ∧ Odd p := by
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hd := Nat.dvd_of_mem_primeFactors hm
    exact ⟨Nat.prime_of_mem_primeFactors hm, ho.of_dvd_nat hd⟩
  have hlen : n.primeFactors.sort.length = 7 := by simpa using hcard
  have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩ : p ∈ n.primeFactors)
  have m3 := hmem (by decide) h3
  have m5 := hmem (by decide) h5
  have ord : n.primeFactors.sort.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  generalize n.primeFactors.sort = L at info hlen m3 m5 ord ⊢
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨q, _ | ⟨r, _ | ⟨s, _ | ⟨t, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  obtain ⟨ha,ord⟩ := List.pairwise_cons.mp ord
  obtain ⟨hb,_⟩ := List.pairwise_cons.mp ord
  have hab := ha b (by simp)
  have a3 : a = 3 := by
    obtain ⟨hp, k,hk⟩ := info a (by simp)
    have := hp.two_le
    rcases List.mem_cons.mp m3 with h | h
    · exact h.symm
    · have := ha 3 h
      omega
  subst a
  have b5 : b = 5 := by
    obtain ⟨hp, k,hk⟩ := info b (by simp)
    rcases List.mem_cons.mp ((List.mem_cons.mp m5).resolve_left (by decide)) with h | h
    · exact h.symm
    · have := hb 5 h
      omega
  exact ⟨c,q,r,s,t, by rw [b5]⟩

private lemma finish {n : ℕ} (hn : n < 10^21) (ho : Odd n) (ha : n.Abundant)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 7) (h5 : 5 ∣ n)
    (h7 : ¬ 7 ∣ n) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) (he : n.factorization 3 = 13) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by obtain ⟨j,hj⟩ := ho; omega
  obtain ⟨u,q,r,s,t,hsort⟩ := support hn0 ho hc h3 h5
  have hi (p : ℕ) (hp : p ∈ [3,5,u,q,r,s,t]) : p.Prime ∧ Odd p ∧ 0 < n.factorization p := by
    rw [← hsort] at hp
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hp' := Nat.prime_of_mem_primeFactors hm
    have hd' := Nat.dvd_of_mem_primeFactors hm
    exact ⟨hp', ho.of_dvd_nat hd', hp'.factorization_pos_of_dvd hn0 hd'⟩
  have horder := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at horder
  have tail : [5,u,q,r,s,t].Pairwise (· < ·) := (List.pairwise_cons.mp horder).2
  obtain ⟨hlu,htu⟩ := List.pairwise_cons.mp tail
  obtain ⟨hl0,ht0⟩ := List.pairwise_cons.mp htu
  have h5u := hlu u (by simp)
  obtain ⟨pu,ou,eu⟩ := hi u (by simp)
  have ⟨_,hu⟩ := ou
  obtain ⟨hl1,ht1⟩ := List.pairwise_cons.mp ht0
  obtain ⟨hl2,ht2⟩ := List.pairwise_cons.mp ht1
  obtain ⟨hl3,_⟩ := List.pairwise_cons.mp ht2
  have huq := hl0 q (by simp)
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
  have hprod : 3 ^ n.factorization 3 * 5 ^ n.factorization 5 * u ^ n.factorization u *
      q ^ n.factorization q * r ^ n.factorization r * s ^ n.factorization s * t ^ n.factorization t = n := by
    have h := (Nat.prod_primeFactors_pow_factorization hn0).symm
    have h' : (n.primeFactors.sort.map (fun p => p ^ n.factorization p)).prod = n := by
      rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
      exact h
    rw [hsort] at h'
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at h'
    simpa only [mul_one, mul_assoc] using h'
  have hu11 : 11 ≤ u := by
    have hne : u ≠ 7 := by
      intro hu7
      have hm : 7 ∈ n.primeFactors.sort := by rw [hsort,hu7]; simp
      exact h7 (Nat.dvd_of_mem_primeFactors (by simpa using hm : 7 ∈ n.primeFactors))
    by_contra! h
    have h9 : u = 9 := by omega
    rw [h9] at pu
    exact (by decide : ¬ Nat.Prime 9) pu
  by_contra hw
  exact close pu pq pr ps pt (by omega) (by omega) (by omega) (by omega) (by omega)
    he (hi 5 (by simp)).2.2 eu eq er es et (by rw [hprod]; exact hn) hu11
    (by rw [hprod]; exact hdef) (by rw [hprod]; exact ⟨ha, hw⟩)

end FiveValuations

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro n hn ho ha hd h3 hc h5 h7 he
  exact FiveValuations.finish hn ho ha h3 hc h5 h7 hd he
