import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Sort the seven prime factors, so the first three are 3, 7, 13. The premises
leave two cases. In both, we represent the excess σ(n) − 2n as a subset sum
of proper divisors. Its complement witnesses pseudoperfectness.

* For v₃(n) = 3, start at 2457. On the 67 remaining exponent pairs, exclude
  excesses 2, 5, 6, 15, 18 by finite search and check the interval lifts.
* For v₃(n) = 2, start at 819. The initial interval is [79,558]. A new
  prime q can be added when the old proper sum is at least 3q + 158, using
  the gap bound of two for sums of small divisors. The lift checker verifies
  this for all 106 exponent pairs. Excesses below 79 are multiples of 13,
  and the bound q₁ ≤ 44 supplies the missing sum 78.

The interval and search lemmas adapt the S105 proof by @adammcarter, PR #242664.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace Cubic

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

private def Ds : List ℕ := [2, 5, 6, 15, 18]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (27 * u) + D ∧ 27 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (27 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  Nat.Coprime u 90 → s < 2 * (27 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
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

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D ∧ D < 27 ∧ D ∣ 90 := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl <;> decide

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
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)} (hD : D ∈ Ds) (hu : Nat.Coprime u 90)
    (h : Sol D u s lo ys) : s % 27 ≠ 0 ∧ Nat.gcd s u = 1 := by
  obtain ⟨hD0, hD27, hD90⟩ := Ds_pos hD
  obtain ⟨W, T, hW, -, -, -, -, -⟩ := sol_total D ys u s lo h
  constructor
  · intro h27
    have h1 : 27 ∣ s * W := Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h27) W
    rw [hW] at h1
    have h2 : 27 ∣ 2 * (27 * (u * T)) := ⟨2 * (u * T), by ring⟩
    have h3 : 27 ∣ D := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd hD0 h3
    omega
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (27 * (u * T)) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.gcd_dvd_right s u) T) _) _
    have hgD : g ∣ D := (Nat.dvd_add_right hgu).mp hgs
    have hg90 : Nat.Coprime g 90 := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right s u) hu
    exact Nat.Coprime.eq_one_of_dvd hg90 (dvd_trans hgD hD90)

private lemma prime_coprime90 {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : Nat.Coprime q 90 := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro h
  have h' : q ∣ 2 * 3 * 3 * 5 := by simpa using h
  rcases (Nat.Prime.dvd_mul hq).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hq).mp h2 with h3 | h3
      · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h2; omega
  · have := Nat.le_of_dvd (by norm_num) h1; omega

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  !(Nat.beq (s % 27) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * (27 * u))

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
  lastD u s lo 2 && lastD u s lo 5 && lastD u s lo 6 && lastD u s lo 15 && lastD u s lo 18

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

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u = 1) (h3 : s < 2 * (27 * u)) :
    okB u s = true := by
  simp only [okB, beqF h1, h2, Nat.beq_refl, Nat.blt_eq.mpr h3]; rfl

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
    have hD' : lastD u s lo D = true := by
      simp only [leafB, Bool.and_eq_true] at h
      simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl | rfl <;> tauto
    obtain ⟨hD0, -, -⟩ := Ds_pos hD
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
    (hq : q.Prime) (hq17 : 17 ≤ q) (hu : Nat.Coprime u 90)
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
      · have hcop : Nat.Coprime (u * q ^ j) 90 :=
          Nat.Coprime.mul_left hu (Nat.Coprime.pow_left j (prime_coprime90 hq hq17))
        obtain ⟨hf1, hf2⟩ := sol_filter hD hcop hsol
        have hok := okB_of hf1 hf2 hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hcop hdef D hD ys hlen ?_ hsol
        intro x hx
        have hu0 : 0 < u := by
          rcases Nat.eq_zero_or_pos u with h0 | h0
          · subst h0; simp at hu
          · exact h0
        have hx1 := hhd x hx
        have : T ≤ 27 * (u * q ^ j * T) := by
          have hp : 0 < 27 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 27 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 27 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hq17 hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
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

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : Nat.Coprime u 90)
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
        exact eLoop_sound hk hq h17 hu (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hk hu hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen hhd
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      have hD0 := (Ds_pos hD).1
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
  intro hu hdef D hD ys _ _ hsol
  obtain ⟨h1, h2⟩ := sol_filter hD hu hsol
  rw [okB_of h1 h2 hdef] at h
  cases h


/- ### Coverage of proper divisors -/

private def Cov (N : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 19 ≤ t → t < 19 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 38 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 19 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 19 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 19 ≤ x := by
        have h0 : p * 19 = 19 * p := Nat.mul_comm p 19
        have : p * 19 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 19 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 38) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 19 ≤ t → t < 19 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 38 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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
    (hM : 0 < M) (hcov : Cov M) (hbig : 22 * q + 19 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (3 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 2) (by omega) (by omega)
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


/- ### The base block 3^3 * 7 * 13 -/

private def baseL : List ℕ := [819, 351, 273, 189, 117, 91, 63, 39, 27, 21, 13, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (2457 % d) 0 && Nat.blt d 2457) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 19 && Nat.ble 2004 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 19 ≤ t → t ≤ 2004 → ∃ T ⊆ (2457 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (2457 : ℕ).properDivisors := by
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 2457 % d = 0 ∧ d < 2457) {N : ℕ}
    (hN : 2457 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (2457 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 2457 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 19)
    (hD : t ≠ 0 ∧ t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18) :
    ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 13}, small_sub (by decide) hN hN0, by decide⟩

private lemma sig27 : ∑ d ∈ Nat.divisors 27, d = 40 := by
  rw [show (27 : ℕ) = 3 ^ 3 by norm_num, sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]
  rfl

private lemma sig189 : ∑ d ∈ Nat.divisors 189, d = 320 := by
  rw [show (189 : ℕ) = 27 * 7 ^ 1 by norm_num, sig_mul_pow (by norm_num) (by norm_num), sig27]
  rfl

private lemma base_sum : ∑ d ∈ (2457 : ℕ).properDivisors, d = 2023 := by
  have h1 := propsum (N := 189 * 13 ^ 1) (by norm_num)
  rw [sig_mul_pow (by norm_num) (by norm_num), sig189] at h1
  have h2 : sigmaPE 13 1 = 14 := rfl
  rw [h2] at h1
  have e : 189 * 13 ^ 1 = 2457 := by norm_num
  rw [e] at h1
  generalize ∑ d ∈ (2457 : ℕ).properDivisors, d = S at h1 ⊢
  omega

private lemma base_low {N : ℕ} (h : 2457 ∣ N) (hN : N ≠ 0) :
    ∀ t, 19 ≤ t → t ≤ 2004 → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨T, hT, hs⟩ := base_facts t h1 h2
  exact ⟨T, hT.trans (prop_mono h hN), hs⟩

private lemma sub189 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 189) : R ⊆ Nat.divisors 189 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by norm_num⟩

private lemma res13 : ∀ c, c < 13 → ∃ R ⊆ Nat.divisors 189, ∑ d ∈ R, d ≤ 320 ∧ (∑ d ∈ R, d) % 13 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub189 (by decide), by decide⟩
  · exact ⟨{1}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub189 (by decide), by decide⟩
  · exact ⟨{3}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub189 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub189 (by decide), by decide⟩
  · exact ⟨{21, 63}, sub189 (by decide), by decide⟩
  · exact ⟨{7}, sub189 (by decide), by decide⟩
  · exact ⟨{21}, sub189 (by decide), by decide⟩
  · exact ⟨{9}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub189 (by decide), by decide⟩
  · exact ⟨{63}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub189 (by decide), by decide⟩

private lemma cov_base : Cov 2457 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma cov13 : ∀ k, Cov (189 * 13 ^ (k + 1))
  | 0 => by
    rw [show 189 * 13 ^ (0 + 1) = 2457 by norm_num]
    exact cov_base
  | k + 1 => by
    have hN : 189 * 13 ^ (k + 1 + 1) ≠ 0 := by positivity
    refine cov_lift (k := k + 1) (by norm_num) (by norm_num) (by norm_num) 320 (cov13 k) res13 ?_ ?_
    · intro t h1 h2
      exact base_low ⟨13 ^ (k + 1), by ring⟩ hN t h1 (by omega)
    · have := propsum_mono (d := 2457) (N := 189 * 13 ^ (k + 1)) ⟨13 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at this
      rw [sig189]
      omega

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (27 * (7 * 13 ^ b)) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [show 27 * (7 * 13 ^ (k + 1)) = 189 * 13 ^ (k + 1) by ring]
  exact cov13 k

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (27 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 27 * x * x ≤ 27 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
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
  | u, s, (q, e) :: ys => 27 * u + 22 * q + 19 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    have hNB : NB ≤ 27 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 1 * u ≤ q := by omega
      have h1 : 27 * u * u ≤ 27 * (u * T) := by
        calc 27 * u * u = 27 * u * (1 * u) := by ring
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

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 27 * u - 19) / 22 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    27 * u + 22 * q + 19 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 27 * u - 19) / 22 < q := by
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
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 49 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (27 * u0).divisors, d = S0)
    (hcov0 : Cov (27 * u0)) (h2457 : 2457 ∣ 27 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 27 * u0) (hcop : Nat.Coprime u0 90)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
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
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 h17) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans h17 g1)
  have hb2 : 91 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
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
  · refine hroot hcop hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨h17, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 19
  · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
    obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2457 hdvd1) (by omega) _ hsm
      ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2⟩
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 27 * u := fun u => ⟨9 * u, by ring⟩
  have L1 : 22 * q1 + 19 ≤ ∑ d ∈ (27 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 27 * u0 * q1 ^ e1 = 27 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 22 * q2 + 19 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 27 * (u0 * q1 ^ e1) * q2 ^ e2 = 27 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 22 * q3 + 19 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 22 * q4 + 19 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs


/- Lift the exponent of 7 without losing the central interval.
   The divisors of 9 have subset sums in every residue class modulo 7. -/

private lemma twice_pow {p : ℕ} (h : 2 ≤ p) (e : ℕ) : sigmaPE p e ≤ 2 * p ^ e := by
  have := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 2) h e
  simpa [Nat.mul_comm] using this.le

private lemma sig_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (i j : ℕ) :
    ∑ d ∈ (p ^ i * q ^ j).divisors, d ≤ 4 * (p ^ i * q ^ j) := by
  rw [sig_mul_pow hq (not_dvd_pow hq hp hne.symm), sum_divisors_prime_pow_eq_sigmaPE hp]
  exact (Nat.mul_le_mul (twice_pow hp.two_le i) (twice_pow hq.two_le j)).trans_eq (by ring)

private lemma low_lift {m p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp7 : p ≤ 7)
    (hnd : ¬ p ∣ m) (hm : 0 < m) (hk : 7 ≤ p ^ k) (hb : 2457 ∣ m * p ^ k)
    (hs : ∑ d ∈ m.divisors, d ≤ 4 * m) (hc : Cov (m * p ^ k))
    (hr : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % p = c) :
    Cov (m * p ^ (k + 1)) := by
  refine cov_lift hp hnd hm 13 hc hr ?_ ?_
  · intro t ht hu
    exact base_low (hb.trans ⟨p, by rw [pow_succ, mul_assoc]⟩) (by positivity) t ht (by omega)
  · have h3 := three_le_prop ((by decide : 3 ∣ 2457).trans hb) (by positivity)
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

private lemma base_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 2457 ∣ 27 * (7 ^ a * 13 ^ b) := by
  exact Nat.mul_dvd_mul_left 27 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 13 hb))

private lemma cov7 {b : ℕ} (hb : 1 ≤ b) : ∀ k, Cov (27 * 13 ^ b * 7 ^ (k + 1))
  | 0 => by simpa [mul_assoc, mul_left_comm, mul_comm] using covM0 hb
  | k + 1 => by
    have hn : ¬ 7 ∣ 27 * 13 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 27) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (by decide) (by decide) (by decide) hn (by positivity)
      (pow_ge_self (by decide) (Nat.succ_pos k)) ?_ ?_ (cov7 hb k) ?_
    · rw [show 27 * 13 ^ b * 7 ^ (k + 1) = 27 * (7 ^ (k + 1) * 13 ^ b) by ring]
      exact base_dvd (Nat.succ_pos k) hb
    · exact sig_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 13) (by decide) 3 b
    · exact residues7 (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 27) _)


/- A seed records the two checks for a given 7-exponent and 13-exponent. -/
private def Seed (a b : ℕ) : Prop :=
  let u := 7 ^ a * 13 ^ b
  let s := 40 * sigmaPE 7 a * sigmaPE 13 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 13 ^ b = u)
    (hs : 40 * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 49 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : LGh 4 u s 17 0) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact hl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    27 * (7 ^ i * 13 ^ j) * 17 ^ 4 ≤ 27 * (7 ^ a * 13 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))

private lemma lsk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) (t : ∀ y ∈ l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0) :
    ∀ y ∈ x :: l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0 := List.forall_mem_cons.2 ⟨h, t⟩


/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 51365444767 2772155182080 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 51365444767 2772155182080 129 1791 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 51365444767 2772155182080 1791 2553 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 51365444767 2772155182080 2553 3313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 51365444767 2772155182080 3313 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 6523411485409 352085365586520 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 6523411485409 352085365586520 129 1849 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6523411485409 352085365586520 1849 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 52983254051 2858785031520 133 NB :=
  (good_split (chkN_sound [] sk_nil 2 52983254051 2858785031520 133 1581 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 52983254051 2858785031520 1581 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 6940806280681 374522496591480 133 NB :=
  (good_split (chkN_sound [] sk_nil 2 6940806280681 374522496591480 133 1551 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6940806280681 374522496591480 1551 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 2 55409967977 2988729805680 139 NB :=
  (good_split (chkN_sound [] sk_nil 2 55409967977 2988729805680 139 1455 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 55409967977 2988729805680 1455 NB (by decide +kernel) rfl (by decide)))

private theorem near5 : Good 2 60263395829 3248619354000 151 NB :=
  (chkN_sound [] sk_nil 2 60263395829 3248619354000 151 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near6 : Good 2 61072300471 3291934278720 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 61072300471 3291934278720 153 985 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 61072300471 3291934278720 985 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near7 : Good 2 63499014397 3421879052880 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 63499014397 3421879052880 159 921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 63499014397 3421879052880 921 NB (by decide +kernel) rfl (by decide)))

private theorem near8 : Good 2 9969345260329 537256668764520 159 NB :=
  (chkN_sound [] sk_nil 2 9969345260329 537256668764520 159 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 65925728323 3551823827040 165 NB :=
  (chkN_sound [] sk_nil 2 65925728323 3551823827040 165 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 11279770780369 607643421434520 169 NB :=
  (chkN_sound [] sk_nil 2 11279770780369 607643421434520 169 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 69970251533 3768398450640 175 NB :=
  (chkN_sound [] sk_nil 2 69970251533 3768398450640 175 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 12104853515209 651954589423080 175 NB :=
  (chkN_sound [] sk_nil 2 12104853515209 651954589423080 175 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 78059297953 4201547697840 195 NB :=
  (chkN_sound [] sk_nil 2 78059297953 4201547697840 195 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 15696390125689 844792634276520 199 NB :=
  (chkN_sound [] sk_nil 2 15696390125689 844792634276520 199 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 80486011879 4331492472000 201 NB :=
  (chkN_sound [] sk_nil 2 80486011879 4331492472000 201 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 16016716363921 861988659390360 201 NB :=
  (chkN_sound [] sk_nil 2 16016716363921 861988659390360 201 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 85339439731 4591382020320 213 NB :=
  (chkN_sound [] sk_nil 2 85339439731 4591382020320 213 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 20113009471009 1081855217269080 225 NB :=
  (chkN_sound [] sk_nil 2 20113009471009 1081855217269080 225 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 91810676867 4937901418080 229 NB :=
  (chkN_sound [] sk_nil 2 91810676867 4937901418080 229 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 20841023648809 1120925279366520 229 NB :=
  (chkN_sound [] sk_nil 2 20841023648809 1120925279366520 229 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 96664104719 5197790966400 241 NB :=
  (chkN_sound [] sk_nil 2 96664104719 5197790966400 241 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 23102721027841 1242293698431960 241 NB :=
  (chkN_sound [] sk_nil 2 23102721027841 1242293698431960 241 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 97473009361 5241105891120 243 NB :=
  (chkN_sound [] sk_nil 2 97473009361 5241105891120 243 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 25480900675321 1369899466657080 253 NB :=
  (chkN_sound [] sk_nil 2 25480900675321 1369899466657080 253 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 103944246497 5587625288880 259 NB :=
  (chkN_sound [] sk_nil 2 103944246497 5587625288880 259 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 26713671349729 1436041356704520 259 NB :=
  (chkN_sound [] sk_nil 2 26713671349729 1436041356704520 259 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 106370960423 5717570063040 265 NB :=
  (chkN_sound [] sk_nil 2 106370960423 5717570063040 265 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 29703382906561 1596436522942680 273 NB :=
  (chkN_sound [] sk_nil 2 29703382906561 1596436522942680 273 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 112033292917 6020774536080 279 NB :=
  (chkN_sound [] sk_nil 2 112033292917 6020774536080 279 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 113651102201 6107404385520 283 NB :=
  (chkN_sound [] sk_nil 2 113651102201 6107404385520 283 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 31935959718481 1716202289793480 283 NB :=
  (chkN_sound [] sk_nil 2 31935959718481 1716202289793480 283 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 128211385757 6887073030480 319 NB :=
  (chkN_sound [] sk_nil 2 128211385757 6887073030480 319 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 133873718251 7190277503520 333 NB :=
  (chkN_sound [] sk_nil 2 133873718251 7190277503520 333 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 45933245643649 2466936565040520 339 NB :=
  (chkN_sound [] sk_nil 2 45933245643649 2466936565040520 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near35 : Good 3 404452321 21657462360 19 NB :=
  (good_split (chkN_sound [(2, 51365444767, 2772155182080, 129), (2, 6523411485409, 352085365586520, 129), (2, 52983254051, 2858785031520, 133), (2, 6940806280681, 374522496591480, 133), (2, 55409967977, 2988729805680, 139), (2, 60263395829, 3248619354000, 151), (2, 61072300471, 3291934278720, 153), (2, 63499014397, 3421879052880, 159), (2, 9969345260329, 537256668764520, 159), (2, 65925728323, 3551823827040, 165)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 404452321 21657462360 19 165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 11279770780369, 607643421434520, 169), (2, 69970251533, 3768398450640, 175), (2, 12104853515209, 651954589423080, 175), (2, 78059297953, 4201547697840, 195), (2, 15696390125689, 844792634276520, 199), (2, 80486011879, 4331492472000, 201), (2, 16016716363921, 861988659390360, 201), (2, 85339439731, 4591382020320, 213), (2, 20113009471009, 1081855217269080, 225), (2, 91810676867, 4937901418080, 229), (2, 20841023648809, 1120925279366520, 229)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 sk_nil))))))))))) 3 404452321 21657462360 165 229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 96664104719, 5197790966400, 241), (2, 23102721027841, 1242293698431960, 241), (2, 97473009361, 5241105891120, 243), (2, 25480900675321, 1369899466657080, 253), (2, 103944246497, 5587625288880, 259), (2, 26713671349729, 1436041356704520, 259), (2, 106370960423, 5717570063040, 265), (2, 29703382906561, 1596436522942680, 273), (2, 112033292917, 6020774536080, 279), (2, 113651102201, 6107404385520, 283), (2, 31935959718481, 1716202289793480, 283)] (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 sk_nil))))))))))) 3 404452321 21657462360 229 283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 128211385757, 6887073030480, 319), (2, 133873718251, 7190277503520, 333), (2, 45933245643649, 2466936565040520, 339)] (sk_cons near32 (sk_cons near33 (sk_cons near34 sk_nil))) 3 404452321 21657462360 283 345 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 404452321 21657462360 345 NB (by decide +kernel) rfl (by decide))))))

private theorem near36 : Good 2 14844613537663 801315384407040 129 NB :=
  (chkN_sound [] sk_nil 2 14844613537663 801315384407040 129 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 15312160420739 826356490169760 133 NB :=
  (chkN_sound [] sk_nil 2 15312160420739 826356490169760 133 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 16013480745353 863918148813840 139 NB :=
  (chkN_sound [] sk_nil 2 16013480745353 863918148813840 139 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 17416121394581 939041466102000 151 NB :=
  (chkN_sound [] sk_nil 2 17416121394581 939041466102000 151 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near40 : Good 2 17649894836119 951562018983360 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 17649894836119 951562018983360 153 1173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 17649894836119 951562018983360 1173 NB (by decide +kernel) rfl (by decide)))

private theorem near41 : Good 2 18351215160733 989123677627440 159 NB :=
  (chkN_sound [] sk_nil 2 18351215160733 989123677627440 159 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 19052535485347 1026685336271520 165 NB :=
  (chkN_sound [] sk_nil 2 19052535485347 1026685336271520 165 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 20221402693037 1089288100678320 175 NB :=
  (chkN_sound [] sk_nil 2 20221402693037 1089288100678320 175 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 22559137108417 1214493629491920 195 NB :=
  (chkN_sound [] sk_nil 2 22559137108417 1214493629491920 195 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 26767059056101 1439863581356400 231 NB :=
  (chkN_sound [] sk_nil 2 26767059056101 1439863581356400 231 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 28169699705329 1514986898644560 243 NB :=
  (chkN_sound [] sk_nil 2 28169699705329 1514986898644560 243 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 30039887237633 1615151321695440 259 NB :=
  (chkN_sound [] sk_nil 2 30039887237633 1615151321695440 259 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 30741207562247 1652712980339520 265 NB :=
  (chkN_sound [] sk_nil 2 30741207562247 1652712980339520 265 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 32377621653013 1740356850509040 279 NB :=
  (chkN_sound [] sk_nil 2 32377621653013 1740356850509040 279 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 32845168536089 1765397956271760 283 NB :=
  (chkN_sound [] sk_nil 2 32845168536089 1765397956271760 283 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 33078941977627 1777918509153120 285 NB :=
  (chkN_sound [] sk_nil 2 33078941977627 1777918509153120 285 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 33780262302241 1815480167797200 291 NB :=
  (chkN_sound [] sk_nil 2 33780262302241 1815480167797200 291 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 36585543600697 1965726802373520 315 NB :=
  (chkN_sound [] sk_nil 2 36585543600697 1965726802373520 315 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 37053090483773 1990767908136240 319 NB :=
  (chkN_sound [] sk_nil 2 37053090483773 1990767908136240 319 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near55 : Good 3 116886720769 6260276440680 19 NB :=
  (good_split (chkN_sound [(2, 14844613537663, 801315384407040, 129), (2, 15312160420739, 826356490169760, 133), (2, 16013480745353, 863918148813840, 139), (2, 17416121394581, 939041466102000, 151), (2, 17649894836119, 951562018983360, 153), (2, 18351215160733, 989123677627440, 159), (2, 19052535485347, 1026685336271520, 165), (2, 20221402693037, 1089288100678320, 175), (2, 22559137108417, 1214493629491920, 195)] (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 sk_nil))))))))) 3 116886720769 6260276440680 19 207 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 26767059056101, 1439863581356400, 231), (2, 28169699705329, 1514986898644560, 243), (2, 30039887237633, 1615151321695440, 259), (2, 30741207562247, 1652712980339520, 265), (2, 32377621653013, 1740356850509040, 279), (2, 32845168536089, 1765397956271760, 283), (2, 33078941977627, 1777918509153120, 285), (2, 33780262302241, 1815480167797200, 291), (2, 36585543600697, 1965726802373520, 315), (2, 37053090483773, 1990767908136240, 319)] (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 sk_nil)))))))))) 3 116886720769 6260276440680 207 319 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 116886720769 6260276440680 319 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near56 : Good 2 54108443207 2917196688960 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 54108443207 2917196688960 43 1175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 54108443207 2917196688960 1175 NB (by decide +kernel) rfl (by decide)))

private theorem near57 : Good 2 1384094621 74496026880 45 NB :=
  (chkN_sound [] sk_nil 2 1384094621 74496026880 45 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 2559190954229 137817649728000 45 NB :=
  (chkN_sound [] sk_nil 2 2559190954229 137817649728000 45 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 71103837623 3821307560640 49 NB :=
  (chkN_sound [] sk_nil 2 71103837623 3821307560640 49 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 157068377309207 8441349669846720 49 NB :=
  (chkN_sound [] sk_nil 2 157068377309207 8441349669846720 49 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 112047287807 5995237072320 61 NB :=
  (chkN_sound [] sk_nil 2 112047287807 5995237072320 61 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 390036608856167 20869521834237120 61 NB :=
  (chkN_sound [] sk_nil 2 390036608856167 20869521834237120 61 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 1963483067 104971674240 63 NB :=
  (chkN_sound [] sk_nil 2 1963483067 104971674240 63 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 7306120492307 390704571521280 63 NB :=
  (chkN_sound [] sk_nil 2 7306120492307 390704571521280 63 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 445673350030727 23832980555889600 63 NB :=
  (chkN_sound [] sk_nil 2 445673350030727 23832980555889600 63 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 15870061112633 845462181427200 81 NB :=
  (chkN_sound [] sk_nil 2 15870061112633 845462181427200 81 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 1253734827898007 66791514025840320 81 NB :=
  (chkN_sound [] sk_nil 2 1253734827898007 66791514025840320 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near68 : Good 3 32188247 1693091520 25 NB :=
  (good_split (chkN_sound [(2, 54108443207, 2917196688960, 43), (2, 1384094621, 74496026880, 45), (2, 2559190954229, 137817649728000, 45), (2, 71103837623, 3821307560640, 49), (2, 157068377309207, 8441349669846720, 49), (2, 112047287807, 5995237072320, 61), (2, 390036608856167, 20869521834237120, 61), (2, 1963483067, 104971674240, 63), (2, 7306120492307, 390704571521280, 63), (2, 445673350030727, 23832980555889600, 63)] (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 sk_nil)))))))))) 3 32188247 1693091520 25 63 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 15870061112633, 845462181427200, 81), (2, 1253734827898007, 66791514025840320, 81)] (sk_cons near66 (sk_cons near67 sk_nil)) 3 32188247 1693091520 63 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32188247 1693091520 83 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 2 732186054509 39482894246400 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 732186054509 39482894246400 45 1323 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 732186054509 39482894246400 1323 NB (by decide +kernel) rfl (by decide)))

private theorem near70 : Good 2 37613930102567 2025293007139200 49 NB :=
  (chkN_sound [] sk_nil 2 37613930102567 2025293007139200 49 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 1345179030377 71787080448000 81 NB :=
  (chkN_sound [] sk_nil 2 1345179030377 71787080448000 81 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 117303016965407 6257141399548800 85 NB :=
  (chkN_sound [] sk_nil 2 117303016965407 6257141399548800 85 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 173698370745263 9245278623196800 103 NB :=
  (chkN_sound [] sk_nil 2 173698370745263 9245278623196800 103 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 1856006510267 98707235616000 111 NB :=
  (chkN_sound [] sk_nil 2 1856006510267 98707235616000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near75 : Good 3 17027582663 897338505600 25 NB :=
  (good_split (chkN_sound [(2, 732186054509, 39482894246400, 45), (2, 37613930102567, 2025293007139200, 49), (2, 1345179030377, 71787080448000, 81), (2, 117303016965407, 6257141399548800, 85), (2, 173698370745263, 9245278623196800, 103), (2, 1856006510267, 98707235616000, 111)] (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 sk_nil)))))) 3 17027582663 897338505600 25 117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17027582663 897338505600 117 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near76 : Good 2 16840279253707 908109671668320 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 16840279253707 908109671668320 45 1195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 16840279253707 908109671668320 1195 NB (by decide +kernel) rfl (by decide)))

private theorem near77 : Good 2 23889698476189 1279609082805360 63 NB :=
  (chkN_sound [] sk_nil 2 23889698476189 1279609082805360 63 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 26239504883683 1403442219851040 69 NB :=
  (chkN_sound [] sk_nil 2 26239504883683 1403442219851040 69 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 28589311291177 1527275356896720 75 NB :=
  (chkN_sound [] sk_nil 2 28589311291177 1527275356896720 75 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 2087019724255921 111511739909634840 75 NB :=
  (chkN_sound [] sk_nil 2 2087019724255921 111511739909634840 75 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 30939117698671 1651108493942400 81 NB :=
  (chkN_sound [] sk_nil 2 30939117698671 1651108493942400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near82 : Good 3 391634401249 20638856174280 25 NB :=
  (good_split (chkN_sound [(2, 16840279253707, 908109671668320, 45), (2, 23889698476189, 1279609082805360, 63), (2, 26239504883683, 1403442219851040, 69), (2, 28589311291177, 1527275356896720, 75), (2, 2087019724255921, 111511739909634840, 75), (2, 30939117698671, 1651108493942400, 81)] (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 sk_nil)))))) 3 391634401249 20638856174280 25 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 391634401249 20638856174280 83 NB (by decide +kernel) rfl (by decide)))

private theorem near83 : Good 2 1258140611 67723660800 33 NB :=
  (chkN_sound [] sk_nil 2 1258140611 67723660800 33 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 37481266942301 2019657128742000 33 NB :=
  (chkN_sound [] sk_nil 2 37481266942301 2019657128742000 33 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 1745162783 93120033600 45 NB :=
  (chkN_sound [] sk_nil 2 1745162783 93120033600 45 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 3226805985767 172272062160000 45 NB :=
  (chkN_sound [] sk_nil 2 3226805985767 172272062160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 138752657387981 7407700789244400 45 NB :=
  (chkN_sound [] sk_nil 2 138752657387981 7407700789244400 45 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 89652664829 4776634450800 49 NB :=
  (chkN_sound [] sk_nil 2 89652664829 4776634450800 49 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 198042736607261 10551687087308400 49 NB :=
  (chkN_sound [] sk_nil 2 198042736607261 10551687087308400 49 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 320236599562061 17020270221332400 55 NB :=
  (chkN_sound [] sk_nil 2 320236599562061 17020270221332400 55 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 141277015061 7494046340400 61 NB :=
  (chkN_sound [] sk_nil 2 141277015061 7494046340400 61 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 491785289427341 26086902292796400 61 NB :=
  (chkN_sound [] sk_nil 2 491785289427341 26086902292796400 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near93 : Good 3 40585181 2116364400 31 NB :=
  (good_split (chkN_sound [(2, 1258140611, 67723660800, 33), (2, 37481266942301, 2019657128742000, 33), (2, 1745162783, 93120033600, 45), (2, 3226805985767, 172272062160000, 45), (2, 138752657387981, 7407700789244400, 45), (2, 89652664829, 4776634450800, 49), (2, 198042736607261, 10551687087308400, 49), (2, 320236599562061, 17020270221332400, 55), (2, 141277015061, 7494046340400, 61), (2, 491785289427341, 26086902292796400, 61)] (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 sk_nil)))))))))) 3 40585181 2116364400 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40585181 2116364400 61 NB (by decide +kernel) rfl (by decide)))

private theorem near94 : Good 2 1058096253851 57023322393600 33 NB :=
  (chkN_sound [] sk_nil 2 1058096253851 57023322393600 33 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 2286853193807 121174560086400 69 NB :=
  (chkN_sound [] sk_nil 2 2286853193807 121174560086400 69 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 172060103731061 9111257731202400 73 NB :=
  (chkN_sound [] sk_nil 2 172060103731061 9111257731202400 73 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 2491646017133 131866433035200 75 NB :=
  (chkN_sound [] sk_nil 2 2491646017133 131866433035200 75 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 2696438840459 142558305984000 81 NB :=
  (chkN_sound [] sk_nil 2 2696438840459 142558305984000 81 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 3 34132137221 1781978824800 31 NB :=
  (chkN_sound [(2, 1058096253851, 57023322393600, 33), (2, 2286853193807, 121174560086400, 69), (2, 172060103731061, 9111257731202400, 73), (2, 2491646017133, 131866433035200, 75), (2, 2696438840459, 142558305984000, 81)] (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 sk_nil))))) 3 34132137221 1781978824800 31 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 30684791361679 1653678606869760 33 NB :=
  (chkN_sound [] sk_nil 2 30684791361679 1653678606869760 33 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 3445605120322729 182989873341431880 61 NB :=
  (chkN_sound [] sk_nil 2 3445605120322729 182989873341431880 61 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 60379750743949 3204002300810160 63 NB :=
  (chkN_sound [] sk_nil 2 60379750743949 3204002300810160 63 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 66318742620403 3514067039598240 69 NB :=
  (chkN_sound [] sk_nil 2 66318742620403 3514067039598240 69 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 4989743008200769 264226834903908840 73 NB :=
  (chkN_sound [] sk_nil 2 4989743008200769 264226834903908840 73 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 72257734496857 3824131778386320 75 NB :=
  (chkN_sound [] sk_nil 2 72257734496857 3824131778386320 75 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 78196726373311 4134196517174400 81 NB :=
  (chkN_sound [] sk_nil 2 78196726373311 4134196517174400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near107 : Good 3 989831979409 51677456464680 31 NB :=
  (good_split (chkN_sound [(2, 30684791361679, 1653678606869760, 33), (2, 3445605120322729, 182989873341431880, 61), (2, 60379750743949, 3204002300810160, 63), (2, 66318742620403, 3514067039598240, 69), (2, 4989743008200769, 264226834903908840, 73), (2, 72257734496857, 3824131778386320, 75), (2, 78196726373311, 4134196517174400, 81)] (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 sk_nil))))))) 3 989831979409 51677456464680 31 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 989831979409 51677456464680 83 NB (by decide +kernel) rfl (by decide)))

private theorem near108 : Good 2 122593264519999 6538504991980800 43 NB :=
  (chkN_sound [] sk_nil 2 122593264519999 6538504991980800 43 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 1865518837 99328035840 45 NB :=
  (chkN_sound [] sk_nil 2 1865518837 99328035840 45 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 80217309991 4273362996480 45 NB :=
  (chkN_sound [] sk_nil 2 80217309991 4273362996480 45 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 3449344329613 183756866304000 45 NB :=
  (chkN_sound [] sk_nil 2 3449344329613 183756866304000 45 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 148321806173359 7901547508527360 45 NB :=
  (chkN_sound [] sk_nil 2 148321806173359 7901547508527360 45 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 2039055473 108357857280 49 NB :=
  (chkN_sound [] sk_nil 2 2039055473 108357857280 49 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 95835607231 5095076747520 49 NB :=
  (chkN_sound [] sk_nil 2 95835607231 5095076747520 49 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 342321882290479 18154954902754560 55 NB :=
  (chkN_sound [] sk_nil 2 342321882290479 18154954902754560 55 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 2559665381 135447321600 61 NB :=
  (chkN_sound [] sk_nil 2 2559665381 135447321600 61 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 151020257479 7993649429760 61 NB :=
  (chkN_sound [] sk_nil 2 151020257479 7993649429760 61 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 8910195191261 471627573811200 61 NB :=
  (chkN_sound [] sk_nil 2 8910195191261 471627573811200 61 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 525701516284399 27826029112316160 61 NB :=
  (chkN_sound [] sk_nil 2 525701516284399 27826029112316160 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near120 : Good 3 43384159 2257455360 33 NB :=
  (good_split (chkN_sound [(2, 122593264519999, 6538504991980800, 43), (2, 1865518837, 99328035840, 45), (2, 80217309991, 4273362996480, 45), (2, 3449344329613, 183756866304000, 45), (2, 148321806173359, 7901547508527360, 45), (2, 2039055473, 108357857280, 49), (2, 95835607231, 5095076747520, 49), (2, 342321882290479, 18154954902754560, 55), (2, 2559665381, 135447321600, 61), (2, 151020257479, 7993649429760, 61), (2, 8910195191261, 471627573811200, 61), (2, 525701516284399, 27826029112316160, 61)] (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 sk_nil)))))))))))) 3 43384159 2257455360 33 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 43384159 2257455360 61 NB (by decide +kernel) rfl (by decide)))

private theorem near121 : Good 2 4681627981849 248052933867240 61 NB :=
  (chkN_sound [] sk_nil 2 4681627981849 248052933867240 61 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 90108898243 4763512991520 69 NB :=
  (chkN_sound [] sk_nil 2 90108898243 4763512991520 69 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 404498844212827 21388173331924800 69 NB :=
  (chkN_sound [] sk_nil 2 404498844212827 21388173331924800 69 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 6779685911089 358174145965320 73 NB :=
  (chkN_sound [] sk_nil 2 6779685911089 358174145965320 73 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 98178351817 5183822961360 75 NB :=
  (chkN_sound [] sk_nil 2 98178351817 5183822961360 75 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 106247805391 5604132931200 81 NB :=
  (chkN_sound [] sk_nil 2 106247805391 5604132931200 81 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 663092553445231 34980997756550400 81 NB :=
  (chkN_sound [] sk_nil 2 663092553445231 34980997756550400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near128 : Good 3 1344908929 70051661640 33 NB :=
  (good_split (chkN_sound [(2, 4681627981849, 248052933867240, 61), (2, 90108898243, 4763512991520, 69), (2, 404498844212827, 21388173331924800, 69), (2, 6779685911089, 358174145965320, 73), (2, 98178351817, 5183822961360, 75), (2, 106247805391, 5604132931200, 81), (2, 663092553445231, 34980997756550400, 81)] (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 sk_nil))))))) 3 1344908929 70051661640 33 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1344908929 70051661640 83 NB (by decide +kernel) rfl (by decide)))

private theorem near129 : Good 3 1292457480769 67321904291400 33 NB :=
  (chkN_sound [] sk_nil 3 1292457480769 67321904291400 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near130 : Good 3 51781093 2680728240 39 NB :=
  (good_split (chkN_sound [] sk_nil 3 51781093 2680728240 39 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51781093 2680728240 59 NB (by decide +kernel) rfl (by decide)))

private theorem near131 : Good 3 70888316317 3672597688800 39 NB :=
  (chkN_sound [] sk_nil 3 70888316317 3672597688800 39 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 3 2352541009 121549862040 43 NB :=
  (chkN_sound [] sk_nil 3 2352541009 121549862040 43 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 3 60178027 3104001120 45 NB :=
  (chkN_sound [] sk_nil 3 60178027 3104001120 45 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 3 65775983 3386183040 49 NB :=
  (chkN_sound [] sk_nil 3 65775983 3386183040 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 4 1399489 70545480 17 NB :=
  (good_split (chkN_sound [(3, 404452321, 21657462360, 19), (3, 116886720769, 6260276440680, 19), (3, 32188247, 1693091520, 25), (3, 17027582663, 897338505600, 25), (3, 391634401249, 20638856174280, 25), (3, 40585181, 2116364400, 31), (3, 34132137221, 1781978824800, 31), (3, 989831979409, 51677456464680, 31), (3, 43384159, 2257455360, 33), (3, 1344908929, 70051661640, 33), (3, 1292457480769, 67321904291400, 33)] (sk_cons near35 (sk_cons near55 (sk_cons near68 (sk_cons near75 (sk_cons near82 (sk_cons near93 (sk_cons near99 (sk_cons near107 (sk_cons near120 (sk_cons near128 (sk_cons near129 sk_nil))))))))))) 4 1399489 70545480 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 51781093, 2680728240, 39), (3, 70888316317, 3672597688800, 39), (3, 2352541009, 121549862040, 43), (3, 60178027, 3104001120, 45), (3, 65775983, 3386183040, 49)] (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 sk_nil))))) 4 1399489 70545480 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near136 : Good 2 8680760165623 468495480099840 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 8680760165623 468495480099840 129 1801 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8680760165623 468495480099840 1801 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near137 : Good 2 8954169934619 483135963852960 133 NB :=
  (good_split (chkN_sound [] sk_nil 2 8954169934619 483135963852960 133 1581 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8954169934619 483135963852960 1581 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near138 : Good 2 9364284588113 505096689482640 139 NB :=
  (good_split (chkN_sound [] sk_nil 2 9364284588113 505096689482640 139 1461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9364284588113 505096689482640 1461 NB (by decide +kernel) rfl (by decide)))

private theorem near139 : Good 2 10184513895101 549018140742000 151 NB :=
  (chkN_sound [] sk_nil 2 10184513895101 549018140742000 151 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 10321218779599 556338382618560 153 NB :=
  (chkN_sound [] sk_nil 2 10321218779599 556338382618560 153 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 10731333433093 578299108248240 159 NB :=
  (chkN_sound [] sk_nil 2 10731333433093 578299108248240 159 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 11141448086587 600259833877920 165 NB :=
  (chkN_sound [] sk_nil 2 11141448086587 600259833877920 165 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 11824972509077 636861043260720 175 NB :=
  (chkN_sound [] sk_nil 2 11824972509077 636861043260720 175 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 13192021354057 710063462026320 195 NB :=
  (chkN_sound [] sk_nil 2 13192021354057 710063462026320 195 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 14422365314539 775945638915360 213 NB :=
  (chkN_sound [] sk_nil 2 14422365314539 775945638915360 213 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 16472938582009 885749267063760 243 NB :=
  (chkN_sound [] sk_nil 2 16472938582009 885749267063760 243 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 17566577657993 944311202076240 259 NB :=
  (chkN_sound [] sk_nil 2 17566577657993 944311202076240 259 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 17976692311487 966271927705920 265 NB :=
  (chkN_sound [] sk_nil 2 17976692311487 966271927705920 265 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 18933626502973 1017513620841840 279 NB :=
  (chkN_sound [] sk_nil 2 18933626502973 1017513620841840 279 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 19343741156467 1039474346471520 285 NB :=
  (chkN_sound [] sk_nil 2 19343741156467 1039474346471520 285 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 19753855809961 1061435072101200 291 NB :=
  (chkN_sound [] sk_nil 2 19753855809961 1061435072101200 291 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 21394314423937 1149277974619920 315 NB :=
  (chkN_sound [] sk_nil 2 21394314423937 1149277974619920 315 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near153 : Good 3 68352442249 3660120938280 19 NB :=
  (good_split (chkN_sound [(2, 8680760165623, 468495480099840, 129), (2, 8954169934619, 483135963852960, 133), (2, 9364284588113, 505096689482640, 139), (2, 10184513895101, 549018140742000, 151), (2, 10321218779599, 556338382618560, 153), (2, 10731333433093, 578299108248240, 159), (2, 11141448086587, 600259833877920, 165), (2, 11824972509077, 636861043260720, 175), (2, 13192021354057, 710063462026320, 195), (2, 14422365314539, 775945638915360, 213)] (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 sk_nil)))))))))) 3 68352442249 3660120938280 19 213 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 16472938582009, 885749267063760, 243), (2, 17566577657993, 944311202076240, 259), (2, 17976692311487, 966271927705920, 265), (2, 18933626502973, 1017513620841840, 279), (2, 19343741156467, 1039474346471520, 285), (2, 19753855809961, 1061435072101200, 291), (2, 21394314423937, 1149277974619920, 315)] (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 sk_nil))))))) 3 68352442249 3660120938280 213 317 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 68352442249 3660120938280 317 NB (by decide +kernel) rfl (by decide))))

private theorem near154 : Good 2 9144326901983 493007560390080 43 NB :=
  (chkN_sound [] sk_nil 2 9144326901983 493007560390080 43 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 233911990949 12589862250240 45 NB :=
  (chkN_sound [] sk_nil 2 233911990949 12589862250240 45 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 364467520781 19457059841280 69 NB :=
  (chkN_sound [] sk_nil 2 364467520781 19457059841280 69 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 27422101078463 1462999220124480 73 NB :=
  (chkN_sound [] sk_nil 2 27422101078463 1462999220124480 73 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 397106403239 21173859239040 75 NB :=
  (chkN_sound [] sk_nil 2 397106403239 21173859239040 75 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 429745285697 22890658636800 81 NB :=
  (chkN_sound [] sk_nil 2 429745285697 22890658636800 81 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 37474876875527 1995207033430080 85 NB :=
  (chkN_sound [] sk_nil 2 37474876875527 1995207033430080 85 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 43088764658303 2292213329242560 91 NB :=
  (chkN_sound [] sk_nil 2 43088764658303 2292213329242560 91 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 55491539992343 2948030699186880 103 NB :=
  (chkN_sound [] sk_nil 2 55491539992343 2948030699186880 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near163 : Good 3 5439813743 286133232960 25 NB :=
  (good_split (chkN_sound [(2, 9144326901983, 493007560390080, 43), (2, 233911990949, 12589862250240, 45), (2, 364467520781, 19457059841280, 69), (2, 27422101078463, 1462999220124480, 73), (2, 397106403239, 21173859239040, 75), (2, 429745285697, 22890658636800, 81), (2, 37474876875527, 1995207033430080, 85), (2, 43088764658303, 2292213329242560, 91), (2, 55491539992343, 2948030699186880, 103)] (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 sk_nil))))))))) 3 5439813743 286133232960 25 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5439813743 286133232960 109 NB (by decide +kernel) rfl (by decide)))

private theorem near164 : Good 3 2877661470047 151650613468800 25 NB :=
  (chkN_sound [] sk_nil 3 2877661470047 151650613468800 25 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 212625763259 11445329318400 33 NB :=
  (chkN_sound [] sk_nil 2 212625763259 11445329318400 33 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 23875815545309 1266497222389200 61 NB :=
  (chkN_sound [] sk_nil 2 23875815545309 1266497222389200 61 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 418392630929 22175325554400 63 NB :=
  (chkN_sound [] sk_nil 2 418392630929 22175325554400 63 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 1556838979686809 82536561713476800 63 NB :=
  (chkN_sound [] sk_nil 2 1556838979686809 82536561713476800 63 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 459546004463 24321324801600 69 NB :=
  (chkN_sound [] sk_nil 2 459546004463 24321324801600 69 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 34575692664149 1828749025155600 73 NB :=
  (chkN_sound [] sk_nil 2 34575692664149 1828749025155600 73 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 500699377997 26467324048800 75 NB :=
  (chkN_sound [] sk_nil 2 500699377997 26467324048800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 3 6858895589 357666541200 31 NB :=
  (good_split (chkN_sound [(2, 212625763259, 11445329318400, 33), (2, 23875815545309, 1266497222389200, 61), (2, 418392630929, 22175325554400, 63), (2, 1556838979686809, 82536561713476800, 63), (2, 459546004463, 24321324801600, 69), (2, 34575692664149, 1828749025155600, 73), (2, 500699377997, 26467324048800, 75)] (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 sk_nil))))))) 3 6858895589 357666541200 31 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6858895589 357666541200 75 NB (by decide +kernel) rfl (by decide)))

private theorem near173 : Good 3 5768331190349 301155227690400 31 NB :=
  (chkN_sound [] sk_nil 3 5768331190349 301155227690400 31 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 582939191704597 31054993550592000 45 NB :=
  (chkN_sound [] sk_nil 2 582939191704597 31054993550592000 45 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 344600374937 18312526909440 49 NB :=
  (chkN_sound [] sk_nil 2 344600374937 18312526909440 49 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 16196217622039 861070275720960 49 NB :=
  (chkN_sound [] sk_nil 2 16196217622039 861070275720960 49 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 432583449389 22890658636800 61 NB :=
  (chkN_sound [] sk_nil 2 432583449389 22890658636800 61 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 25522423513951 1350930370548480 61 NB :=
  (chkN_sound [] sk_nil 2 25522423513951 1350930370548480 61 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 491238832357 25942746455040 69 NB :=
  (chkN_sound [] sk_nil 2 491238832357 25942746455040 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near180 : Good 3 7331922871 381510977280 33 NB :=
  (good_split (chkN_sound [(2, 582939191704597, 31054993550592000, 45), (2, 344600374937, 18312526909440, 49), (2, 16196217622039, 861070275720960, 49), (2, 432583449389, 22890658636800, 61), (2, 25522423513951, 1350930370548480, 61), (2, 491238832357, 25942746455040, 69)] (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 sk_nil)))))) 3 7331922871 381510977280 33 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7331922871 381510977280 69 NB (by decide +kernel) rfl (by decide)))

private theorem near181 : Good 3 227289609001 11838762513720 33 NB :=
  (chkN_sound [] sk_nil 3 227289609001 11838762513720 33 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 3 8751004717 453044285520 39 NB :=
  (chkN_sound [] sk_nil 3 8751004717 453044285520 39 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 3 397579430521 20541981682920 43 NB :=
  (chkN_sound [] sk_nil 3 397579430521 20541981682920 43 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 3 18804490054987 970468548456000 45 NB :=
  (chkN_sound [] sk_nil 3 18804490054987 970468548456000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near185 : Good 4 236513641 11922218040 17 NB :=
  (good_split (chkN_sound [(3, 68352442249, 3660120938280, 19), (3, 5439813743, 286133232960, 25), (3, 2877661470047, 151650613468800, 25), (3, 6858895589, 357666541200, 31), (3, 5768331190349, 301155227690400, 31), (3, 7331922871, 381510977280, 33), (3, 227289609001, 11838762513720, 33), (3, 8751004717, 453044285520, 39), (3, 397579430521, 20541981682920, 43), (3, 18804490054987, 970468548456000, 45)] (sk_cons near153 (sk_cons near163 (sk_cons near164 (sk_cons near172 (sk_cons near173 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 sk_nil)))))))))) 4 236513641 11922218040 17 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 236513641 11922218040 45 NB (by decide +kernel) rfl (by decide)))

private theorem near186 : Good 4 6755066100601 340510474866840 17 NB :=
  (chkN_sound [] sk_nil 4 6755066100601 340510474866840 17 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 24567838791223 1326455037437760 175 NB :=
  (chkN_sound [] sk_nil 2 24567838791223 1326455037437760 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near188 : Good 2 158428042591 8548393092480 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 158428042591 8548393092480 195 1639 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 158428042591 8548393092480 1639 NB (by decide +kernel) rfl (by decide)))

private theorem near189 : Good 2 31857170491783 1718799842053440 199 NB :=
  (chkN_sound [] sk_nil 2 31857170491783 1718799842053440 199 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near190 : Good 2 163353266713 8812776384000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 163353266713 8812776384000 201 1545 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 163353266713 8812776384000 1545 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near191 : Good 2 173203714957 9341542967040 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 173203714957 9341542967040 213 1461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 173203714957 9341542967040 1461 NB (by decide +kernel) rfl (by decide)))

private theorem near192 : Good 2 42298645630423 2280614336533440 229 NB :=
  (chkN_sound [] sk_nil 2 42298645630423 2280614336533440 229 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 187979387323 10134692841600 231 NB :=
  (chkN_sound [] sk_nil 2 187979387323 10134692841600 231 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 46888954512127 2527548330813120 241 NB :=
  (chkN_sound [] sk_nil 2 46888954512127 2527548330813120 241 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 197829835567 10663459424640 243 NB :=
  (chkN_sound [] sk_nil 2 197829835567 10663459424640 243 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 51715674151687 2787172723085760 253 NB :=
  (chkN_sound [] sk_nil 2 51715674151687 2787172723085760 253 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 227381180299 12249759173760 279 NB :=
  (chkN_sound [] sk_nil 2 227381180299 12249759173760 279 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 232306404421 12514142465280 285 NB :=
  (chkN_sound [] sk_nil 2 232306404421 12514142465280 285 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 237231628543 12778525756800 291 NB :=
  (chkN_sound [] sk_nil 2 237231628543 12778525756800 291 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 70470927608263 3795794980234560 295 NB :=
  (chkN_sound [] sk_nil 2 70470927608263 3795794980234560 295 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 79395433717327 4275650654343360 313 NB :=
  (chkN_sound [] sk_nil 2 79395433717327 4275650654343360 313 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 256932525031 13836058922880 315 NB :=
  (chkN_sound [] sk_nil 2 256932525031 13836058922880 315 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 271708197397 14629208797440 333 NB :=
  (chkN_sound [] sk_nil 2 271708197397 14629208797440 333 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 102287875436383 5506354876368960 355 NB :=
  (chkN_sound [] sk_nil 2 102287875436383 5506354876368960 355 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 301259542129 16215508546560 369 NB :=
  (chkN_sound [] sk_nil 2 301259542129 16215508546560 369 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 345586559227 18594958170240 423 NB :=
  (chkN_sound [] sk_nil 2 345586559227 18594958170240 423 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 360362231593 19388108044800 441 NB :=
  (chkN_sound [] sk_nil 2 360362231593 19388108044800 441 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near208 : Good 3 820870687 44063881920 19 NB :=
  (good_split (chkN_sound [(2, 24567838791223, 1326455037437760, 175), (2, 158428042591, 8548393092480, 195), (2, 31857170491783, 1718799842053440, 199), (2, 163353266713, 8812776384000, 201), (2, 173203714957, 9341542967040, 213), (2, 42298645630423, 2280614336533440, 229), (2, 187979387323, 10134692841600, 231), (2, 46888954512127, 2527548330813120, 241), (2, 197829835567, 10663459424640, 243), (2, 51715674151687, 2787172723085760, 253)] (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 sk_nil)))))))))) 3 820870687 44063881920 19 253 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 227381180299, 12249759173760, 279), (2, 232306404421, 12514142465280, 285), (2, 237231628543, 12778525756800, 291), (2, 70470927608263, 3795794980234560, 295), (2, 79395433717327, 4275650654343360, 313), (2, 256932525031, 13836058922880, 315), (2, 271708197397, 14629208797440, 333), (2, 102287875436383, 5506354876368960, 355), (2, 301259542129, 16215508546560, 369)] (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 sk_nil))))))))) 3 820870687 44063881920 253 379 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 345586559227, 18594958170240, 423), (2, 360362231593, 19388108044800, 441)] (sk_cons near206 (sk_cons near207 sk_nil)) 3 820870687 44063881920 379 459 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 820870687 44063881920 459 NB (by decide +kernel) rfl (by decide)))))

private theorem near209 : Good 2 50055873622573 2700253630091520 213 NB :=
  (chkN_sound [] sk_nil 2 50055873622573 2700253630091520 213 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 54326042936347 2929520447740800 231 NB :=
  (chkN_sound [] sk_nil 2 54326042936347 2929520447740800 231 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 57172822478863 3082364992840320 243 NB :=
  (chkN_sound [] sk_nil 2 57172822478863 3082364992840320 243 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 65713161106411 3540898628138880 279 NB :=
  (chkN_sound [] sk_nil 2 65713161106411 3540898628138880 279 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 67136550877669 3617320900688640 285 NB :=
  (chkN_sound [] sk_nil 2 67136550877669 3617320900688640 285 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 68559940648927 3693743173238400 291 NB :=
  (chkN_sound [] sk_nil 2 68559940648927 3693743173238400 291 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 74253499733959 3999432263437440 315 NB :=
  (chkN_sound [] sk_nil 2 74253499733959 3999432263437440 315 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 78523669047733 4228699081086720 333 NB :=
  (chkN_sound [] sk_nil 2 78523669047733 4228699081086720 333 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 99874515616603 5375033169333120 423 NB :=
  (chkN_sound [] sk_nil 2 99874515616603 5375033169333120 423 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 104144684930377 5604299986982400 441 NB :=
  (chkN_sound [] sk_nil 2 104144684930377 5604299986982400 441 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near219 : Good 3 237231628543 12737045424960 19 NB :=
  (good_split (chkN_sound [(2, 50055873622573, 2700253630091520, 213), (2, 54326042936347, 2929520447740800, 231), (2, 57172822478863, 3082364992840320, 243), (2, 65713161106411, 3540898628138880, 279), (2, 67136550877669, 3617320900688640, 285), (2, 68559940648927, 3693743173238400, 291), (2, 74253499733959, 3999432263437440, 315), (2, 78523669047733, 4228699081086720, 333)] (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 sk_nil)))))))) 3 237231628543 12737045424960 19 347 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 99874515616603, 5375033169333120, 423), (2, 104144684930377, 5604299986982400, 441)] (sk_cons near217 (sk_cons near218 sk_nil)) 3 237231628543 12737045424960 347 447 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 237231628543 12737045424960 447 NB (by decide +kernel) rfl (by decide))))

private theorem near220 : Good 3 794855619103 41991444164160 25 NB :=
  (chkN_sound [] sk_nil 3 794855619103 41991444164160 25 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 3 2008948928623 105142019952960 31 NB :=
  (chkN_sound [] sk_nil 3 2008948928623 105142019952960 31 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 248813548700353 13303124212377600 43 NB :=
  (chkN_sound [] sk_nil 2 248813548700353 13303124212377600 43 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 194506587457 10366351165440 49 NB :=
  (chkN_sound [] sk_nil 2 194506587457 10366351165440 49 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 306508569913 16263734814720 61 NB :=
  (chkN_sound [] sk_nil 2 306508569913 16263734814720 61 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 1066956331867153 56614336468715520 61 NB :=
  (chkN_sound [] sk_nil 2 1066956331867153 56614336468715520 61 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 5899475491 312322498560 69 NB :=
  (chkN_sound [] sk_nil 2 5899475491 312322498560 69 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 26482745479099 1402328018534400 69 NB :=
  (chkN_sound [] sk_nil 2 26482745479099 1402328018534400 69 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 1774343947099633 93955981834782720 69 NB :=
  (chkN_sound [] sk_nil 2 1774343947099633 93955981834782720 69 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 443869491793 23483896104960 73 NB :=
  (chkN_sound [] sk_nil 2 443869491793 23483896104960 73 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 2237546108128513 118382650959513600 73 NB :=
  (chkN_sound [] sk_nil 2 2237546108128513 118382650959513600 73 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 6427786729 339880366080 75 NB :=
  (chkN_sound [] sk_nil 2 6427786729 339880366080 75 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 2500518309955393 132244056231045120 75 NB :=
  (chkN_sound [] sk_nil 2 2500518309955393 132244056231045120 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near233 : Good 3 88051873 4592977920 33 NB :=
  (good_split (chkN_sound [(2, 248813548700353, 13303124212377600, 43), (2, 194506587457, 10366351165440, 49), (2, 306508569913, 16263734814720, 61), (2, 1066956331867153, 56614336468715520, 61), (2, 5899475491, 312322498560, 69), (2, 26482745479099, 1402328018534400, 69), (2, 1774343947099633, 93955981834782720, 69), (2, 443869491793, 23483896104960, 73), (2, 2237546108128513, 118382650959513600, 73), (2, 6427786729, 339880366080, 75), (2, 2500518309955393, 132244056231045120, 75)] (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 sk_nil))))))))))) 3 88051873 4592977920 33 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 88051873 4592977920 75 NB (by decide +kernel) rfl (by decide)))

private theorem near234 : Good 3 105094171 5454161280 39 NB :=
  (chkN_sound [] sk_nil 3 105094171 5454161280 39 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 4 2840383 143530560 17 NB :=
  (chkN_sound [(3, 820870687, 44063881920, 19), (3, 237231628543, 12737045424960, 19), (3, 794855619103, 41991444164160, 25), (3, 2008948928623, 105142019952960, 31), (3, 88051873, 4592977920, 33), (3, 105094171, 5454161280, 39)] (sk_cons near208 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near233 (sk_cons near234 sk_nil)))))) 4 2840383 143530560 17 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 26496884905673 1430432073953280 193 NB :=
  (chkN_sound [] sk_nil 2 26496884905673 1430432073953280 193 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 26774339197879 1445332408056960 195 NB :=
  (chkN_sound [] sk_nil 2 26774339197879 1445332408056960 195 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 27606702074497 1490033410368000 201 NB :=
  (chkN_sound [] sk_nil 2 27606702074497 1490033410368000 201 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 29271427827733 1579435414990080 213 NB :=
  (chkN_sound [] sk_nil 2 29271427827733 1579435414990080 213 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 31491062165381 1698638087819520 229 NB :=
  (chkN_sound [] sk_nil 2 31491062165381 1698638087819520 229 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 31768516457587 1713538421923200 231 NB :=
  (chkN_sound [] sk_nil 2 31768516457587 1713538421923200 231 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 33155787918617 1788040092441600 241 NB :=
  (chkN_sound [] sk_nil 2 33155787918617 1788040092441600 241 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 33433242210823 1802940426545280 243 NB :=
  (chkN_sound [] sk_nil 2 33433242210823 1802940426545280 243 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 35652876548471 1922143099374720 259 NB :=
  (chkN_sound [] sk_nil 2 35652876548471 1922143099374720 259 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 36485239425089 1966844101685760 265 NB :=
  (chkN_sound [] sk_nil 2 36485239425089 1966844101685760 265 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 38427419470531 2071146440411520 279 NB :=
  (chkN_sound [] sk_nil 2 38427419470531 2071146440411520 279 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 38982328054943 2100947108618880 283 NB :=
  (chkN_sound [] sk_nil 2 38982328054943 2100947108618880 283 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 39259782347149 2115847442722560 285 NB :=
  (chkN_sound [] sk_nil 2 39259782347149 2115847442722560 285 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 40092145223767 2160548445033600 291 NB :=
  (chkN_sound [] sk_nil 2 40092145223767 2160548445033600 291 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 43421596730239 2339352454277760 315 NB :=
  (chkN_sound [] sk_nil 2 43421596730239 2339352454277760 315 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 43976505314651 2369153122485120 319 NB :=
  (chkN_sound [] sk_nil 2 43976505314651 2369153122485120 319 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 45918685360093 2473455461210880 333 NB :=
  (chkN_sound [] sk_nil 2 45918685360093 2473455461210880 333 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 50912862619801 2741661475077120 369 NB :=
  (chkN_sound [] sk_nil 2 50912862619801 2741661475077120 369 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 52577588373037 2831063479699200 381 NB :=
  (chkN_sound [] sk_nil 2 52577588373037 2831063479699200 381 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 53132496957449 2860864147906560 385 NB :=
  (chkN_sound [] sk_nil 2 53132496957449 2860864147906560 385 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 58404128509363 3143970495876480 423 NB :=
  (chkN_sound [] sk_nil 2 58404128509363 3143970495876480 423 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 60901217139217 3278073502809600 441 NB :=
  (chkN_sound [] sk_nil 2 60901217139217 3278073502809600 441 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 61456125723629 3307874171016960 445 NB :=
  (chkN_sound [] sk_nil 2 61456125723629 3307874171016960 445 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 63398305769071 3412176509742720 459 NB :=
  (chkN_sound [] sk_nil 2 63398305769071 3412176509742720 459 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 64230668645689 3456877512053760 465 NB :=
  (chkN_sound [] sk_nil 2 64230668645689 3456877512053760 465 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 66450302983337 3576080184883200 481 NB :=
  (chkN_sound [] sk_nil 2 66450302983337 3576080184883200 481 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 67560120152161 3635681521297920 489 NB :=
  (chkN_sound [] sk_nil 2 67560120152161 3635681521297920 489 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 68115028736573 3665482189505280 493 NB :=
  (chkN_sound [] sk_nil 2 68115028736573 3665482189505280 493 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 3 138727146103 7450167051840 19 NB :=
  (good_split (chkN_sound [(2, 26496884905673, 1430432073953280, 193), (2, 26774339197879, 1445332408056960, 195), (2, 27606702074497, 1490033410368000, 201), (2, 29271427827733, 1579435414990080, 213), (2, 31491062165381, 1698638087819520, 229), (2, 31768516457587, 1713538421923200, 231), (2, 33155787918617, 1788040092441600, 241), (2, 33433242210823, 1802940426545280, 243), (2, 35652876548471, 1922143099374720, 259), (2, 36485239425089, 1966844101685760, 265)] (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 sk_nil)))))))))) 3 138727146103 7450167051840 19 265 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 38427419470531, 2071146440411520, 279), (2, 38982328054943, 2100947108618880, 283), (2, 39259782347149, 2115847442722560, 285), (2, 40092145223767, 2160548445033600, 291), (2, 43421596730239, 2339352454277760, 315), (2, 43976505314651, 2369153122485120, 319), (2, 45918685360093, 2473455461210880, 333), (2, 50912862619801, 2741661475077120, 369), (2, 52577588373037, 2831063479699200, 381), (2, 53132496957449, 2860864147906560, 385)] (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 sk_nil)))))))))) 3 138727146103 7450167051840 265 385 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 58404128509363, 3143970495876480, 423), (2, 60901217139217, 3278073502809600, 441), (2, 61456125723629, 3307874171016960, 445), (2, 63398305769071, 3412176509742720, 459), (2, 64230668645689, 3456877512053760, 465), (2, 66450302983337, 3576080184883200, 481), (2, 67560120152161, 3635681521297920, 489), (2, 68115028736573, 3665482189505280, 493)] (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 sk_nil)))))))) 3 138727146103 7450167051840 385 499 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 138727146103 7450167051840 499 NB (by decide +kernel) rfl (by decide)))))

private theorem near265 : Good 2 24388616304689 1314529800860160 49 NB :=
  (chkN_sound [] sk_nil 2 24388616304689 1314529800860160 49 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 805961516633 43099337733120 75 NB :=
  (chkN_sound [] sk_nil 2 805961516633 43099337733120 75 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 76058477918969 4061238946122240 85 NB :=
  (chkN_sound [] sk_nil 2 76058477918969 4061238946122240 85 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 87452344839041 4665794521351680 91 NB :=
  (chkN_sound [] sk_nil 2 87452344839041 4665794521351680 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near269 : Good 3 11040568721 582423482880 25 NB :=
  (good_split (chkN_sound [(2, 24388616304689, 1314529800860160, 49), (2, 805961516633, 43099337733120, 75), (2, 76058477918969, 4061238946122240, 85), (2, 87452344839041, 4665794521351680, 91)] (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 sk_nil)))) 3 11040568721 582423482880 25 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11040568721 582423482880 99 NB (by decide +kernel) rfl (by decide)))

private theorem near270 : Good 3 5840460853409 308684445926400 25 NB :=
  (chkN_sound [] sk_nil 3 5840460853409 308684445926400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near271 : Good 2 431542229573 23296939315200 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 431542229573 23296939315200 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 431542229573 23296939315200 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 431542229573 23296939315200 3473 4533 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 431542229573 23296939315200 4533 5523 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 431542229573 23296939315200 5523 6487 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 431542229573 23296939315200 6487 NB (by decide +kernel) rfl (by decide)))))))

private theorem near272 : Good 2 849163742063 45137819923200 63 NB :=
  (chkN_sound [] sk_nil 2 849163742063 45137819923200 63 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 932688044561 49505996044800 69 NB :=
  (chkN_sound [] sk_nil 2 932688044561 49505996044800 69 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 70174334815403 3722414084956800 73 NB :=
  (chkN_sound [] sk_nil 2 70174334815403 3722414084956800 73 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 1016212347059 53874172166400 75 NB :=
  (chkN_sound [] sk_nil 2 1016212347059 53874172166400 75 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 1099736649557 58242348288000 81 NB :=
  (chkN_sound [] sk_nil 2 1099736649557 58242348288000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near277 : Good 3 13920717083 728029353600 31 NB :=
  (good_split (chkN_sound [(2, 431542229573, 23296939315200, 33), (2, 849163742063, 45137819923200, 63), (2, 932688044561, 49505996044800, 69), (2, 70174334815403, 3722414084956800, 73), (2, 1016212347059, 53874172166400, 75), (2, 1099736649557, 58242348288000, 81)] (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 sk_nil)))))) 3 13920717083 728029353600 31 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13920717083 728029353600 93 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near278 : Good 3 14880766537 776564643840 33 NB :=
  (good_split (chkN_sound [] sk_nil 3 14880766537 776564643840 33 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14880766537 776564643840 57 NB (by decide +kernel) rfl (by decide)))

private theorem near279 : Good 3 461303762647 24097771604160 33 NB :=
  (chkN_sound [] sk_nil 3 461303762647 24097771604160 33 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 3 17760914899 922170514560 39 NB :=
  (chkN_sound [] sk_nil 3 17760914899 922170514560 39 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 3 806921566087 41813152541760 43 NB :=
  (chkN_sound [] sk_nil 3 806921566087 41813152541760 43 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 4 480024727 24267645120 17 NB :=
  (chkN_sound [(3, 138727146103, 7450167051840, 19), (3, 11040568721, 582423482880, 25), (3, 5840460853409, 308684445926400, 25), (3, 13920717083, 728029353600, 31), (3, 14880766537, 776564643840, 33), (3, 461303762647, 24097771604160, 33), (3, 17760914899, 922170514560, 39), (3, 806921566087, 41813152541760, 43)] (sk_cons near264 (sk_cons near269 (sk_cons near270 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 sk_nil)))))))) 4 480024727 24267645120 17 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 3 1865856113849 98429832138240 25 NB :=
  (chkN_sound [] sk_nil 3 1865856113849 98429832138240 25 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 3 2352601187027 123037290172800 31 NB :=
  (chkN_sound [] sk_nil 3 2352601187027 123037290172800 31 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 3 2514849544753 131239776184320 33 NB :=
  (chkN_sound [] sk_nil 3 2514849544753 131239776184320 33 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 4 81124178863 4101243005760 17 NB :=
  (chkN_sound [(3, 1865856113849, 98429832138240, 25), (3, 2352601187027, 123037290172800, 31), (3, 2514849544753, 131239776184320, 33)] (sk_cons near283 (sk_cons near284 (sk_cons near285 sk_nil))) 4 81124178863 4101243005760 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near287 : Good 2 994074401957 53670199198320 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 994074401957 53670199198320 175 1895 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 994074401957 53670199198320 1895 3615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 994074401957 53670199198320 3615 5335 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 994074401957 53670199198320 5335 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near288 : Good 2 1097504108519 59222288770560 193 NB :=
  (good_split (chkN_sound [] sk_nil 2 1097504108519 59222288770560 193 1671 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1097504108519 59222288770560 1671 2673 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1097504108519 59222288770560 2673 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near289 : Good 2 1108996298137 59839187611920 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 1108996298137 59839187611920 195 1543 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1108996298137 59839187611920 1543 2327 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1108996298137 59839187611920 2327 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near290 : Good 2 1143472866991 61689884136000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 1143472866991 61689884136000 201 1453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1143472866991 61689884136000 1453 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near291 : Good 2 1212426004699 65391277184160 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 1212426004699 65391277184160 213 1321 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1212426004699 65391277184160 1321 NB (by decide +kernel) rfl (by decide)))

private theorem near292 : Good 2 1304363521643 70326467915040 229 NB :=
  (chkN_sound [] sk_nil 2 1304363521643 70326467915040 229 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near293 : Good 2 1315855711261 70943366756400 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 1315855711261 70943366756400 231 1231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1315855711261 70943366756400 1231 NB (by decide +kernel) rfl (by decide)))

private theorem near294 : Good 2 1373316659351 74027860963200 241 NB :=
  (chkN_sound [] sk_nil 2 1373316659351 74027860963200 241 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 1384808848969 74644759804560 243 NB :=
  (chkN_sound [] sk_nil 2 1384808848969 74644759804560 243 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 333738932601529 17989695562319640 243 NB :=
  (chkN_sound [] sk_nil 2 333738932601529 17989695562319640 243 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 1476746365913 79579950535440 259 NB :=
  (chkN_sound [] sk_nil 2 1476746365913 79579950535440 259 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 1511222934767 81430647059520 265 NB :=
  (chkN_sound [] sk_nil 2 1511222934767 81430647059520 265 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 1591668262093 85748938949040 279 NB :=
  (chkN_sound [] sk_nil 2 1591668262093 85748938949040 279 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 1614652641329 86982736631760 283 NB :=
  (chkN_sound [] sk_nil 2 1614652641329 86982736631760 283 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 1626144830947 87599635473120 285 NB :=
  (chkN_sound [] sk_nil 2 1626144830947 87599635473120 285 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 1660621399801 89450331997200 291 NB :=
  (chkN_sound [] sk_nil 2 1660621399801 89450331997200 291 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 1798527675217 96853118093520 315 NB :=
  (chkN_sound [] sk_nil 2 1798527675217 96853118093520 315 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 1901957381779 102405207665760 333 NB :=
  (chkN_sound [] sk_nil 2 1901957381779 102405207665760 333 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 2028371467577 109191094920720 355 NB :=
  (chkN_sound [] sk_nil 2 2028371467577 109191094920720 355 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 2074340226049 111658690286160 363 NB :=
  (chkN_sound [] sk_nil 2 2074340226049 111658690286160 363 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 2281199639173 122762869430640 399 NB :=
  (chkN_sound [] sk_nil 2 2281199639173 122762869430640 399 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 2304184018409 123996667113360 403 NB :=
  (chkN_sound [] sk_nil 2 2304184018409 123996667113360 403 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 2350152776881 126464262478800 411 NB :=
  (chkN_sound [] sk_nil 2 2350152776881 126464262478800 411 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 2419105914589 130165655526960 423 NB :=
  (chkN_sound [] sk_nil 2 2419105914589 130165655526960 423 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 2522535621151 135717745099200 441 NB :=
  (chkN_sound [] sk_nil 2 2522535621151 135717745099200 441 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 2545520000387 136951542781920 445 NB :=
  (chkN_sound [] sk_nil 2 2545520000387 136951542781920 445 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 2625965327713 141269834671440 459 NB :=
  (chkN_sound [] sk_nil 2 2625965327713 141269834671440 459 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 2660441896567 143120531195520 465 NB :=
  (chkN_sound [] sk_nil 2 2660441896567 143120531195520 465 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near315 : Good 3 5746094809 308449420680 19 NB :=
  (good_split (chkN_sound [(2, 994074401957, 53670199198320, 175), (2, 1097504108519, 59222288770560, 193), (2, 1108996298137, 59839187611920, 195), (2, 1143472866991, 61689884136000, 201), (2, 1212426004699, 65391277184160, 213), (2, 1304363521643, 70326467915040, 229), (2, 1315855711261, 70943366756400, 231), (2, 1373316659351, 74027860963200, 241), (2, 1384808848969, 74644759804560, 243), (2, 333738932601529, 17989695562319640, 243)] (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 sk_nil)))))))))) 3 5746094809 308449420680 19 243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1476746365913, 79579950535440, 259), (2, 1511222934767, 81430647059520, 265), (2, 1591668262093, 85748938949040, 279), (2, 1614652641329, 86982736631760, 283), (2, 1626144830947, 87599635473120, 285), (2, 1660621399801, 89450331997200, 291), (2, 1798527675217, 96853118093520, 315), (2, 1901957381779, 102405207665760, 333), (2, 2028371467577, 109191094920720, 355), (2, 2074340226049, 111658690286160, 363)] (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 sk_nil)))))))))) 3 5746094809 308449420680 243 363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2281199639173, 122762869430640, 399), (2, 2304184018409, 123996667113360, 403), (2, 2350152776881, 126464262478800, 411), (2, 2419105914589, 130165655526960, 423), (2, 2522535621151, 135717745099200, 441), (2, 2545520000387, 136951542781920, 445), (2, 2625965327713, 141269834671440, 459), (2, 2660441896567, 143120531195520, 465)] (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 sk_nil)))))))) 3 5746094809 308449420680 363 467 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5746094809 308449420680 467 NB (by decide +kernel) rfl (by decide)))))

private theorem near316 : Good 3 1660621399801 89159967558840 19 NB :=
  (chkN_sound [] sk_nil 3 1660621399801 89159967558840 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near317 : Good 2 25310652913 1366420886400 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 25310652913 1366420886400 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25310652913 1366420886400 1789 3509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25310652913 1366420886400 3509 4485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25310652913 1366420886400 4485 5281 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25310652913 1366420886400 5281 6045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25310652913 1366420886400 6045 6805 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25310652913 1366420886400 6805 7573 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25310652913 1366420886400 7573 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near318 : Good 2 1904343303499 102742794002400 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 1904343303499 102742794002400 73 1411 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1904343303499 102742794002400 1411 2155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1904343303499 102742794002400 2155 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near319 : Good 2 27577278547 1486987435200 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 27577278547 1486987435200 75 1021 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27577278547 1486987435200 1021 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near320 : Good 2 2013141333931 108570177194400 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 2013141333931 108570177194400 75 1339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2013141333931 108570177194400 1339 NB (by decide +kernel) rfl (by decide)))

private theorem near321 : Good 2 29843904181 1607553984000 81 NB :=
  (chkN_sound [] sk_nil 2 29843904181 1607553984000 81 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 2992323607819 160976437072800 91 NB :=
  (chkN_sound [] sk_nil 2 2992323607819 160976437072800 91 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 38154864839 2049631329600 103 NB :=
  (chkN_sound [] sk_nil 2 38154864839 2049631329600 103 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 3853641348739 207032858714400 103 NB :=
  (chkN_sound [] sk_nil 2 3853641348739 207032858714400 103 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 389217776222639 20910338824579200 103 NB :=
  (chkN_sound [] sk_nil 2 389217776222639 20910338824579200 103 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 4007771891851 215271572882400 105 NB :=
  (chkN_sound [] sk_nil 2 4007771891851 215271572882400 105 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 49487993009 2652464073600 133 NB :=
  (chkN_sound [] sk_nil 2 49487993009 2652464073600 133 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 6482927084179 347492888066400 133 NB :=
  (chkN_sound [] sk_nil 2 6482927084179 347492888066400 133 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 849263448027449 45521588431123200 133 NB :=
  (chkN_sound [] sk_nil 2 849263448027449 45521588431123200 133 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 51754618643 2773030622400 139 NB :=
  (chkN_sound [] sk_nil 2 51754618643 2773030622400 139 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 971382437310467 52049784782448000 139 NB :=
  (chkN_sound [] sk_nil 2 971382437310467 52049784782448000 139 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 56287869911 3014163720000 151 NB :=
  (chkN_sound [] sk_nil 2 56287869911 3014163720000 151 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near333 : Good 3 377770939 20094424800 21 NB :=
  (good_split (chkN_sound [(2, 25310652913, 1366420886400, 69), (2, 1904343303499, 102742794002400, 73), (2, 27577278547, 1486987435200, 75), (2, 2013141333931, 108570177194400, 75), (2, 29843904181, 1607553984000, 81), (2, 2992323607819, 160976437072800, 91), (2, 38154864839, 2049631329600, 103), (2, 3853641348739, 207032858714400, 103), (2, 389217776222639, 20910338824579200, 103), (2, 4007771891851, 215271572882400, 105)] (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 sk_nil)))))))))) 3 377770939 20094424800 21 105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 49487993009, 2652464073600, 133), (2, 6482927084179, 347492888066400, 133), (2, 849263448027449, 45521588431123200, 133), (2, 51754618643, 2773030622400, 139), (2, 971382437310467, 52049784782448000, 139), (2, 56287869911, 3014163720000, 151)] (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 sk_nil)))))) 3 377770939 20094424800 105 151 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 377770939 20094424800 151 NB (by decide +kernel) rfl (by decide))))

private theorem near334 : Good 2 73219185626041 3943975958509320 103 NB :=
  (chkN_sound [] sk_nil 2 73219185626041 3943975958509320 103 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 123175614599401 6619739517664920 133 NB :=
  (chkN_sound [] sk_nil 2 123175614599401 6619739517664920 133 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 1126890711037 60482209205520 159 NB :=
  (chkN_sound [] sk_nil 2 1126890711037 60482209205520 159 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 1169956598083 62779001960160 165 NB :=
  (chkN_sound [] sk_nil 2 1169956598083 62779001960160 165 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 200177420637649 10740185719489080 169 NB :=
  (chkN_sound [] sk_nil 2 200177420637649 10740185719489080 169 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 214819822233289 11523392048821320 175 NB :=
  (chkN_sound [] sk_nil 2 214819822233289 11523392048821320 175 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 1385286033313 74262965733360 195 NB :=
  (chkN_sound [] sk_nil 2 1385286033313 74262965733360 195 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 1428351920359 76559758488000 201 NB :=
  (chkN_sound [] sk_nil 2 1428351920359 76559758488000 201 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 1514483694451 81153343997280 213 NB :=
  (chkN_sound [] sk_nil 2 1514483694451 81153343997280 213 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 1643681355589 88043722261200 231 NB :=
  (chkN_sound [] sk_nil 2 1643681355589 88043722261200 231 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near344 : Good 3 7177647841 382798792440 21 NB :=
  (good_split (chkN_sound [(2, 73219185626041, 3943975958509320, 103), (2, 123175614599401, 6619739517664920, 133), (2, 1126890711037, 60482209205520, 159), (2, 1169956598083, 62779001960160, 165), (2, 200177420637649, 10740185719489080, 169), (2, 214819822233289, 11523392048821320, 175), (2, 1385286033313, 74262965733360, 195), (2, 1428351920359, 76559758488000, 201), (2, 1514483694451, 81153343997280, 213), (2, 1643681355589, 88043722261200, 231)] (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 sk_nil)))))))))) 3 7177647841 382798792440 21 231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7177647841 382798792440 231 NB (by decide +kernel) rfl (by decide)))

private theorem near345 : Good 2 13773906206879 741966541315200 103 NB :=
  (chkN_sound [] sk_nil 2 13773906206879 741966541315200 103 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 14864908678711 800159995536000 111 NB :=
  (chkN_sound [] sk_nil 2 14864908678711 800159995536000 111 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 18683417330123 1003837085308800 139 NB :=
  (chkN_sound [] sk_nil 2 18683417330123 1003837085308800 139 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 20319921037871 1091127266640000 151 NB :=
  (chkN_sound [] sk_nil 2 20319921037871 1091127266640000 151 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 21410923509703 1149320720860800 159 NB :=
  (chkN_sound [] sk_nil 2 21410923509703 1149320720860800 159 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 22229175363577 1192965811526400 165 NB :=
  (chkN_sound [] sk_nil 2 22229175363577 1192965811526400 165 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 23592928453367 1265707629302400 175 NB :=
  (chkN_sound [] sk_nil 2 23592928453367 1265707629302400 175 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 26047684014989 1396642901299200 193 NB :=
  (chkN_sound [] sk_nil 2 26047684014989 1396642901299200 193 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 26320434632947 1411191264854400 195 NB :=
  (chkN_sound [] sk_nil 2 26320434632947 1411191264854400 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near354 : Good 3 136375308979 7274181777600 21 NB :=
  (good_split (chkN_sound [(2, 13773906206879, 741966541315200, 103), (2, 14864908678711, 800159995536000, 111), (2, 18683417330123, 1003837085308800, 139), (2, 20319921037871, 1091127266640000, 151), (2, 21410923509703, 1149320720860800, 159), (2, 22229175363577, 1192965811526400, 165), (2, 23592928453367, 1265707629302400, 175), (2, 26047684014989, 1396642901299200, 193), (2, 26320434632947, 1411191264854400, 195)] (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 sk_nil))))))))) 3 136375308979 7274181777600 21 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 136375308979 7274181777600 201 NB (by decide +kernel) rfl (by decide)))

private theorem near355 : Good 2 386078499719549 20731568774346000 151 NB :=
  (chkN_sound [] sk_nil 2 386078499719549 20731568774346000 151 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 406807546684357 21837252442311120 159 NB :=
  (chkN_sound [] sk_nil 2 406807546684357 21837252442311120 159 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 422354331907963 22666515193284960 165 NB :=
  (chkN_sound [] sk_nil 2 422354331907963 22666515193284960 165 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 448265640613973 24048619778241360 175 NB :=
  (chkN_sound [] sk_nil 2 448265640613973 24048619778241360 175 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 494905996284791 26536408031162880 193 NB :=
  (chkN_sound [] sk_nil 2 494905996284791 26536408031162880 193 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 500088258025993 26812828948154160 195 NB :=
  (chkN_sound [] sk_nil 2 500088258025993 26812828948154160 195 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 515635043249599 27642091699128000 201 NB :=
  (chkN_sound [] sk_nil 2 515635043249599 27642091699128000 201 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 546728613696811 29300617201075680 213 NB :=
  (chkN_sound [] sk_nil 2 546728613696811 29300617201075680 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near363 : Good 3 2591130870601 138210458495640 21 NB :=
  (good_split (chkN_sound [(2, 386078499719549, 20731568774346000, 151), (2, 406807546684357, 21837252442311120, 159), (2, 422354331907963, 22666515193284960, 165), (2, 448265640613973, 24048619778241360, 175), (2, 494905996284791, 26536408031162880, 193), (2, 500088258025993, 26812828948154160, 195), (2, 515635043249599, 27642091699128000, 201), (2, 546728613696811, 29300617201075680, 213)] (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 sk_nil)))))))) 3 2591130870601 138210458495640 21 215 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2591130870601 138210458495640 215 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near364 : Good 2 19663971509 1060985629440 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 19663971509 1060985629440 45 1525 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 19663971509 1060985629440 1525 NB (by decide +kernel) rfl (by decide)))

private theorem near365 : Good 2 36358683320141 1962823414464000 45 NB :=
  (chkN_sound [] sk_nil 2 36358683320141 1962823414464000 45 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 1010179373567 54423740128320 49 NB :=
  (chkN_sound [] sk_nil 2 1010179373567 54423740128320 49 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 33383021399 1784384922240 75 NB :=
  (chkN_sound [] sk_nil 2 33383021399 1784384922240 75 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 36126831377 1929064780800 81 NB :=
  (chkN_sound [] sk_nil 2 36126831377 1929064780800 81 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 225467554623857 12041222361753600 81 NB :=
  (chkN_sound [] sk_nil 2 225467554623857 12041222361753600 81 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 3150351156407 168142108956480 85 NB :=
  (chkN_sound [] sk_nil 2 3150351156407 168142108956480 85 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 3622286472623 193171724487360 91 NB :=
  (chkN_sound [] sk_nil 2 3622286472623 193171724487360 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near372 : Good 3 457301663 24113309760 25 NB :=
  (good_split (chkN_sound [(2, 19663971509, 1060985629440, 45), (2, 36358683320141, 1962823414464000, 45), (2, 1010179373567, 54423740128320, 49), (2, 33383021399, 1784384922240, 75), (2, 36126831377, 1929064780800, 81), (2, 225467554623857, 12041222361753600, 81), (2, 3150351156407, 168142108956480, 85), (2, 3622286472623, 193171724487360, 91)] (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 sk_nil)))))))) 3 457301663 24113309760 25 107 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 457301663 24113309760 107 NB (by decide +kernel) rfl (by decide)))

private theorem near373 : Good 3 241912579727 12780054172800 25 NB :=
  (chkN_sound [] sk_nil 3 241912579727 12780054172800 25 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 439555157363959 23515380055651200 81 NB :=
  (chkN_sound [] sk_nil 2 439555157363959 23515380055651200 81 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 606474837375589 32333647576520400 111 NB :=
  (chkN_sound [] sk_nil 2 606474837375589 32333647576520400 111 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 628730794710473 33509416579302960 115 NB :=
  (chkN_sound [] sk_nil 2 628730794710473 33509416579302960 115 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 706626645382567 37624608089041920 129 NB :=
  (chkN_sound [] sk_nil 2 706626645382567 37624608089041920 129 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 3 5563989333721 293942250695640 25 NB :=
  (chkN_sound [(2, 439555157363959, 23515380055651200, 81), (2, 606474837375589, 32333647576520400, 111), (2, 628730794710473, 33509416579302960, 115), (2, 706626645382567, 37624608089041920, 129)] (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 sk_nil)))) 3 5563989333721 293942250695640 25 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 1036106389591 55396310288640 43 NB :=
  (chkN_sound [] sk_nil 2 1036106389591 55396310288640 43 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 26503613773 1414647505920 45 NB :=
  (chkN_sound [] sk_nil 2 26503613773 1414647505920 45 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 1139655392239 60861993834240 45 NB :=
  (chkN_sound [] sk_nil 2 1139655392239 60861993834240 45 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 49005181866277 2617097885952000 45 NB :=
  (chkN_sound [] sk_nil 2 49005181866277 2617097885952000 45 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 28969066217 1543251824640 49 NB :=
  (chkN_sound [] sk_nil 2 28969066217 1543251824640 49 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 1361546112199 72564986837760 49 NB :=
  (chkN_sound [] sk_nil 2 1361546112199 72564986837760 49 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 4863401416446391 258566088175169280 55 NB :=
  (chkN_sound [] sk_nil 2 4863401416446391 258566088175169280 55 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 36365423549 1929064780800 61 NB :=
  (chkN_sound [] sk_nil 2 36365423549 1929064780800 61 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 2145559989391 113846973146880 61 NB :=
  (chkN_sound [] sk_nil 2 2145559989391 113846973146880 61 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 126588039374069 6717003566745600 61 NB :=
  (chkN_sound [] sk_nil 2 126588039374069 6717003566745600 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near389 : Good 3 616363111 32151079680 33 NB :=
  (good_split (chkN_sound [(2, 1036106389591, 55396310288640, 43), (2, 26503613773, 1414647505920, 45), (2, 1139655392239, 60861993834240, 45), (2, 49005181866277, 2617097885952000, 45), (2, 28969066217, 1543251824640, 49), (2, 1361546112199, 72564986837760, 49), (2, 4863401416446391, 258566088175169280, 55), (2, 36365423549, 1929064780800, 61), (2, 2145559989391, 113846973146880, 61), (2, 126588039374069, 6717003566745600, 61)] (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 sk_nil)))))))))) 3 616363111 32151079680 33 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 616363111 32151079680 61 NB (by decide +kernel) rfl (by decide)))

private theorem near390 : Good 2 1280186181547 67842797009760 69 NB :=
  (chkN_sound [] sk_nil 2 1280186181547 67842797009760 69 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 96319679719081 5101179722219160 73 NB :=
  (chkN_sound [] sk_nil 2 96319679719081 5101179722219160 73 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 1394829720193 73828926157680 75 NB :=
  (chkN_sound [] sk_nil 2 1394829720193 73828926157680 75 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 1509473258839 79815055305600 81 NB :=
  (chkN_sound [] sk_nil 2 1509473258839 79815055305600 81 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 131629889622049 6956879758074360 85 NB :=
  (chkN_sound [] sk_nil 2 131629889622049 6956879758074360 85 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 3 19107256441 997688191320 33 NB :=
  (chkN_sound [(2, 1280186181547, 67842797009760, 69), (2, 96319679719081, 5101179722219160, 73), (2, 1394829720193, 73828926157680, 75), (2, 1509473258839, 79815055305600, 81), (2, 131629889622049, 6956879758074360, 85)] (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 sk_nil))))) 3 19107256441 997688191320 33 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 3 18362073439801 958810502938200 33 NB :=
  (chkN_sound [] sk_nil 3 18362073439801 958810502938200 33 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 221259067067311 11656936581878400 69 NB :=
  (chkN_sound [] sk_nil 2 221259067067311 11656936581878400 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near398 : Good 3 735659197 38179407120 39 NB :=
  (good_split (chkN_sound [(2, 221259067067311, 11656936581878400, 69)] (sk_cons near397 sk_nil) 3 735659197 38179407120 39 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 735659197 38179407120 69 NB (by decide +kernel) rfl (by decide)))

private theorem near399 : Good 3 1007117440693 52305787754400 39 NB :=
  (chkN_sound [] sk_nil 3 1007117440693 52305787754400 39 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 3 33422786761 1731134696520 43 NB :=
  (chkN_sound [] sk_nil 3 33422786761 1731134696520 43 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 3 1580812318267 81784308936000 45 NB :=
  (chkN_sound [] sk_nil 3 1580812318267 81784308936000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near402 : Good 4 19882681 1004721240 17 NB :=
  (good_split (chkN_sound [(3, 5746094809, 308449420680, 19), (3, 1660621399801, 89159967558840, 19), (3, 377770939, 20094424800, 21), (3, 7177647841, 382798792440, 21), (3, 136375308979, 7274181777600, 21), (3, 2591130870601, 138210458495640, 21), (3, 457301663, 24113309760, 25), (3, 241912579727, 12780054172800, 25), (3, 5563989333721, 293942250695640, 25), (3, 616363111, 32151079680, 33), (3, 19107256441, 997688191320, 33), (3, 18362073439801, 958810502938200, 33)] (sk_cons near315 (sk_cons near316 (sk_cons near333 (sk_cons near344 (sk_cons near354 (sk_cons near363 (sk_cons near372 (sk_cons near373 (sk_cons near378 (sk_cons near389 (sk_cons near395 (sk_cons near396 sk_nil)))))))))))) 4 19882681 1004721240 17 33 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 735659197, 38179407120, 39), (3, 1007117440693, 52305787754400, 39), (3, 33422786761, 1731134696520, 43), (3, 1580812318267, 81784308936000, 45)] (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 sk_nil)))) 4 19882681 1004721240 33 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 19882681 1004721240 47 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near403 : Good 2 7254613699151 391391432017920 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 7254613699151 391391432017920 129 1513 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7254613699151 391391432017920 1513 NB (by decide +kernel) rfl (by decide)))

private theorem near404 : Good 2 8625564319463 464777325521280 153 NB :=
  (chkN_sound [] sk_nil 2 8625564319463 464777325521280 153 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 8968301974541 483123798897120 159 NB :=
  (chkN_sound [] sk_nil 2 8968301974541 483123798897120 159 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 9311039629619 501470272272960 165 NB :=
  (chkN_sound [] sk_nil 2 9311039629619 501470272272960 165 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 12052940870243 648242059279680 213 NB :=
  (chkN_sound [] sk_nil 2 12052940870243 648242059279680 213 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 13081153835477 703281479407200 231 NB :=
  (chkN_sound [] sk_nil 2 13081153835477 703281479407200 231 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 13766629145633 739974426158880 243 NB :=
  (chkN_sound [] sk_nil 2 13766629145633 739974426158880 243 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 16165792731179 868399739789760 285 NB :=
  (chkN_sound [] sk_nil 2 16165792731179 868399739789760 285 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 16508530386257 886746213165600 291 NB :=
  (chkN_sound [] sk_nil 2 16508530386257 886746213165600 291 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 17879481006569 960132106668960 315 NB :=
  (chkN_sound [] sk_nil 2 17879481006569 960132106668960 315 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 3 57122942513 3057745562640 19 NB :=
  (good_split (chkN_sound [(2, 7254613699151, 391391432017920, 129), (2, 8625564319463, 464777325521280, 153), (2, 8968301974541, 483123798897120, 159), (2, 9311039629619, 501470272272960, 165), (2, 12052940870243, 648242059279680, 213), (2, 13081153835477, 703281479407200, 231), (2, 13766629145633, 739974426158880, 243), (2, 16165792731179, 868399739789760, 285), (2, 16508530386257, 886746213165600, 291), (2, 17879481006569, 960132106668960, 315)] (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 sk_nil)))))))))) 3 57122942513 3057745562640 19 315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 57122942513 3057745562640 315 NB (by decide +kernel) rfl (by decide)))

private theorem near414 : Good 2 222379615203109 11994856343222800 231 NB :=
  (chkN_sound [] sk_nil 2 222379615203109 11994856343222800 231 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 232090515430319 12516371836406400 241 NB :=
  (chkN_sound [] sk_nil 2 232090515430319 12516371836406400 241 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 234032695475761 12620674935043120 243 NB :=
  (chkN_sound [] sk_nil 2 234032695475761 12620674935043120 243 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 249570135839297 13455099724136880 259 NB :=
  (chkN_sound [] sk_nil 2 249570135839297 13455099724136880 259 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 255396675975623 13768009020047040 265 NB :=
  (chkN_sound [] sk_nil 2 255396675975623 13768009020047040 265 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 268991936293717 14498130710504080 279 NB :=
  (chkN_sound [] sk_nil 2 268991936293717 14498130710504080 279 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 272876296384601 14706736907777520 283 NB :=
  (chkN_sound [] sk_nil 2 272876296384601 14706736907777520 283 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 274818476430043 14811040006414240 285 NB :=
  (chkN_sound [] sk_nil 2 274818476430043 14811040006414240 285 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 280645016566369 15123949302324400 291 NB :=
  (chkN_sound [] sk_nil 2 280645016566369 15123949302324400 291 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 307835537202557 16584192683238480 319 NB :=
  (chkN_sound [] sk_nil 2 307835537202557 16584192683238480 319 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near424 : Good 3 971090022721 52151549318360 19 NB :=
  (good_split (chkN_sound [(2, 222379615203109, 11994856343222800, 231), (2, 232090515430319, 12516371836406400, 241), (2, 234032695475761, 12620674935043120, 243), (2, 249570135839297, 13455099724136880, 259), (2, 255396675975623, 13768009020047040, 265), (2, 268991936293717, 14498130710504080, 279), (2, 272876296384601, 14706736907777520, 283), (2, 274818476430043, 14811040006414240, 285), (2, 280645016566369, 15123949302324400, 291), (2, 307835537202557, 16584192683238480, 319)] (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 sk_nil)))))))))) 3 971090022721 52151549318360 19 319 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 971090022721 52151549318360 319 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near425 : Good 2 4532873497061 244619645011200 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 4532873497061 244619645011200 73 1697 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4532873497061 244619645011200 1697 2673 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4532873497061 244619645011200 2673 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near426 : Good 2 4660560074443 251414635150400 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 4660560074443 251414635150400 75 1299 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4660560074443 251414635150400 1299 NB (by decide +kernel) rfl (by decide)))

private theorem near427 : Good 2 5043619806589 271799605568000 81 NB :=
  (chkN_sound [] sk_nil 2 5043619806589 271799605568000 81 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 6448172157791 346544497099200 103 NB :=
  (chkN_sound [] sk_nil 2 6448172157791 346544497099200 103 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 651265387936891 35004391702088800 103 NB :=
  (chkN_sound [] sk_nil 2 651265387936891 35004391702088800 103 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 677313449722819 36397364680624800 105 NB :=
  (chkN_sound [] sk_nil 2 677313449722819 36397364680624800 105 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 6958918467319 373724457656000 111 NB :=
  (chkN_sound [] sk_nil 2 6958918467319 373724457656000 111 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 8108097663757 434879368908800 129 NB :=
  (chkN_sound [] sk_nil 2 8108097663757 434879368908800 129 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 1029728403297139 55233077346487200 129 NB :=
  (chkN_sound [] sk_nil 2 1029728403297139 55233077346487200 129 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 8363470818521 448469349187200 133 NB :=
  (chkN_sound [] sk_nil 2 8363470818521 448469349187200 133 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 1095614677226251 58752882238592800 133 NB :=
  (chkN_sound [] sk_nil 2 1095614677226251 58752882238592800 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near436 : Good 3 63843288691 3397495069600 21 NB :=
  (good_split (chkN_sound [(2, 4532873497061, 244619645011200, 73), (2, 4660560074443, 251414635150400, 75), (2, 5043619806589, 271799605568000, 81), (2, 6448172157791, 346544497099200, 103), (2, 651265387936891, 35004391702088800, 103), (2, 677313449722819, 36397364680624800, 105), (2, 6958918467319, 373724457656000, 111), (2, 8108097663757, 434879368908800, 129), (2, 1029728403297139, 55233077346487200, 129), (2, 8363470818521, 448469349187200, 133), (2, 1095614677226251, 58752882238592800, 133)] (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 sk_nil))))))))))) 3 63843288691 3397495069600 21 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 63843288691 3397495069600 133 NB (by decide +kernel) rfl (by decide)))

private theorem near437 : Good 2 158905945551899 8543341102016160 133 NB :=
  (chkN_sound [] sk_nil 2 158905945551899 8543341102016160 133 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 166184080462673 8931674788471440 139 NB :=
  (chkN_sound [] sk_nil 2 166184080462673 8931674788471440 139 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 180740350284221 9708342161382000 151 NB :=
  (chkN_sound [] sk_nil 2 180740350284221 9708342161382000 151 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 190444530165253 10226120409989040 159 NB :=
  (chkN_sound [] sk_nil 2 190444530165253 10226120409989040 159 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 197722665076027 10614454096444320 165 NB :=
  (chkN_sound [] sk_nil 2 197722665076027 10614454096444320 165 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 231687294659639 12426677966568960 193 NB :=
  (chkN_sound [] sk_nil 2 231687294659639 12426677966568960 193 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 234113339629897 12556122528720720 195 NB :=
  (chkN_sound [] sk_nil 2 234113339629897 12556122528720720 195 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 241391474540671 12944456215176000 201 NB :=
  (chkN_sound [] sk_nil 2 241391474540671 12944456215176000 201 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 255947744362219 13721123588086560 213 NB :=
  (chkN_sound [] sk_nil 2 255947744362219 13721123588086560 213 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 277782149094541 14886124647452400 231 NB :=
  (chkN_sound [] sk_nil 2 277782149094541 14886124647452400 231 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near447 : Good 3 1213022485129 64722281075880 21 NB :=
  (good_split (chkN_sound [(2, 158905945551899, 8543341102016160, 133), (2, 166184080462673, 8931674788471440, 139), (2, 180740350284221, 9708342161382000, 151), (2, 190444530165253, 10226120409989040, 159), (2, 197722665076027, 10614454096444320, 165), (2, 231687294659639, 12426677966568960, 193), (2, 234113339629897, 12556122528720720, 195), (2, 241391474540671, 12944456215176000, 201), (2, 255947744362219, 13721123588086560, 213), (2, 277782149094541, 14886124647452400, 231)] (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 sk_nil)))))))))) 3 1213022485129 64722281075880 21 231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1213022485129 64722281075880 231 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near448 : Good 2 3323211185021 179387739674880 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 3323211185021 179387739674880 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3323211185021 179387739674880 1765 3053 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3323211185021 179387739674880 3053 NB (by decide +kernel) rfl (by decide))))

private theorem near449 : Good 2 3632347109209 195695716008960 49 NB :=
  (chkN_sound [] sk_nil 2 3632347109209 195695716008960 49 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 4714322843867 252773633178240 63 NB :=
  (chkN_sound [] sk_nil 2 4714322843867 252773633178240 63 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 5178026730149 277235597679360 69 NB :=
  (chkN_sound [] sk_nil 2 5178026730149 277235597679360 69 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 5641730616431 301697562180480 75 NB :=
  (chkN_sound [] sk_nil 2 5641730616431 301697562180480 75 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 411846334999463 22027999033258560 75 NB :=
  (chkN_sound [] sk_nil 2 411846334999463 22027999033258560 75 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 6105434502713 326159526681600 81 NB :=
  (chkN_sound [] sk_nil 2 6105434502713 326159526681600 81 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 532409345432783 28428879744384960 85 NB :=
  (chkN_sound [] sk_nil 2 532409345432783 28428879744384960 85 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 612166413873287 32660799603078720 91 NB :=
  (chkN_sound [] sk_nil 2 612166413873287 32660799603078720 91 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 727164977671223 38759982752024640 99 NB :=
  (chkN_sound [] sk_nil 2 727164977671223 38759982752024640 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near458 : Good 3 77283981047 4076994083520 25 NB :=
  (good_split (chkN_sound [(2, 3323211185021, 179387739674880, 45), (2, 3632347109209, 195695716008960, 49), (2, 4714322843867, 252773633178240, 63), (2, 5178026730149, 277235597679360, 69), (2, 5641730616431, 301697562180480, 75), (2, 411846334999463, 22027999033258560, 75), (2, 6105434502713, 326159526681600, 81), (2, 532409345432783, 28428879744384960, 85), (2, 612166413873287, 32660799603078720, 91), (2, 727164977671223, 38759982752024640, 99)] (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 sk_nil)))))))))) 3 77283981047 4076994083520 25 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 77283981047 4076994083520 99 NB (by decide +kernel) rfl (by decide)))

private theorem near459 : Good 2 4895772190673 260927621345280 49 NB :=
  (chkN_sound [] sk_nil 2 4895772190673 260927621345280 49 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 230101292961631 12269034195339520 49 NB :=
  (chkN_sound [] sk_nil 2 230101292961631 12269034195339520 49 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 6145756579781 326159526681600 61 NB :=
  (chkN_sound [] sk_nil 2 6145756579781 326159526681600 61 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 362599638207079 19248848066325760 61 NB :=
  (chkN_sound [] sk_nil 2 362599638207079 19248848066325760 61 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 6979079505853 369647463572480 69 NB :=
  (chkN_sound [] sk_nil 2 6979079505853 369647463572480 69 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 525097608791119 27794227665383680 73 NB :=
  (chkN_sound [] sk_nil 2 525097608791119 27794227665383680 73 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 7604071700407 402263416240640 75 NB :=
  (chkN_sound [] sk_nil 2 7604071700407 402263416240640 75 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 555097234129711 29370665377678080 75 NB :=
  (chkN_sound [] sk_nil 2 555097234129711 29370665377678080 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near467 : Good 3 104165365759 5435992111360 33 NB :=
  (good_split (chkN_sound [(2, 4895772190673, 260927621345280, 49), (2, 230101292961631, 12269034195339520, 49), (2, 6145756579781, 326159526681600, 61), (2, 362599638207079, 19248848066325760, 61), (2, 6979079505853, 369647463572480, 69), (2, 525097608791119, 27794227665383680, 73), (2, 7604071700407, 402263416240640, 75), (2, 555097234129711, 29370665377678080, 75)] (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 sk_nil)))))))) 3 104165365759 5435992111360 33 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 104165365759 5435992111360 77 NB (by decide +kernel) rfl (by decide)))

private theorem near468 : Good 3 3229126338529 168685630205640 33 NB :=
  (chkN_sound [] sk_nil 3 3229126338529 168685630205640 33 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 3 124326404293 6455240632240 39 NB :=
  (chkN_sound [] sk_nil 3 124326404293 6455240632240 39 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 3 144487442827 7474489153120 45 NB :=
  (chkN_sound [] sk_nil 3 144487442827 7474489153120 45 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 3 157928135183 8153988167040 49 NB :=
  (chkN_sound [] sk_nil 3 157928135183 8153988167040 49 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 3 7422622353601 383407318604360 49 NB :=
  (chkN_sound [] sk_nil 3 7422622353601 383407318604360 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near473 : Good 4 3360173089 169874753480 17 NB :=
  (good_split (chkN_sound [(3, 57122942513, 3057745562640, 19), (3, 971090022721, 52151549318360, 19), (3, 63843288691, 3397495069600, 21), (3, 1213022485129, 64722281075880, 21), (3, 77283981047, 4076994083520, 25), (3, 104165365759, 5435992111360, 33), (3, 3229126338529, 168685630205640, 33), (3, 124326404293, 6455240632240, 39), (3, 144487442827, 7474489153120, 45), (3, 157928135183, 8153988167040, 49), (3, 7422622353601, 383407318604360, 49)] (sk_cons near413 (sk_cons near424 (sk_cons near436 (sk_cons near447 (sk_cons near458 (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 (sk_cons near471 (sk_cons near472 sk_nil))))))))))) 4 3360173089 169874753480 17 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3360173089 169874753480 49 NB (by decide +kernel) rfl (by decide)))

private theorem near474 : Good 3 10789515788779 574178204040800 21 NB :=
  (chkN_sound [] sk_nil 3 10789515788779 574178204040800 21 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 1319160272491243 70279412174593920 103 NB :=
  (chkN_sound [] sk_nil 2 1319160272491243 70279412174593920 103 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 1423648214866787 75791522933385600 111 NB :=
  (chkN_sound [] sk_nil 2 1423648214866787 75791522933385600 111 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 1475892186054559 78547578312781440 115 NB :=
  (chkN_sound [] sk_nil 2 1475892186054559 78547578312781440 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near478 : Good 3 13060992796943 689013844848960 25 NB :=
  (good_split (chkN_sound [(2, 1319160272491243, 70279412174593920, 103), (2, 1423648214866787, 75791522933385600, 111), (2, 1475892186054559, 78547578312781440, 115)] (sk_cons near475 (sk_cons near476 (sk_cons near477 sk_nil))) 3 13060992796943 689013844848960 25 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13060992796943 689013844848960 125 NB (by decide +kernel) rfl (by decide)))

private theorem near479 : Good 3 17603946813271 918685126465280 33 NB :=
  (chkN_sound [] sk_nil 3 17603946813271 918685126465280 33 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 4 567869252041 28708910202040 17 NB :=
  (chkN_sound [(3, 10789515788779, 574178204040800, 21), (3, 13060992796943, 689013844848960, 25), (3, 17603946813271, 918685126465280, 33)] (sk_cons near474 (sk_cons near478 (sk_cons near479 sk_nil))) 4 567869252041 28708910202040 17 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 4 95969903594929 4851805901008680 17 NB :=
  (chkN_sound [] sk_nil 4 95969903594929 4851805901008680 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near482 : Good 2 6958520813699 375691785408000 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 6958520813699 375691785408000 175 1895 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6958520813699 375691785408000 1895 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near483 : Good 2 7682528759633 414556452864000 193 NB :=
  (good_split (chkN_sound [] sk_nil 2 7682528759633 414556452864000 193 1671 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7682528759633 414556452864000 1671 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near484 : Good 2 7762974086959 418874749248000 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 7762974086959 418874749248000 195 1539 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7762974086959 418874749248000 1539 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near485 : Good 2 8004310068937 431829638400000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 8004310068937 431829638400000 201 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8004310068937 431829638400000 1449 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near486 : Good 2 8486982032893 457739416704000 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 8486982032893 457739416704000 213 1309 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8486982032893 457739416704000 1309 NB (by decide +kernel) rfl (by decide)))

private theorem near487 : Good 2 9130544651501 492285787776000 229 NB :=
  (chkN_sound [] sk_nil 2 9130544651501 492285787776000 229 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near488 : Good 2 9210989978827 496604084160000 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 9210989978827 496604084160000 231 1219 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9210989978827 496604084160000 1219 NB (by decide +kernel) rfl (by decide)))

private theorem near489 : Good 2 9613216615457 518195566080000 241 NB :=
  (chkN_sound [] sk_nil 2 9613216615457 518195566080000 241 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 9693661942783 522513862464000 243 NB :=
  (chkN_sound [] sk_nil 2 9693661942783 522513862464000 243 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 10337224561391 557060233536000 259 NB :=
  (chkN_sound [] sk_nil 2 10337224561391 557060233536000 259 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 10578560543369 570015122688000 265 NB :=
  (chkN_sound [] sk_nil 2 10578560543369 570015122688000 265 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 11141677834651 600243197376000 279 NB :=
  (chkN_sound [] sk_nil 2 11141677834651 600243197376000 279 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 11302568489303 608879790144000 283 NB :=
  (chkN_sound [] sk_nil 2 11302568489303 608879790144000 283 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 11383013816629 613198086528000 285 NB :=
  (chkN_sound [] sk_nil 2 11383013816629 613198086528000 285 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 11624349798607 626152975680000 291 NB :=
  (chkN_sound [] sk_nil 2 11624349798607 626152975680000 291 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 12589693726519 677972532288000 315 NB :=
  (chkN_sound [] sk_nil 2 12589693726519 677972532288000 315 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 13957264291061 751383570816000 349 NB :=
  (chkN_sound [] sk_nil 2 13957264291061 751383570816000 349 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 14198600273039 764338459968000 355 NB :=
  (chkN_sound [] sk_nil 2 14198600273039 764338459968000 355 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 14520381582343 781611645504000 363 NB :=
  (chkN_sound [] sk_nil 2 14520381582343 781611645504000 363 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 14761717564321 794566534656000 369 NB :=
  (chkN_sound [] sk_nil 2 14761717564321 794566534656000 369 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 16451069438167 885250758720000 411 NB :=
  (chkN_sound [] sk_nil 2 16451069438167 885250758720000 411 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 2 16933741402123 911160537024000 423 NB :=
  (chkN_sound [] sk_nil 2 16933741402123 911160537024000 423 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 17577304020731 945706908096000 439 NB :=
  (chkN_sound [] sk_nil 2 17577304020731 945706908096000 439 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 17657749348057 950025204480000 441 NB :=
  (chkN_sound [] sk_nil 2 17657749348057 950025204480000 441 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 17818640002709 958661797248000 445 NB :=
  (chkN_sound [] sk_nil 2 17818640002709 958661797248000 445 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 18381757293991 988889871936000 459 NB :=
  (chkN_sound [] sk_nil 2 18381757293991 988889871936000 459 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 2 18623093275969 1001844761088000 465 NB :=
  (chkN_sound [] sk_nil 2 18623093275969 1001844761088000 465 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 2 19266655894577 1036391132160000 481 NB :=
  (chkN_sound [] sk_nil 2 19266655894577 1036391132160000 481 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 2 19588437203881 1053664317696000 489 NB :=
  (chkN_sound [] sk_nil 2 19588437203881 1053664317696000 489 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 2 19749327858533 1062300910464000 493 NB :=
  (chkN_sound [] sk_nil 2 19749327858533 1062300910464000 493 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near512 : Good 3 40222663663 2159148192000 19 NB :=
  (good_split (chkN_sound [(2, 6958520813699, 375691785408000, 175), (2, 7682528759633, 414556452864000, 193), (2, 7762974086959, 418874749248000, 195), (2, 8004310068937, 431829638400000, 201), (2, 8486982032893, 457739416704000, 213), (2, 9130544651501, 492285787776000, 229), (2, 9210989978827, 496604084160000, 231), (2, 9613216615457, 518195566080000, 241), (2, 9693661942783, 522513862464000, 243), (2, 10337224561391, 557060233536000, 259)] (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 (sk_cons near486 (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 sk_nil)))))))))) 3 40222663663 2159148192000 19 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 10578560543369, 570015122688000, 265), (2, 11141677834651, 600243197376000, 279), (2, 11302568489303, 608879790144000, 283), (2, 11383013816629, 613198086528000, 285), (2, 11624349798607, 626152975680000, 291), (2, 12589693726519, 677972532288000, 315), (2, 13957264291061, 751383570816000, 349), (2, 14198600273039, 764338459968000, 355), (2, 14520381582343, 781611645504000, 363), (2, 14761717564321, 794566534656000, 369)] (sk_cons near492 (sk_cons near493 (sk_cons near494 (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 sk_nil)))))))))) 3 40222663663 2159148192000 259 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 16451069438167, 885250758720000, 411), (2, 16933741402123, 911160537024000, 423), (2, 17577304020731, 945706908096000, 439), (2, 17657749348057, 950025204480000, 441), (2, 17818640002709, 958661797248000, 445), (2, 18381757293991, 988889871936000, 459), (2, 18623093275969, 1001844761088000, 465), (2, 19266655894577, 1036391132160000, 481), (2, 19588437203881, 1053664317696000, 489), (2, 19749327858533, 1062300910464000, 493)] (sk_cons near502 (sk_cons near503 (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 (sk_cons near508 (sk_cons near509 (sk_cons near510 (sk_cons near511 sk_nil)))))))))) 3 40222663663 2159148192000 369 493 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40222663663 2159148192000 493 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near513 : Good 2 177174570391 9564956160000 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 177174570391 9564956160000 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 177174570391 9564956160000 1789 3509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 177174570391 9564956160000 3509 4461 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 177174570391 9564956160000 4461 5245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 177174570391 9564956160000 5245 5993 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 177174570391 9564956160000 5993 6753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 177174570391 9564956160000 6753 7509 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 177174570391 9564956160000 7509 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near514 : Good 2 13330403124493 719200306560000 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 13330403124493 719200306560000 73 1413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 13330403124493 719200306560000 1413 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near515 : Good 2 193040949829 10408922880000 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 193040949829 10408922880000 75 1183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 193040949829 10408922880000 1183 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near516 : Good 2 14091989337517 759992031360000 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 14091989337517 759992031360000 75 1339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14091989337517 759992031360000 1339 NB (by decide +kernel) rfl (by decide)))

private theorem near517 : Good 2 208907329267 11252889600000 81 NB :=
  (chkN_sound [] sk_nil 2 208907329267 11252889600000 81 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 2 267084053873 14347434240000 103 NB :=
  (chkN_sound [] sk_nil 2 267084053873 14347434240000 103 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 26975489441173 1449231519360000 103 NB :=
  (chkN_sound [] sk_nil 2 26975489441173 1449231519360000 103 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 28054403242957 1506902578560000 105 NB :=
  (chkN_sound [] sk_nil 2 28054403242957 1506902578560000 105 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 288239226457 15472723200000 111 NB :=
  (chkN_sound [] sk_nil 2 288239226457 15472723200000 111 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 2 335838364771 18004623360000 129 NB :=
  (chkN_sound [] sk_nil 2 335838364771 18004623360000 129 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 2 42651472325917 2286727827840000 129 NB :=
  (chkN_sound [] sk_nil 2 42651472325917 2286727827840000 129 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 73749576024397 3946529043840000 169 NB :=
  (chkN_sound [] sk_nil 2 73749576024397 3946529043840000 169 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 79144145033317 4234321695360000 175 NB :=
  (chkN_sound [] sk_nil 2 79144145033317 4234321695360000 175 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 86633076128053 4633799276160000 183 NB :=
  (chkN_sound [] sk_nil 2 86633076128053 4633799276160000 183 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near527 : Good 3 2644396573 140661120000 21 NB :=
  (good_split (chkN_sound [(2, 177174570391, 9564956160000, 69), (2, 13330403124493, 719200306560000, 73), (2, 193040949829, 10408922880000, 75), (2, 14091989337517, 759992031360000, 75), (2, 208907329267, 11252889600000, 81), (2, 267084053873, 14347434240000, 103), (2, 26975489441173, 1449231519360000, 103), (2, 28054403242957, 1506902578560000, 105), (2, 288239226457, 15472723200000, 111), (2, 335838364771, 18004623360000, 129), (2, 42651472325917, 2286727827840000, 129)] (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 (sk_cons near522 (sk_cons near523 sk_nil))))))))))) 3 2644396573 140661120000 21 129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 73749576024397, 3946529043840000, 169), (2, 79144145033317, 4234321695360000, 175), (2, 86633076128053, 4633799276160000, 183)] (sk_cons near524 (sk_cons near525 (sk_cons near526 sk_nil))) 3 2644396573 140661120000 129 185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2644396573 140661120000 185 NB (by decide +kernel) rfl (by decide))))

private theorem near528 : Good 2 8189696186581 439453471104000 165 NB :=
  (chkN_sound [] sk_nil 2 8189696186581 439453471104000 165 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 2 9697002233191 519841301184000 195 NB :=
  (chkN_sound [] sk_nil 2 9697002233191 519841301184000 195 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 9998463442513 535918867200000 201 NB :=
  (chkN_sound [] sk_nil 2 9998463442513 535918867200000 201 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 2 10601385861157 568073999232000 213 NB :=
  (chkN_sound [] sk_nil 2 10601385861157 568073999232000 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near532 : Good 3 50243534887 2679594336000 21 NB :=
  (good_split (chkN_sound [(2, 8189696186581, 439453471104000, 165), (2, 9697002233191, 519841301184000, 195), (2, 9998463442513, 535918867200000, 201), (2, 10601385861157, 568073999232000, 213)] (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 sk_nil)))) 3 50243534887 2679594336000 21 241 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 50243534887 2679594336000 241 NB (by decide +kernel) rfl (by decide)))

private theorem near533 : Good 2 121237649682331 6517673656320000 129 NB :=
  (chkN_sound [] sk_nil 2 121237649682331 6517673656320000 129 NB (by decide +kernel) rfl (by decide))

private theorem near534 : Good 2 125056158333743 6721350958080000 133 NB :=
  (chkN_sound [] sk_nil 2 125056158333743 6721350958080000 133 NB (by decide +kernel) rfl (by decide))

private theorem near535 : Good 2 130783921310861 7026866910720000 139 NB :=
  (chkN_sound [] sk_nil 2 130783921310861 7026866910720000 139 NB (by decide +kernel) rfl (by decide))

private theorem near536 : Good 2 142239447265097 7637898816000000 151 NB :=
  (chkN_sound [] sk_nil 2 142239447265097 7637898816000000 151 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 149876464567921 8045253419520000 159 NB :=
  (chkN_sound [] sk_nil 2 149876464567921 8045253419520000 159 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 155604227545039 8350769372160000 165 NB :=
  (chkN_sound [] sk_nil 2 155604227545039 8350769372160000 165 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 2 165150499173569 8859962626560000 175 NB :=
  (chkN_sound [] sk_nil 2 165150499173569 8859962626560000 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near540 : Good 3 954627162853 50919325440000 21 NB :=
  (good_split (chkN_sound [(2, 121237649682331, 6517673656320000, 129), (2, 125056158333743, 6721350958080000, 133), (2, 130783921310861, 7026866910720000, 139), (2, 142239447265097, 7637898816000000, 151), (2, 149876464567921, 8045253419520000, 159), (2, 155604227545039, 8350769372160000, 165), (2, 165150499173569, 8859962626560000, 175)] (sk_cons near533 (sk_cons near534 (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 sk_nil))))))) 3 954627162853 50919325440000 21 185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 954627162853 50919325440000 185 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near541 : Good 2 137647800563 7426907136000 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 137647800563 7426907136000 45 1525 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 137647800563 7426907136000 1525 NB (by decide +kernel) rfl (by decide)))

private theorem near542 : Good 2 7071255614969 380966577408000 49 NB :=
  (chkN_sound [] sk_nil 2 7071255614969 380966577408000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near543 : Good 3 3201111641 168793344000 25 NB :=
  (good_split (chkN_sound [(2, 137647800563, 7426907136000, 45), (2, 7071255614969, 380966577408000, 49)] (sk_cons near541 (sk_cons near542 sk_nil)) 3 3201111641 168793344000 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3201111641 168793344000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near544 : Good 3 1693388058089 89460472320000 25 NB :=
  (chkN_sound [] sk_nil 3 1693388058089 89460472320000 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near545 : Good 2 125121711533 6751733760000 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 125121711533 6751733760000 33 1593 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 125121711533 6751733760000 1593 2569 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 125121711533 6751733760000 2569 NB (by decide +kernel) rfl (by decide))))

private theorem near546 : Good 2 173555922449 9283633920000 45 NB :=
  (chkN_sound [] sk_nil 2 173555922449 9283633920000 45 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 2 8915930992787 476208221760000 49 NB :=
  (chkN_sound [] sk_nil 2 8915930992787 476208221760000 49 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 2 14049957349883 747121538880000 61 NB :=
  (chkN_sound [] sk_nil 2 14049957349883 747121538880000 61 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 2 270424344281 14347434240000 69 NB :=
  (chkN_sound [] sk_nil 2 270424344281 14347434240000 69 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 2 1213934881477409 64419979737600000 69 NB :=
  (chkN_sound [] sk_nil 2 1213934881477409 64419979737600000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near551 : Good 3 4036184243 210991680000 31 NB :=
  (good_split (chkN_sound [(2, 125121711533, 6751733760000, 33), (2, 173555922449, 9283633920000, 45), (2, 8915930992787, 476208221760000, 49), (2, 14049957349883, 747121538880000, 61), (2, 270424344281, 14347434240000, 69), (2, 1213934881477409, 64419979737600000, 69)] (sk_cons near545 (sk_cons near546 (sk_cons near547 (sk_cons near548 (sk_cons near549 (sk_cons near550 sk_nil)))))) 3 4036184243 210991680000 31 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4036184243 210991680000 71 NB (by decide +kernel) rfl (by decide)))

private theorem near552 : Good 3 3394430948363 177654994560000 31 NB :=
  (chkN_sound [] sk_nil 3 3394430948363 177654994560000 31 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 185525296411 9902542848000 45 NB :=
  (chkN_sound [] sk_nil 2 185525296411 9902542848000 45 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 2 343036273063939 18319704268800000 45 NB :=
  (chkN_sound [] sk_nil 2 343036273063939 18319704268800000 45 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 202783463519 10802774016000 49 NB :=
  (chkN_sound [] sk_nil 2 202783463519 10802774016000 49 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 2 9530822785393 507955436544000 49 NB :=
  (chkN_sound [] sk_nil 2 9530822785393 507955436544000 49 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 2 254557964843 13503467520000 61 NB :=
  (chkN_sound [] sk_nil 2 254557964843 13503467520000 61 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 2 15018919925737 796929641472000 61 NB :=
  (chkN_sound [] sk_nil 2 15018919925737 796929641472000 61 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 2 886116275618483 47019073904640000 61 NB :=
  (chkN_sound [] sk_nil 2 886116275618483 47019073904640000 61 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 2 289074299059 15303929856000 69 NB :=
  (chkN_sound [] sk_nil 2 289074299059 15303929856000 69 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 2 1297654528475851 68714645053440000 69 NB :=
  (chkN_sound [] sk_nil 2 1297654528475851 68714645053440000 69 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 2 21749605097857 1150720490496000 73 NB :=
  (chkN_sound [] sk_nil 2 21749605097857 1150720490496000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near563 : Good 3 4314541777 225057792000 33 NB :=
  (good_split (chkN_sound [(2, 185525296411, 9902542848000, 45), (2, 343036273063939, 18319704268800000, 45), (2, 202783463519, 10802774016000, 49), (2, 9530822785393, 507955436544000, 49), (2, 254557964843, 13503467520000, 61), (2, 15018919925737, 796929641472000, 61), (2, 886116275618483, 47019073904640000, 61), (2, 289074299059, 15303929856000, 69), (2, 1297654528475851, 68714645053440000, 69), (2, 21749605097857, 1150720490496000, 73)] (sk_cons near553 (sk_cons near554 (sk_cons near555 (sk_cons near556 (sk_cons near557 (sk_cons near558 (sk_cons near559 (sk_cons near560 (sk_cons near561 (sk_cons near562 sk_nil)))))))))) 3 4314541777 225057792000 33 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4314541777 225057792000 73 NB (by decide +kernel) rfl (by decide)))

private theorem near564 : Good 3 133750795087 6983824608000 33 NB :=
  (chkN_sound [] sk_nil 3 133750795087 6983824608000 33 NB (by decide +kernel) rfl (by decide))

private theorem near565 : Good 3 5149614379 267256128000 39 NB :=
  (chkN_sound [] sk_nil 3 5149614379 267256128000 39 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 3 5984686981 309454464000 45 NB :=
  (chkN_sound [] sk_nil 3 5984686981 309454464000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near567 : Good 4 139178767 7033056000 17 NB :=
  (good_split (chkN_sound [(3, 40222663663, 2159148192000, 19), (3, 2644396573, 140661120000, 21), (3, 50243534887, 2679594336000, 21), (3, 954627162853, 50919325440000, 21), (3, 3201111641, 168793344000, 25), (3, 1693388058089, 89460472320000, 25), (3, 4036184243, 210991680000, 31), (3, 3394430948363, 177654994560000, 31), (3, 4314541777, 225057792000, 33), (3, 133750795087, 6983824608000, 33)] (sk_cons near512 (sk_cons near527 (sk_cons near532 (sk_cons near540 (sk_cons near543 (sk_cons near544 (sk_cons near551 (sk_cons near552 (sk_cons near563 (sk_cons near564 sk_nil)))))))))) 4 139178767 7033056000 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 5149614379, 267256128000, 39), (3, 5984686981, 309454464000, 45)] (sk_cons near565 (sk_cons near566 sk_nil)) 4 139178767 7033056000 33 NB (by decide +kernel) rfl (by decide)))

private theorem near568 : Good 2 60378950236241 3253444664832000 153 NB :=
  (chkN_sound [] sk_nil 2 60378950236241 3253444664832000 153 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 62778113821787 3381870112128000 159 NB :=
  (chkN_sound [] sk_nil 2 62778113821787 3381870112128000 159 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 65177277407333 3510295559424000 165 NB :=
  (chkN_sound [] sk_nil 2 65177277407333 3510295559424000 165 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 79572258920609 4280848243200000 201 NB :=
  (chkN_sound [] sk_nil 2 79572258920609 4280848243200000 201 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 84370586091701 4537699137792000 213 NB :=
  (chkN_sound [] sk_nil 2 84370586091701 4537699137792000 213 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 2 91568076848339 4922975479680000 231 NB :=
  (chkN_sound [] sk_nil 2 91568076848339 4922975479680000 231 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 2 96366404019431 5179826374272000 243 NB :=
  (chkN_sound [] sk_nil 2 96366404019431 5179826374272000 243 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 2 110761385532707 5950379058048000 279 NB :=
  (chkN_sound [] sk_nil 2 110761385532707 5950379058048000 279 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 2 113160549118253 6078804505344000 285 NB :=
  (chkN_sound [] sk_nil 2 113160549118253 6078804505344000 285 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 2 115559712703799 6207229952640000 291 NB :=
  (chkN_sound [] sk_nil 2 115559712703799 6207229952640000 291 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near578 : Good 3 399860597591 21404241216000 19 NB :=
  (good_split (chkN_sound [(2, 60378950236241, 3253444664832000, 153), (2, 62778113821787, 3381870112128000, 159), (2, 65177277407333, 3510295559424000, 165), (2, 79572258920609, 4280848243200000, 201), (2, 84370586091701, 4537699137792000, 213), (2, 91568076848339, 4922975479680000, 231), (2, 96366404019431, 5179826374272000, 243), (2, 110761385532707, 5950379058048000, 279), (2, 113160549118253, 6078804505344000, 285), (2, 115559712703799, 6207229952640000, 291)] (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 (sk_cons near572 (sk_cons near573 (sk_cons near574 (sk_cons near575 (sk_cons near576 (sk_cons near577 sk_nil)))))))))) 3 399860597591 21404241216000 19 291 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 399860597591 21404241216000 291 NB (by decide +kernel) rfl (by decide)))

private theorem near579 : Good 2 31730114479427 1712339297280000 73 NB :=
  (chkN_sound [] sk_nil 2 31730114479427 1712339297280000 73 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 2 32623920521101 1759904277760000 75 NB :=
  (chkN_sound [] sk_nil 2 32623920521101 1759904277760000 75 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 2 35305338646123 1902599219200000 81 NB :=
  (chkN_sound [] sk_nil 2 35305338646123 1902599219200000 81 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 2 48712429271233 2616073926400000 111 NB :=
  (chkN_sound [] sk_nil 2 48712429271233 2616073926400000 111 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 2 56756683646299 3044158750720000 129 NB :=
  (chkN_sound [] sk_nil 2 56756683646299 3044158750720000 129 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 2 58544295729647 3139288711680000 133 NB :=
  (chkN_sound [] sk_nil 2 58544295729647 3139288711680000 133 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 2 61225713854669 3281983653120000 139 NB :=
  (chkN_sound [] sk_nil 2 61225713854669 3281983653120000 139 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 2 66588550104713 3567373536000000 151 NB :=
  (chkN_sound [] sk_nil 2 66588550104713 3567373536000000 151 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 70163774271409 3757633457920000 159 NB :=
  (chkN_sound [] sk_nil 2 70163774271409 3757633457920000 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near588 : Good 3 446903020837 23782490240000 21 NB :=
  (good_split (chkN_sound [(2, 31730114479427, 1712339297280000, 73), (2, 32623920521101, 1759904277760000, 75), (2, 35305338646123, 1902599219200000, 81), (2, 48712429271233, 2616073926400000, 111), (2, 56756683646299, 3044158750720000, 129), (2, 58544295729647, 3139288711680000, 133), (2, 61225713854669, 3281983653120000, 139), (2, 66588550104713, 3567373536000000, 151), (2, 70163774271409, 3757633457920000, 159)] (sk_cons near579 (sk_cons near580 (sk_cons near581 (sk_cons near582 (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 (sk_cons near587 sk_nil))))))))) 3 446903020837 23782490240000 21 167 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 446903020837 23782490240000 167 NB (by decide +kernel) rfl (by decide)))

private theorem near589 : Good 2 23262478295147 1255715484672000 45 NB :=
  (chkN_sound [] sk_nil 2 23262478295147 1255715484672000 45 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 25426429764463 1369871437824000 49 NB :=
  (chkN_sound [] sk_nil 2 25426429764463 1369871437824000 49 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 2882924344996241 154196153720064000 75 NB :=
  (chkN_sound [] sk_nil 2 2882924344996241 154196153720064000 75 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 42738041518991 2283119063040000 81 NB :=
  (chkN_sound [] sk_nil 2 42738041518991 2283119063040000 81 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 3726865418029481 199002365332224000 85 NB :=
  (chkN_sound [] sk_nil 2 3726865418029481 199002365332224000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near594 : Good 3 540987867329 28538988288000 25 NB :=
  (good_split (chkN_sound [(2, 23262478295147, 1255715484672000, 45), (2, 25426429764463, 1369871437824000, 49), (2, 2882924344996241, 154196153720064000, 75), (2, 42738041518991, 2283119063040000, 81), (2, 3726865418029481, 199002365332224000, 85)] (sk_cons near589 (sk_cons near590 (sk_cons near591 (sk_cons near592 (sk_cons near593 sk_nil))))) 3 540987867329 28538988288000 25 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 540987867329 28538988288000 91 NB (by decide +kernel) rfl (by decide)))

private theorem near595 : Good 2 21145569249077 1141559531520000 33 NB :=
  (chkN_sound [] sk_nil 2 21145569249077 1141559531520000 33 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 2 40244793086953 2140424121600000 61 NB :=
  (chkN_sound [] sk_nil 2 40244793086953 2140424121600000 61 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 2374442792130227 126320696909760000 61 NB :=
  (chkN_sound [] sk_nil 2 2374442792130227 126320696909760000 61 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 2 41609023361087 2211771592320000 63 NB :=
  (chkN_sound [] sk_nil 2 41609023361087 2211771592320000 63 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 2 45701714183489 2425814004480000 69 NB :=
  (chkN_sound [] sk_nil 2 45701714183489 2425814004480000 69 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 2 3438542405954747 182399808895680000 73 NB :=
  (chkN_sound [] sk_nil 2 3438542405954747 182399808895680000 73 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 2 49794405005891 2639856416640000 75 NB :=
  (chkN_sound [] sk_nil 2 49794405005891 2639856416640000 75 NB (by decide +kernel) rfl (by decide))

private theorem near602 : Good 2 3634991565430043 192745192150080000 75 NB :=
  (chkN_sound [] sk_nil 2 3634991565430043 192745192150080000 75 NB (by decide +kernel) rfl (by decide))

private theorem near603 : Good 2 53887095828293 2853898828800000 81 NB :=
  (chkN_sound [] sk_nil 2 53887095828293 2853898828800000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near604 : Good 3 682115137067 35673735360000 31 NB :=
  (good_split (chkN_sound [(2, 21145569249077, 1141559531520000, 33), (2, 40244793086953, 2140424121600000, 61), (2, 2374442792130227, 126320696909760000, 61), (2, 41609023361087, 2211771592320000, 63), (2, 45701714183489, 2425814004480000, 69), (2, 3438542405954747, 182399808895680000, 73), (2, 49794405005891, 2639856416640000, 75), (2, 3634991565430043, 192745192150080000, 75), (2, 53887095828293, 2853898828800000, 81)] (sk_cons near595 (sk_cons near596 (sk_cons near597 (sk_cons near598 (sk_cons near599 (sk_cons near600 (sk_cons near601 (sk_cons near602 (sk_cons near603 sk_nil))))))))) 3 682115137067 35673735360000 31 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 682115137067 35673735360000 81 NB (by decide +kernel) rfl (by decide)))

private theorem near605 : Good 2 1610709050731417 85883328754688000 49 NB :=
  (chkN_sound [] sk_nil 2 1610709050731417 85883328754688000 49 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 2 43020296058467 2283119063040000 61 NB :=
  (chkN_sound [] sk_nil 2 43020296058467 2283119063040000 61 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 2 48853556540971 2587534938112000 69 NB :=
  (chkN_sound [] sk_nil 2 48853556540971 2587534938112000 69 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 2 51770186782223 2739742875648000 73 NB :=
  (chkN_sound [] sk_nil 2 51770186782223 2739742875648000 73 NB (by decide +kernel) rfl (by decide))

private theorem near609 : Good 2 3675683261537833 194559796155392000 73 NB :=
  (chkN_sound [] sk_nil 2 3675683261537833 194559796155392000 73 NB (by decide +kernel) rfl (by decide))

private theorem near610 : Good 2 53228501902849 2815846844416000 75 NB :=
  (chkN_sound [] sk_nil 2 53228501902849 2815846844416000 75 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 2 3885680638907977 205594871626752000 75 NB :=
  (chkN_sound [] sk_nil 2 3885680638907977 205594871626752000 75 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 2 57603447264727 3044158750720000 81 NB :=
  (chkN_sound [] sk_nil 2 57603447264727 3044158750720000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near613 : Good 3 729157560313 38051984384000 33 NB :=
  (good_split (chkN_sound [(2, 1610709050731417, 85883328754688000, 49), (2, 43020296058467, 2283119063040000, 61), (2, 48853556540971, 2587534938112000, 69), (2, 51770186782223, 2739742875648000, 73), (2, 3675683261537833, 194559796155392000, 73), (2, 53228501902849, 2815846844416000, 75), (2, 3885680638907977, 205594871626752000, 75), (2, 57603447264727, 3044158750720000, 81)] (sk_cons near605 (sk_cons near606 (sk_cons near607 (sk_cons near608 (sk_cons near609 (sk_cons near610 (sk_cons near611 (sk_cons near612 sk_nil)))))))) 3 729157560313 38051984384000 33 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 729157560313 38051984384000 81 NB (by decide +kernel) rfl (by decide)))

private theorem near614 : Good 3 22603884369703 1180800640416000 33 NB :=
  (chkN_sound [] sk_nil 3 22603884369703 1180800640416000 33 NB (by decide +kernel) rfl (by decide))

private theorem near615 : Good 3 870284830051 45186731456000 39 NB :=
  (chkN_sound [] sk_nil 3 870284830051 45186731456000 39 NB (by decide +kernel) rfl (by decide))

private theorem near616 : Good 3 1011412099789 52321478528000 45 NB :=
  (chkN_sound [] sk_nil 3 1011412099789 52321478528000 45 NB (by decide +kernel) rfl (by decide))

private theorem near617 : Good 4 23521211623 1189124512000 17 NB :=
  (chkN_sound [(3, 399860597591, 21404241216000, 19), (3, 446903020837, 23782490240000, 21), (3, 540987867329, 28538988288000, 25), (3, 682115137067, 35673735360000, 31), (3, 729157560313, 38051984384000, 33), (3, 22603884369703, 1180800640416000, 33), (3, 870284830051, 45186731456000, 39), (3, 1011412099789, 52321478528000, 45)] (sk_cons near578 (sk_cons near588 (sk_cons near594 (sk_cons near604 (sk_cons near613 (sk_cons near614 (sk_cons near615 (sk_cons near616 sk_nil)))))))) 4 23521211623 1189124512000 17 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 4 3975084764287 200962580576000 17 NB :=
  (chkN_sound [] sk_nil 4 3975084764287 200962580576000 17 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 4 164648481361 8323872821640 17 NB :=
  (chkN_sound [] sk_nil 4 164648481361 8323872821640 17 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 4 27825593350009 1406738273193720 17 NB :=
  (chkN_sound [] sk_nil 4 27825593350009 1406738273193720 17 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 3 1970910519487 105798279385920 19 NB :=
  (chkN_sound [] sk_nil 3 1970910519487 105798279385920 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near622 : Good 2 8681553949159 468682931481600 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 8681553949159 468682931481600 69 1789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8681553949159 468682931481600 1789 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near623 : Good 2 9459006541621 510037307788800 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 9459006541621 510037307788800 75 1183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9459006541621 510037307788800 1183 NB (by decide +kernel) rfl (by decide)))

private theorem near624 : Good 2 10236459134083 551391684096000 81 NB :=
  (chkN_sound [] sk_nil 2 10236459134083 551391684096000 81 NB (by decide +kernel) rfl (by decide))

private theorem near625 : Good 2 16456079873779 882226694553600 129 NB :=
  (chkN_sound [] sk_nil 2 16456079873779 882226694553600 129 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 2 16974381602087 909796278758400 133 NB :=
  (chkN_sound [] sk_nil 2 16974381602087 909796278758400 133 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 2 17751834194549 951150655065600 139 NB :=
  (chkN_sound [] sk_nil 2 17751834194549 951150655065600 139 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 2 19306739379473 1033859407680000 151 NB :=
  (chkN_sound [] sk_nil 2 19306739379473 1033859407680000 151 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 2 20343342836089 1088998576089600 159 NB :=
  (chkN_sound [] sk_nil 2 20343342836089 1088998576089600 159 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 2 21120795428551 1130352952396800 165 NB :=
  (chkN_sound [] sk_nil 2 21120795428551 1130352952396800 165 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 2 22416549749321 1199276912908800 175 NB :=
  (chkN_sound [] sk_nil 2 22416549749321 1199276912908800 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near632 : Good 3 129575432077 6892396051200 21 NB :=
  (good_split (chkN_sound [(2, 8681553949159, 468682931481600, 69), (2, 9459006541621, 510037307788800, 75), (2, 10236459134083, 551391684096000, 81), (2, 16456079873779, 882226694553600, 129), (2, 16974381602087, 909796278758400, 133), (2, 17751834194549, 951150655065600, 139), (2, 19306739379473, 1033859407680000, 151), (2, 20343342836089, 1088998576089600, 159), (2, 21120795428551, 1130352952396800, 165), (2, 22416549749321, 1199276912908800, 175)] (sk_cons near622 (sk_cons near623 (sk_cons near624 (sk_cons near625 (sk_cons near626 (sk_cons near627 (sk_cons near628 (sk_cons near629 (sk_cons near630 (sk_cons near631 sk_nil)))))))))) 3 129575432077 6892396051200 21 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 129575432077 6892396051200 175 NB (by decide +kernel) rfl (by decide)))

private theorem near633 : Good 3 2461933209463 131300144775360 21 NB :=
  (chkN_sound [] sk_nil 3 2461933209463 131300144775360 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near634 : Good 2 6744742227587 363918511503360 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 6744742227587 363918511503360 45 1525 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6744742227587 363918511503360 1525 NB (by decide +kernel) rfl (by decide)))

private theorem near635 : Good 2 1242444260109689 66257981719395840 91 NB :=
  (chkN_sound [] sk_nil 2 1242444260109689 66257981719395840 91 NB (by decide +kernel) rfl (by decide))

private theorem near636 : Good 2 1600072452642209 85214827818616320 103 NB :=
  (chkN_sound [] sk_nil 2 1600072452642209 85214827818616320 103 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 3 156854470409 8270875261440 25 NB :=
  (chkN_sound [(2, 6744742227587, 363918511503360, 45), (2, 1242444260109689, 66257981719395840, 91), (2, 1600072452642209, 85214827818616320, 103)] (sk_cons near634 (sk_cons near635 (sk_cons near636 sk_nil))) 3 156854470409 8270875261440 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near638 : Good 2 6130963865117 330835010457600 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 6130963865117 330835010457600 33 1593 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6130963865117 330835010457600 1593 NB (by decide +kernel) rfl (by decide)))

private theorem near639 : Good 2 15624069204653 827087526144000 81 NB :=
  (chkN_sound [] sk_nil 2 15624069204653 827087526144000 81 NB (by decide +kernel) rfl (by decide))

private theorem near640 : Good 3 197773027907 10338594076800 31 NB :=
  (chkN_sound [(2, 6130963865117, 330835010457600, 33), (2, 15624069204653, 827087526144000, 81)] (sk_cons near638 (sk_cons near639 sk_nil)) 3 197773027907 10338594076800 31 NB (by decide +kernel) rfl (by decide))

private theorem near641 : Good 2 12473340277307 661670020915200 61 NB :=
  (chkN_sound [] sk_nil 2 12473340277307 661670020915200 61 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 2 735927076361113 39049559067678720 61 NB :=
  (chkN_sound [] sk_nil 2 735927076361113 39049559067678720 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near643 : Good 3 211412547073 11027833681920 33 NB :=
  (good_split (chkN_sound [(2, 12473340277307, 661670020915200, 61), (2, 735927076361113, 39049559067678720, 61)] (sk_cons near641 (sk_cons near642 sk_nil)) 3 211412547073 11027833681920 33 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 211412547073 11027833681920 61 NB (by decide +kernel) rfl (by decide)))

private theorem near644 : Good 3 252331104571 13095552497280 39 NB :=
  (chkN_sound [] sk_nil 3 252331104571 13095552497280 39 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 3 293249662069 15163271312640 45 NB :=
  (chkN_sound [] sk_nil 3 293249662069 15163271312640 45 NB (by decide +kernel) rfl (by decide))

private theorem near646 : Good 4 6819759583 344619802560 17 NB :=
  (chkN_sound [(3, 1970910519487, 105798279385920, 19), (3, 129575432077, 6892396051200, 21), (3, 2461933209463, 131300144775360, 21), (3, 156854470409, 8270875261440, 25), (3, 197773027907, 10338594076800, 31), (3, 211412547073, 11027833681920, 33), (3, 252331104571, 13095552497280, 39), (3, 293249662069, 15163271312640, 45)] (sk_cons near621 (sk_cons near632 (sk_cons near633 (sk_cons near637 (sk_cons near640 (sk_cons near643 (sk_cons near644 (sk_cons near645 sk_nil)))))))) 4 6819759583 344619802560 17 NB (by decide +kernel) rfl (by decide))

private theorem near647 : Good 3 26508405499121 1398410663738880 25 NB :=
  (chkN_sound [] sk_nil 3 26508405499121 1398410663738880 25 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 3 33423641716283 1748013329673600 31 NB :=
  (chkN_sound [] sk_nil 3 33423641716283 1748013329673600 31 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 3 35728720455337 1864547551651840 33 NB :=
  (chkN_sound [] sk_nil 3 35728720455337 1864547551651840 33 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 4 1152539369527 58267110989120 17 NB :=
  (chkN_sound [(3, 26508405499121, 1398410663738880, 25), (3, 33423641716283, 1748013329673600, 31), (3, 35728720455337, 1864547551651840, 33)] (sk_cons near647 (sk_cons near648 (sk_cons near649 sk_nil))) 4 1152539369527 58267110989120 17 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 4 194779153450063 9847168121517760 17 NB :=
  (chkN_sound [] sk_nil 4 194779153450063 9847168121517760 17 NB (by decide +kernel) rfl (by decide))

private theorem near652 : Good 2 71655213938581 3859741800384000 81 NB :=
  (chkN_sound [] sk_nil 2 71655213938581 3859741800384000 81 NB (by decide +kernel) rfl (by decide))

private theorem near653 : Good 2 91609830478439 4921170795489600 103 NB :=
  (chkN_sound [] sk_nil 2 91609830478439 4921170795489600 103 NB (by decide +kernel) rfl (by decide))

private theorem near654 : Good 2 98866054674751 5307144975528000 111 NB :=
  (chkN_sound [] sk_nil 2 98866054674751 5307144975528000 111 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 2 115192559116453 6175586880614400 129 NB :=
  (chkN_sound [] sk_nil 2 115192559116453 6175586880614400 129 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 2 118820671214609 6368573970633600 133 NB :=
  (chkN_sound [] sk_nil 2 118820671214609 6368573970633600 133 NB (by decide +kernel) rfl (by decide))

private theorem near657 : Good 2 124262839361843 6658054605662400 139 NB :=
  (chkN_sound [] sk_nil 2 124262839361843 6658054605662400 139 NB (by decide +kernel) rfl (by decide))

private theorem near658 : Good 2 135147175656311 7237015875720000 151 NB :=
  (chkN_sound [] sk_nil 2 135147175656311 7237015875720000 151 NB (by decide +kernel) rfl (by decide))

private theorem near659 : Good 2 142403399852623 7622990055758400 159 NB :=
  (chkN_sound [] sk_nil 2 142403399852623 7622990055758400 159 NB (by decide +kernel) rfl (by decide))

private theorem near660 : Good 2 147845567999857 7912470690787200 165 NB :=
  (chkN_sound [] sk_nil 2 147845567999857 7912470690787200 165 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 2 156915848245247 8394938415835200 175 NB :=
  (chkN_sound [] sk_nil 2 156915848245247 8394938415835200 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near662 : Good 3 907028024539 48246772504800 21 NB :=
  (good_split (chkN_sound [(2, 71655213938581, 3859741800384000, 81), (2, 91609830478439, 4921170795489600, 103), (2, 98866054674751, 5307144975528000, 111), (2, 115192559116453, 6175586880614400, 129), (2, 118820671214609, 6368573970633600, 133), (2, 124262839361843, 6658054605662400, 139), (2, 135147175656311, 7237015875720000, 151), (2, 142403399852623, 7622990055758400, 159), (2, 147845567999857, 7912470690787200, 165), (2, 156915848245247, 8394938415835200, 175)] (sk_cons near652 (sk_cons near653 (sk_cons near654 (sk_cons near655 (sk_cons near656 (sk_cons near657 (sk_cons near658 (sk_cons near659 (sk_cons near660 (sk_cons near661 sk_nil)))))))))) 3 907028024539 48246772504800 21 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 907028024539 48246772504800 175 NB (by decide +kernel) rfl (by decide)))

private theorem near663 : Good 3 1097981292863 57896127005760 25 NB :=
  (chkN_sound [] sk_nil 3 1097981292863 57896127005760 25 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 2 42916747055819 2315845080230400 33 NB :=
  (chkN_sound [] sk_nil 2 42916747055819 2315845080230400 33 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 3 1384411195349 72370158757200 31 NB :=
  (chkN_sound [(2, 42916747055819, 2315845080230400, 33)] (sk_cons near664 sk_nil) 3 1384411195349 72370158757200 31 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 3 1479887829511 77194836007680 33 NB :=
  (chkN_sound [] sk_nil 3 1479887829511 77194836007680 33 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 3 2052747634483 106142899510560 45 NB :=
  (chkN_sound [] sk_nil 3 2052747634483 106142899510560 45 NB (by decide +kernel) rfl (by decide))

private theorem near668 : Good 3 2243700902807 115792254011520 49 NB :=
  (chkN_sound [] sk_nil 3 2243700902807 115792254011520 49 NB (by decide +kernel) rfl (by decide))

private theorem near669 : Good 3 105453942431929 5444648277166680 49 NB :=
  (chkN_sound [] sk_nil 3 105453942431929 5444648277166680 49 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 4 47738317081 2412338625240 17 NB :=
  (chkN_sound [(3, 907028024539, 48246772504800, 21), (3, 1097981292863, 57896127005760, 25), (3, 1384411195349, 72370158757200, 31), (3, 1479887829511, 77194836007680, 33), (3, 2052747634483, 106142899510560, 45), (3, 2243700902807, 115792254011520, 49), (3, 105453942431929, 5444648277166680, 49)] (sk_cons near662 (sk_cons near663 (sk_cons near665 (sk_cons near666 (sk_cons near667 (sk_cons near668 (sk_cons near669 sk_nil))))))) 4 47738317081 2412338625240 17 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 4 8067775586689 407869778161480 17 NB :=
  (chkN_sound [] sk_nil 4 8067775586689 407869778161480 17 NB (by decide +kernel) rfl (by decide))

private theorem near672 : Good 4 2339177536969 118204592695320 17 NB :=
  (chkN_sound [] sk_nil 4 2339177536969 118204592695320 17 NB (by decide +kernel) rfl (by decide))

private theorem near673 : Good 4 395321003747761 19985619139813640 17 NB :=
  (chkN_sound [] sk_nil 4 395321003747761 19985619139813640 17 NB (by decide +kernel) rfl (by decide))

private theorem near674 : Good 4 16374242758783 827432148874560 17 NB :=
  (chkN_sound [] sk_nil 4 16374242758783 827432148874560 17 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 4 114619699311481 5792025042129240 17 NB :=
  (chkN_sound [] sk_nil 4 114619699311481 5792025042129240 17 NB (by decide +kernel) rfl (by decide))

private theorem cover0 : LGh 3 10829 574560 19 0 :=
  lchk_sound [] lsk_nil
    3 10829 574560 19 0 (by decide +kernel) rfl (by decide)

private theorem cover1 : LGh 3 184093 9799440 19 0 :=
  lchk_sound [] lsk_nil
    3 184093 9799440 19 0 (by decide +kernel) rfl (by decide)

private theorem cover2 : LGh 2 520429 28089600 45 0 :=
  lchk_sound [] lsk_nil
    2 520429 28089600 45 0 (by decide +kernel) rfl (by decide)

private theorem cover3 : LGh 3 12103 638400 21 0 :=
  lchk_sound [(2, 520429, 28089600, 45)] (lsk_cons cover2 lsk_nil)
    3 12103 638400 21 0 (by decide +kernel) rfl (by decide)

private theorem cover4 : LGh 3 229957 12161520 21 0 :=
  lchk_sound [] lsk_nil
    3 229957 12161520 21 0 (by decide +kernel) rfl (by decide)

private theorem cover5 : LGh 3 14651 766080 25 0 :=
  lchk_sound [] lsk_nil
    3 14651 766080 25 0 (by decide +kernel) rfl (by decide)

private theorem cover6 : LGh 4 637 31920 17 0 :=
  lchk_sound [(3, 10829, 574560, 19), (3, 184093, 9799440, 19), (3, 12103, 638400, 21), (3, 229957, 12161520, 21), (3, 14651, 766080, 25)] (lsk_cons cover0 (lsk_cons cover1 (lsk_cons cover3 (lsk_cons cover4 (lsk_cons cover5 lsk_nil)))))
    4 637 31920 17 0 (by decide +kernel) rfl (by decide)

private theorem cover7 : LGh 4 107653 5426400 17 0 :=
  lchk_sound [] lsk_nil
    4 107653 5426400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover8 : LGh 4 1399489 70545480 17 0 :=
  lchk_sound [] lsk_nil
    4 1399489 70545480 17 0 (by decide +kernel) rfl (by decide)

private theorem cover9 : LGh 4 18193357 917093520 17 0 :=
  lchk_sound [] lsk_nil
    4 18193357 917093520 17 0 (by decide +kernel) rfl (by decide)

private theorem cover10 : LGh 4 236513641 11922218040 17 0 :=
  lchk_sound [] lsk_nil
    4 236513641 11922218040 17 0 (by decide +kernel) rfl (by decide)

private theorem cover11 : LGh 4 3074677333 154988836800 17 0 :=
  lchk_sound [] lsk_nil
    4 3074677333 154988836800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover12 : LGh 4 39970805329 2014854880680 17 0 :=
  lchk_sound [] lsk_nil
    4 39970805329 2014854880680 17 0 (by decide +kernel) rfl (by decide)

private theorem cover13 : LGh 4 519620469277 26193113451120 17 0 :=
  lchk_sound [] lsk_nil
    4 519620469277 26193113451120 17 0 (by decide +kernel) rfl (by decide)

private theorem cover14 : LGh 4 6755066100601 340510474866840 17 0 :=
  lchk_sound [] lsk_nil
    4 6755066100601 340510474866840 17 0 (by decide +kernel) rfl (by decide)

private theorem cover15 : LGh 4 87815859307813 4426636173271200 17 0 :=
  lchk_sound [] lsk_nil
    4 87815859307813 4426636173271200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover16 : LGh 4 218491 10980480 17 0 :=
  lchk_sound [] lsk_nil
    4 218491 10980480 17 0 (by decide +kernel) rfl (by decide)

private theorem cover17 : LGh 4 2840383 143530560 17 0 :=
  lchk_sound [] lsk_nil
    4 2840383 143530560 17 0 (by decide +kernel) rfl (by decide)

private theorem cover18 : LGh 4 36924979 1866681600 17 0 :=
  lchk_sound [] lsk_nil
    4 36924979 1866681600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover19 : LGh 4 480024727 24267645120 17 0 :=
  lchk_sound [] lsk_nil
    4 480024727 24267645120 17 0 (by decide +kernel) rfl (by decide)

private theorem cover20 : LGh 4 6240321451 315480170880 17 0 :=
  lchk_sound [] lsk_nil
    4 6240321451 315480170880 17 0 (by decide +kernel) rfl (by decide)

private theorem cover21 : LGh 4 81124178863 4101243005760 17 0 :=
  lchk_sound [] lsk_nil
    4 81124178863 4101243005760 17 0 (by decide +kernel) rfl (by decide)

private theorem cover22 : LGh 4 1054614325219 53316159859200 17 0 :=
  lchk_sound [] lsk_nil
    4 1054614325219 53316159859200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover23 : LGh 4 13709986227847 693110078953920 17 0 :=
  lchk_sound [] lsk_nil
    4 13709986227847 693110078953920 17 0 (by decide +kernel) rfl (by decide)

private theorem cover24 : LGh 4 178229820962011 9010431027185280 17 0 :=
  lchk_sound [] lsk_nil
    4 178229820962011 9010431027185280 17 0 (by decide +kernel) rfl (by decide)

private theorem cover25 : LGh 4 1529437 76863920 17 0 :=
  lchk_sound [] lsk_nil
    4 1529437 76863920 17 0 (by decide +kernel) rfl (by decide)

private theorem cover26 : LGh 4 19882681 1004721240 17 0 :=
  lchk_sound [] lsk_nil
    4 19882681 1004721240 17 0 (by decide +kernel) rfl (by decide)

private theorem cover27 : LGh 4 258474853 13066866400 17 0 :=
  lchk_sound [] lsk_nil
    4 258474853 13066866400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover28 : LGh 4 3360173089 169874753480 17 0 :=
  lchk_sound [] lsk_nil
    4 3360173089 169874753480 17 0 (by decide +kernel) rfl (by decide)

private theorem cover29 : LGh 4 43682250157 2208377285520 17 0 :=
  lchk_sound [] lsk_nil
    4 43682250157 2208377285520 17 0 (by decide +kernel) rfl (by decide)

private theorem cover30 : LGh 4 567869252041 28708910202040 17 0 :=
  lchk_sound [] lsk_nil
    4 567869252041 28708910202040 17 0 (by decide +kernel) rfl (by decide)

private theorem cover31 : LGh 4 7382300276533 373215838116800 17 0 :=
  lchk_sound [] lsk_nil
    4 7382300276533 373215838116800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover32 : LGh 4 95969903594929 4851805901008680 17 0 :=
  lchk_sound [] lsk_nil
    4 95969903594929 4851805901008680 17 0 (by decide +kernel) rfl (by decide)

private theorem cover33 : LGh 4 10706059 538048000 17 0 :=
  lchk_sound [] lsk_nil
    4 10706059 538048000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover34 : LGh 4 139178767 7033056000 17 0 :=
  lchk_sound [] lsk_nil
    4 139178767 7033056000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover35 : LGh 4 1809323971 91468160000 17 0 :=
  lchk_sound [] lsk_nil
    4 1809323971 91468160000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover36 : LGh 4 23521211623 1189124512000 17 0 :=
  lchk_sound [] lsk_nil
    4 23521211623 1189124512000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover37 : LGh 4 305775751099 15458657088000 17 0 :=
  lchk_sound [] lsk_nil
    4 305775751099 15458657088000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover38 : LGh 4 3975084764287 200962580576000 17 0 :=
  lchk_sound [] lsk_nil
    4 3975084764287 200962580576000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover39 : LGh 4 51676101935731 2612513585920000 17 0 :=
  lchk_sound [] lsk_nil
    4 51676101935731 2612513585920000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover40 : LGh 4 74942413 3766336560 17 0 :=
  lchk_sound [] lsk_nil
    4 74942413 3766336560 17 0 (by decide +kernel) rfl (by decide)

private theorem cover41 : LGh 4 974251369 49231399320 17 0 :=
  lchk_sound [] lsk_nil
    4 974251369 49231399320 17 0 (by decide +kernel) rfl (by decide)

private theorem cover42 : LGh 4 12665267797 640277215200 17 0 :=
  lchk_sound [] lsk_nil
    4 12665267797 640277215200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover43 : LGh 4 164648481361 8323872821640 17 0 :=
  lchk_sound [] lsk_nil
    4 164648481361 8323872821640 17 0 (by decide +kernel) rfl (by decide)

private theorem cover44 : LGh 4 2140430257693 108210615705360 17 0 :=
  lchk_sound [] lsk_nil
    4 2140430257693 108210615705360 17 0 (by decide +kernel) rfl (by decide)

private theorem cover45 : LGh 4 27825593350009 1406738273193720 17 0 :=
  lchk_sound [] lsk_nil
    4 27825593350009 1406738273193720 17 0 (by decide +kernel) rfl (by decide)

private theorem cover46 : LGh 4 361732713550117 18287597820542400 17 0 :=
  lchk_sound [] lsk_nil
    4 361732713550117 18287597820542400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover47 : LGh 4 524596891 26364356480 17 0 :=
  lchk_sound [] lsk_nil
    4 524596891 26364356480 17 0 (by decide +kernel) rfl (by decide)

private theorem cover48 : LGh 4 6819759583 344619802560 17 0 :=
  lchk_sound [] lsk_nil
    4 6819759583 344619802560 17 0 (by decide +kernel) rfl (by decide)

private theorem cover49 : LGh 4 88656874579 4481940601600 17 0 :=
  lchk_sound [] lsk_nil
    4 88656874579 4481940601600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover50 : LGh 4 1152539369527 58267110989120 17 0 :=
  lchk_sound [] lsk_nil
    4 1152539369527 58267110989120 17 0 (by decide +kernel) rfl (by decide)

private theorem cover51 : LGh 4 14983011803851 757474326026880 17 0 :=
  lchk_sound [] lsk_nil
    4 14983011803851 757474326026880 17 0 (by decide +kernel) rfl (by decide)

private theorem cover52 : LGh 4 194779153450063 9847168121517760 17 0 :=
  lchk_sound [] lsk_nil
    4 194779153450063 9847168121517760 17 0 (by decide +kernel) rfl (by decide)

private theorem cover53 : LGh 4 3672178237 184550495920 17 0 :=
  lchk_sound [] lsk_nil
    4 3672178237 184550495920 17 0 (by decide +kernel) rfl (by decide)

private theorem cover54 : LGh 4 47738317081 2412338625240 17 0 :=
  lchk_sound [] lsk_nil
    4 47738317081 2412338625240 17 0 (by decide +kernel) rfl (by decide)

private theorem cover55 : LGh 4 620598122053 31373584306400 17 0 :=
  lchk_sound [] lsk_nil
    4 620598122053 31373584306400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover56 : LGh 4 8067775586689 407869778161480 17 0 :=
  lchk_sound [] lsk_nil
    4 8067775586689 407869778161480 17 0 (by decide +kernel) rfl (by decide)

private theorem cover57 : LGh 4 104881082626957 5302320298277520 17 0 :=
  lchk_sound [] lsk_nil
    4 104881082626957 5302320298277520 17 0 (by decide +kernel) rfl (by decide)

private theorem cover58 : LGh 4 25705247659 1291853472000 17 0 :=
  lchk_sound [] lsk_nil
    4 25705247659 1291853472000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover59 : LGh 4 334168219567 16886370384000 17 0 :=
  lchk_sound [] lsk_nil
    4 334168219567 16886370384000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover60 : LGh 4 4344186854371 219615090240000 17 0 :=
  lchk_sound [] lsk_nil
    4 4344186854371 219615090240000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover61 : LGh 4 56474429106823 2855088448368000 17 0 :=
  lchk_sound [] lsk_nil
    4 56474429106823 2855088448368000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover62 : LGh 4 179936733613 9042974304560 17 0 :=
  lchk_sound [] lsk_nil
    4 179936733613 9042974304560 17 0 (by decide +kernel) rfl (by decide)

private theorem cover63 : LGh 4 2339177536969 118204592695320 17 0 :=
  lchk_sound [] lsk_nil
    4 2339177536969 118204592695320 17 0 (by decide +kernel) rfl (by decide)

private theorem cover64 : LGh 4 30409307980597 1537305631775200 17 0 :=
  lchk_sound [] lsk_nil
    4 30409307980597 1537305631775200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover65 : LGh 4 395321003747761 19985619139813640 17 0 :=
  lchk_sound [] lsk_nil
    4 395321003747761 19985619139813640 17 0 (by decide +kernel) rfl (by decide)

private theorem cover66 : LGh 4 1259557135291 63300820132480 17 0 :=
  lchk_sound [] lsk_nil
    4 1259557135291 63300820132480 17 0 (by decide +kernel) rfl (by decide)

private theorem cover67 : LGh 4 16374242758783 827432148874560 17 0 :=
  lchk_sound [] lsk_nil
    4 16374242758783 827432148874560 17 0 (by decide +kernel) rfl (by decide)

private theorem cover68 : LGh 4 212865155864179 10761139422521600 17 0 :=
  lchk_sound [] lsk_nil
    4 212865155864179 10761139422521600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover69 : LGh 4 8816899947037 443105740927920 17 0 :=
  lchk_sound [] lsk_nil
    4 8816899947037 443105740927920 17 0 (by decide +kernel) rfl (by decide)

private theorem cover70 : LGh 4 114619699311481 5792025042129240 17 0 :=
  lchk_sound [] lsk_nil
    4 114619699311481 5792025042129240 17 0 (by decide +kernel) rfl (by decide)

private theorem cover71 : LGh 4 61718299629259 3101740186496000 17 0 :=
  lchk_sound [] lsk_nil
    4 61718299629259 3101740186496000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover72 : LGh 4 432028097404813 21712181305472560 17 0 :=
  lchk_sound [] lsk_nil
    4 432028097404813 21712181305472560 17 0 (by decide +kernel) rfl (by decide)

private theorem seed2 {b : ℕ} (hb : 1 ≤ b) (hne : b ≠ 2)
    (h : 27 * (7 ^ 2 * 13 ^ b) * 17 ^ 4 < NB) : Seed 2 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 2 * 13 ^ 12) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 637) (s := 31920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover6
  · omega
  · exact seed_of_checks (u := 107653) (s := 5426400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover7
  · exact seed_of_checks (u := 1399489) (s := 70545480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near135 cover8
  · exact seed_of_checks (u := 18193357) (s := 917093520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover9
  · exact seed_of_checks (u := 236513641) (s := 11922218040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near185 cover10
  · exact seed_of_checks (u := 3074677333) (s := 154988836800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover11
  · exact seed_of_checks (u := 39970805329) (s := 2014854880680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover12
  · exact seed_of_checks (u := 519620469277) (s := 26193113451120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover13
  · exact seed_of_checks (u := 6755066100601) (s := 340510474866840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near186 cover14
  · exact seed_of_checks (u := 87815859307813) (s := 4426636173271200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover15

private theorem seed5 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 5 * 13 ^ b) * 17 ^ 4 < NB) : Seed 5 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 5 * 13 ^ 10) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 218491) (s := 10980480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover16
  · exact seed_of_checks (u := 2840383) (s := 143530560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near235 cover17
  · exact seed_of_checks (u := 36924979) (s := 1866681600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover18
  · exact seed_of_checks (u := 480024727) (s := 24267645120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near282 cover19
  · exact seed_of_checks (u := 6240321451) (s := 315480170880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover20
  · exact seed_of_checks (u := 81124178863) (s := 4101243005760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near286 cover21
  · exact seed_of_checks (u := 1054614325219) (s := 53316159859200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover22
  · exact seed_of_checks (u := 13709986227847) (s := 693110078953920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover23
  · exact seed_of_checks (u := 178229820962011) (s := 9010431027185280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover24

private theorem seed6 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 6 * 13 ^ b) * 17 ^ 4 < NB) : Seed 6 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 6 * 13 ^ 9) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1529437) (s := 76863920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover25
  · exact seed_of_checks (u := 19882681) (s := 1004721240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near402 cover26
  · exact seed_of_checks (u := 258474853) (s := 13066866400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover27
  · exact seed_of_checks (u := 3360173089) (s := 169874753480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near473 cover28
  · exact seed_of_checks (u := 43682250157) (s := 2208377285520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover29
  · exact seed_of_checks (u := 567869252041) (s := 28708910202040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near480 cover30
  · exact seed_of_checks (u := 7382300276533) (s := 373215838116800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover31
  · exact seed_of_checks (u := 95969903594929) (s := 4851805901008680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near481 cover32

private theorem seed7 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 7 * 13 ^ b) * 17 ^ 4 < NB) : Seed 7 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 7 * 13 ^ 8) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 10706059) (s := 538048000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover33
  · exact seed_of_checks (u := 139178767) (s := 7033056000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near567 cover34
  · exact seed_of_checks (u := 1809323971) (s := 91468160000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover35
  · exact seed_of_checks (u := 23521211623) (s := 1189124512000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near617 cover36
  · exact seed_of_checks (u := 305775751099) (s := 15458657088000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover37
  · exact seed_of_checks (u := 3975084764287) (s := 200962580576000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near618 cover38
  · exact seed_of_checks (u := 51676101935731) (s := 2612513585920000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover39

private theorem seed8 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 8 * 13 ^ b) * 17 ^ 4 < NB) : Seed 8 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 8 * 13 ^ 8) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 74942413) (s := 3766336560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover40
  · exact seed_of_checks (u := 974251369) (s := 49231399320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover41
  · exact seed_of_checks (u := 12665267797) (s := 640277215200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover42
  · exact seed_of_checks (u := 164648481361) (s := 8323872821640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near619 cover43
  · exact seed_of_checks (u := 2140430257693) (s := 108210615705360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover44
  · exact seed_of_checks (u := 27825593350009) (s := 1406738273193720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near620 cover45
  · exact seed_of_checks (u := 361732713550117) (s := 18287597820542400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover46

private theorem seed9 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 9 * 13 ^ b) * 17 ^ 4 < NB) : Seed 9 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 9 * 13 ^ 7) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 524596891) (s := 26364356480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover47
  · exact seed_of_checks (u := 6819759583) (s := 344619802560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near646 cover48
  · exact seed_of_checks (u := 88656874579) (s := 4481940601600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover49
  · exact seed_of_checks (u := 1152539369527) (s := 58267110989120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near650 cover50
  · exact seed_of_checks (u := 14983011803851) (s := 757474326026880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover51
  · exact seed_of_checks (u := 194779153450063) (s := 9847168121517760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near651 cover52

private theorem seed10 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 10 * 13 ^ b) * 17 ^ 4 < NB) : Seed 10 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 10 * 13 ^ 6) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3672178237) (s := 184550495920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover53
  · exact seed_of_checks (u := 47738317081) (s := 2412338625240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near670 cover54
  · exact seed_of_checks (u := 620598122053) (s := 31373584306400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover55
  · exact seed_of_checks (u := 8067775586689) (s := 407869778161480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near671 cover56
  · exact seed_of_checks (u := 104881082626957) (s := 5302320298277520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover57

private theorem seed11 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 11 * 13 ^ b) * 17 ^ 4 < NB) : Seed 11 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 11 * 13 ^ 5) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 25705247659) (s := 1291853472000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover58
  · exact seed_of_checks (u := 334168219567) (s := 16886370384000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover59
  · exact seed_of_checks (u := 4344186854371) (s := 219615090240000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover60
  · exact seed_of_checks (u := 56474429106823) (s := 2855088448368000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover61

private theorem seed12 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 12 * 13 ^ b) * 17 ^ 4 < NB) : Seed 12 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 12 * 13 ^ 5) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 179936733613) (s := 9042974304560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover62
  · exact seed_of_checks (u := 2339177536969) (s := 118204592695320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near672 cover63
  · exact seed_of_checks (u := 30409307980597) (s := 1537305631775200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover64
  · exact seed_of_checks (u := 395321003747761) (s := 19985619139813640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near673 cover65

private theorem seed13 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 13 * 13 ^ b) * 17 ^ 4 < NB) : Seed 13 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 13 * 13 ^ 4) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1259557135291) (s := 63300820132480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover66
  · exact seed_of_checks (u := 16374242758783) (s := 827432148874560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near674 cover67
  · exact seed_of_checks (u := 212865155864179) (s := 10761139422521600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover68

private theorem seed14 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 14 * 13 ^ b) * 17 ^ 4 < NB) : Seed 14 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 14 * 13 ^ 3) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 8816899947037) (s := 443105740927920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover69
  · exact seed_of_checks (u := 114619699311481) (s := 5792025042129240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near675 cover70

private theorem seed15 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 15 * 13 ^ b) * 17 ^ 4 < NB) : Seed 15 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 15 * 13 ^ 2) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 61718299629259) (s := 3101740186496000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover71

private theorem seed16 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 16 * 13 ^ b) * 17 ^ 4 < NB) : Seed 16 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 16 * 13 ^ 2) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 432028097404813) (s := 21712181305472560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover72

private theorem seed_all {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : a ≠ 1) (h3 : a ≠ 3) (h4 : a ≠ 4) (h22 : ¬ (a = 2 ∧ b = 2))
    (h : 27 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB) : Seed a b := by
  have hmax : a ≤ 16 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 17 * 13 ^ 1) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono hbig hb) h)
  interval_cases a
  · omega
  · exact seed2 hb (by omega) h
  · omega
  · omega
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

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 27 * (7 ^ a * 13 ^ b) := by
  rw [show 27 * (7 ^ a * 13 ^ b) = 3 ^ 3 * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma3 (a b : ℕ) :
    ∑ d ∈ (27 * (7 ^ a * 13 ^ b)).divisors, d = 40 * sigmaPE 7 a * sigmaPE 13 b := by
  have hn : ¬ 13 ∣ 27 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 13).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 13 ∣ 27) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    sig27]

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : a ≠ 1) (h3 : a ≠ 3) (h4 : a ≠ 4) (h22 : ¬ (a = 2 ∧ b = 2))
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 27 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (27 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (27 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * 13 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 13) (by decide) hb)
  have h2457 : 2457 ∣ 27 * (7 ^ a * 13 ^ b) :=
    base_dvd ha hb
  have hcop : Nat.Coprime (7 ^ a * 13 ^ b) 90 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a (by decide)) (Nat.Coprime.pow_left b (by decide))
  have hcov : Cov (27 * (7 ^ a * 13 ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    rw [show 27 * (7 ^ (j+1) * 13 ^ b) = 27 * 13 ^ b * 7 ^ (j+1) by ring]
    exact cov7 hb j
  have small : 27 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 27 * (7 ^ a * 13 ^ b) * 17 ^ 4 =
      27 * (7 ^ a * 13 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all ha hb h1 h3 h4 h22 small
  exact core_gen hu0 (sigma3 a b) hcov h2457 (fun q hq h => nd_zero hq h) hcop hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Cubic

namespace Square
open Cubic (sigmaPE sigmaPE_ge_pow sigmaPE_mul_sub_lt_of_le sum_divisors_prime_pow_eq_sigmaPE
  sig_mul_pow propsum prop_mono propsum_mono ValidIvs subsetSumIvs validIvs_subsetSumIvs nodupBool
  nodup_of_nodupBool prop_eq three_le_prop not_dvd_pow residues7 sig_pair pow_ge_self NB
  wheelB wheelB_of skipB pseudoperfect_of_complement mem_prop_mul def_sig)

private def Cov (N : ℕ) : Prop :=
  ∀ t, 79 ≤ t → t + 79 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t
private lemma lift_core {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, 79 ≤ t → t + 79 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 79 ≤ t → t < 79 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 158 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 79 ≤ t → t + 79 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 79 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 79 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 79 ≤ x := by
        have h0 : p * 79 = 79 * p := Nat.mul_comm p 79
        have : p * 79 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 79 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 158) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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

private lemma cov_lift {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) (W : ℕ)
    (hcov : Cov (m * p ^ k))
    (hres : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 79 ≤ t → t < 79 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 158 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
    Cov (m * p ^ (k + 1)) := by
  obtain ⟨hY, hS⟩ := prop_eq (k := k) hp hnd hm
  have hdis : ∀ d ∈ m.divisors, ¬ p ∣ d := fun d hd h => hnd (h.trans (Nat.dvd_of_mem_divisors hd))
  rw [hY] at hlow
  have := (lift_core hp.pos hdis hcov hres hlow hcond).2
  intro t ht1 ht2
  rw [hS] at ht2
  rw [hY]
  exact this t ht1 ht2


/- The divisors of 819 cover [79,558]. To bootstrap one further
   factor of 7 or 13, include the new divisors 49 or 169 and 507. -/
private def smallList : List ℕ := [273,117,91,63,39,21,13,9,7,3,1]

private def covers (L : List ℕ) (n b : ℕ) : Bool :=
  nodupBool L && L.all (fun d => Nat.beq (n % d) 0 && Nat.blt d n) &&
    (subsetSumIvs L).any (fun iv => Nat.ble iv.1 79 && Nat.ble b iv.2)

private lemma covers_sound (L : List ℕ) (n b : ℕ) (h : covers L n b = true) :
    ∀ t, 79 ≤ t → t ≤ b → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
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

private lemma base_sum : ∑ d ∈ (819 : ℕ).properDivisors, d = 637 := by
  have h1 := propsum (N := 63 * 13 ^ 1) (by norm_num)
  rw [sig_mul_pow (by norm_num) (by norm_num), sig63] at h1
  have h2 : sigmaPE 13 1 = 14 := rfl
  rw [h2] at h1
  have e : 63 * 13 ^ 1 = 819 := by norm_num
  rw [e] at h1
  generalize ∑ d ∈ (819 : ℕ).properDivisors, d = S at h1 ⊢
  omega

private lemma sub63 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 63) : R ⊆ Nat.divisors 63 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by norm_num⟩

private lemma res13 : ∀ c, c < 13 → ∃ R ⊆ Nat.divisors 63, ∑ d ∈ R, d ≤ 104 ∧ (∑ d ∈ R, d) % 13 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub63 (by decide), by decide⟩
  · exact ⟨{1}, sub63 (by decide), by decide⟩
  · exact ⟨{7, 21}, sub63 (by decide), by decide⟩
  · exact ⟨{3}, sub63 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub63 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub63 (by decide), by decide⟩
  · exact ⟨{21, 63}, sub63 (by decide), by decide⟩
  · exact ⟨{7}, sub63 (by decide), by decide⟩
  · exact ⟨{21}, sub63 (by decide), by decide⟩
  · exact ⟨{9}, sub63 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub63 (by decide), by decide⟩
  · exact ⟨{63}, sub63 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub63 (by decide), by decide⟩

private lemma cov_base : Cov 819 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact covers_sound smallList 819 558 (by decide +kernel) t h1 (by omega)

private lemma cov13 : ∀ k, Cov (63 * 13 ^ (k + 1))
  | 0 => by
    rw [show 63 * 13 ^ (0 + 1) = 819 by norm_num]
    exact cov_base
  | k + 1 => by
    have hN : 63 * 13 ^ (k + 1 + 1) ≠ 0 := by positivity
    refine cov_lift (k := k + 1) (by norm_num) (by norm_num) (by norm_num) 104 (cov13 k) res13 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,ht⟩ := covers_sound (507 :: 169 :: smallList) (819*13) 1130
        (by decide +kernel) t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨13^k, by ring⟩ hN), ht⟩
    · have := propsum_mono (d := 819) (N := 63 * 13 ^ (k + 1)) ⟨13 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at this
      rw [sig63]
      omega

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (9 * (7 * 13 ^ b)) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [show 9 * (7 * 13 ^ (k + 1)) = 63 * 13 ^ (k + 1) by ring]
  exact cov13 k
private lemma base_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 819 ∣ 9 * (7 ^ a * 13 ^ b) := by
  exact Nat.mul_dvd_mul_left 9 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 13 hb))

private lemma cov7 {b : ℕ} (hb : 1 ≤ b) : ∀ k, Cov (9 * 13 ^ b * 7 ^ (k + 1))
  | 0 => by simpa [mul_assoc, mul_left_comm, mul_comm] using covM0 hb
  | k + 1 => by
    have hn : ¬ 7 ∣ 9 * 13 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 9) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    have hd : 819 ∣ 9 * 13 ^ b * 7 ^ (k + 1) := by
      rw [show 9 * 13 ^ b * 7 ^ (k + 1) = 9 * (7 ^ (k + 1) * 13 ^ b) by ring]
      exact base_dvd (Nat.succ_pos k) hb
    refine cov_lift (k := k + 1) (by decide) hn (by positivity) 13 (cov7 hb k)
      (residues7 (by positivity) (dvd_mul_right 9 _)) ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,ht⟩ := covers_sound (49 :: smallList) (819*7) 565 (by decide +kernel)
        t h1 (by omega)
      exact ⟨T,hT.trans (prop_mono (by rw [pow_succ, ← mul_assoc]; exact Nat.mul_dvd_mul hd (dvd_refl _))
        (by positivity)), ht⟩
    · have hp := propsum_mono hd (by positivity)
      rw [base_sum] at hp
      have hl := three_le_prop ((by decide : 3 ∣ 819).trans hd) (by positivity)
      have hbnd : 9 * 13 ^ b * 7 ≤ 9 * 13 ^ b * 7 ^ (k+1) := Nat.mul_le_mul_left (9 * 13 ^ b) (pow_ge_self (q := 7) (by decide) (Nat.succ_pos k))
      have hs := sig_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 13) (by decide) 2 b
      change ∑ d ∈ (9 * 13 ^ b).divisors, d ≤ 4 * (9 * 13 ^ b) at hs
      omega

/- The gaps in the sums of the small divisors have length at most two.
   Scaling one such sum by q and filling the remainder in the old interval
   gives a lift condition of just 3q + 158, even for the small initial block. -/
private lemma approximate (j : ℕ) (h : j ≤ 80) :
    ∃ U ⊆ (819 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 2 := by
  have cert : ∀ i : Fin 81, (subsetSumIvs smallList).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 2)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 2)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs smallList (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ smallList, 819 % d = 0 ∧ d < 819 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 819 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 3*q + 158 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 79 ≤ t) (ht' : t < 79*q + (79 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 79) / q
  have hj : j ≤ 80 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 79 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 79 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 79) q
    have hm := Nat.mod_lt (t - 79) hp.pos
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq17 : 17 ≤ q) (hnd : ¬ q ∣ M) (hd : 819 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 3 * q + 158 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd hd hM hcov hbig k
    refine cov_lift hq hnd hM (79 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 79 < q * (79 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 79 q
        have := Nat.mod_lt 79 hq.pos
        omega
      have hhi := Nat.mul_div_le 79 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (79 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 819).trans hd) hM
      have aux : 3 * q * q + 158 * q + 4 * (∑ d ∈ M.properDivisors, d) ≤
          q * (∑ d ∈ M.properDivisors, d) + 4 * (3 * q + 158) := by
        obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 4 ≤ q by omega)
        nlinarith [Nat.mul_le_mul_left x hbig]
      nlinarith [Nat.mul_le_mul_left q h1]

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (9 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (9 * u * q ^ k) NB

private def okL (x : ℕ) : Bool := Nat.blt (9 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 9 * x * x ≤ 9 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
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
  | u, s, (q, e) :: ys => 9 * u + 3 * q + 158 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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

private lemma inv16 {u s q e : ℕ} (h : 16 * u ≤ s) : 16 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 16 * (u * q ^ e) = (16 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 16 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 9 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have hlarge : 40 ≤ u := by
        by_contra! hsmall
        have hle := Nat.mul_le_mul (Nat.mul_le_mul_left 9 hsmall.le) hsmall.le
        exact (not_le_of_gt (by decide : 9*40*40 < NB)) (hNB.trans hle)
      have huq : u ≤ q := by omega
      have h1 : 9 * u * u ≤ 9 * (u * T) := by
        calc 9 * u * u ≤ 9 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 9 * (u * T) := by ring
      exact absurd (lt_of_le_of_lt (hNB.trans h1) hsz) (lt_irrefl _)
    · rcases ys with _ | ⟨y, ys⟩
      · trivial
      · obtain ⟨-, -, -, -, hrest⟩ := hc
        have hu : u ≤ u * q ^ e := Nat.le_mul_of_pos_right _ (pow_pos hq.pos e)
        exact deep (y :: ys) _ _ _ (inv16 hinv) (okL_false hu hok) hrest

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

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 9 * u - 158) / 3 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    9 * u + 3 * q + 158 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 9 * u - 158) / 3 < q := by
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
    have hinv' : 16 * (u * q ^ e) ≤ s * sigmaPE q e := inv16 hinv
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
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 16 * u' ≤ s' → next u' s' (q + 2) = true →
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
          exact deep _ _ _ _ (inv16 hinv) (okL_false hle hok) hrest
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

private lemma lsk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) (t : ∀ y ∈ l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0) :
    ∀ y ∈ x :: l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0 := List.forall_mem_cons.2 ⟨h, t⟩

private lemma exclude_large {u s q e : ℕ} {ys : List (ℕ × ℕ)}
    (h : CSol u s 17 ((q,e) :: ys)) (hlen : ys.length = 3) (hr : s * 72 ≤ 1183 * u) :
    q ≤ 44 := by
  by_contra! hq
  have hh := condB_of_csol (csol_with h hq) (by decide : 2 ≤ 45) le_rfl
  simp only [condB, Bool.and_eq_true, Nat.blt_eq, List.length_cons, hlen] at hh
  norm_num at hh
  omega

private lemma seed_ratio (a b : ℕ) :
    13 * sigmaPE 7 a * sigmaPE 13 b * 72 ≤ 1183 * (7^a * 13^b) := by
  have h := Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 7) le_rfl a).le
    (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 13) le_rfl b).le
  calc 13 * sigmaPE 7 a * sigmaPE 13 b * 72 =
        13 * (sigmaPE 7 a * (7-1) * (sigmaPE 13 b * (13-1))) := by ring
    _ ≤ 13 * (7 ^ a * 7 * (13 ^ b * 13)) := Nat.mul_le_mul_left 13 h
    _ = 1183 * (7 ^ a * 13 ^ b) := by ring


/- A seed records the lift check for a given 7-exponent and 13-exponent. -/
private def Seed (a b : ℕ) : Prop :=
  let u := 7 ^ a * 13 ^ b
  let s := 13 * sigmaPE 7 a * sigmaPE 13 b
  LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 13 ^ b = u)
    (hs : 13 * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 16 * u ≤ s)
    (hl : LGh 4 u s 17 0) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  intro ys hlen hc
  exact hl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    9 * (7 ^ i * 13 ^ j) * 17 ^ 4 ≤ 9 * (7 ^ a * 13 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))


private theorem cover0 : LGh 4 91 1456 17 0 :=
  lchk_sound [] lsk_nil
    4 91 1456 17 0 (by decide +kernel) rfl (by decide)

private theorem cover1 : LGh 4 1183 19032 17 0 :=
  lchk_sound [] lsk_nil
    4 1183 19032 17 0 (by decide +kernel) rfl (by decide)

private theorem cover2 : LGh 4 15379 247520 17 0 :=
  lchk_sound [] lsk_nil
    4 15379 247520 17 0 (by decide +kernel) rfl (by decide)

private theorem cover3 : LGh 4 199927 3217864 17 0 :=
  lchk_sound [] lsk_nil
    4 199927 3217864 17 0 (by decide +kernel) rfl (by decide)

private theorem cover4 : LGh 4 2599051 41832336 17 0 :=
  lchk_sound [] lsk_nil
    4 2599051 41832336 17 0 (by decide +kernel) rfl (by decide)

private theorem cover5 : LGh 4 33787663 543820472 17 0 :=
  lchk_sound [] lsk_nil
    4 33787663 543820472 17 0 (by decide +kernel) rfl (by decide)

private theorem cover6 : LGh 4 439239619 7069666240 17 0 :=
  lchk_sound [] lsk_nil
    4 439239619 7069666240 17 0 (by decide +kernel) rfl (by decide)

private theorem cover7 : LGh 4 5710115047 91905661224 17 0 :=
  lchk_sound [] lsk_nil
    4 5710115047 91905661224 17 0 (by decide +kernel) rfl (by decide)

private theorem cover8 : LGh 4 74231495611 1194773596016 17 0 :=
  lchk_sound [] lsk_nil
    4 74231495611 1194773596016 17 0 (by decide +kernel) rfl (by decide)

private theorem cover9 : LGh 4 965009442943 15532056748312 17 0 :=
  lchk_sound [] lsk_nil
    4 965009442943 15532056748312 17 0 (by decide +kernel) rfl (by decide)

private theorem cover10 : LGh 4 12545122758259 201916737728160 17 0 :=
  lchk_sound [] lsk_nil
    4 12545122758259 201916737728160 17 0 (by decide +kernel) rfl (by decide)

private theorem cover11 : LGh 4 163086595857367 2624917590466184 17 0 :=
  lchk_sound [] lsk_nil
    4 163086595857367 2624917590466184 17 0 (by decide +kernel) rfl (by decide)

private theorem cover12 : LGh 3 10829 186732 19 0 :=
  lchk_sound [] lsk_nil
    3 10829 186732 19 0 (by decide +kernel) rfl (by decide)

private theorem cover13 : LGh 4 637 10374 17 0 :=
  lchk_sound [(3, 10829, 186732, 19)] (lsk_cons cover12 lsk_nil)
    4 637 10374 17 0 (by decide +kernel) rfl (by decide)

private theorem cover14 : LGh 3 157339 2712060 21 0 :=
  lchk_sound [] lsk_nil
    3 157339 2712060 21 0 (by decide +kernel) rfl (by decide)

private theorem cover15 : LGh 4 8281 135603 17 0 :=
  lchk_sound [(3, 157339, 2712060, 21)] (lsk_cons cover14 lsk_nil)
    4 8281 135603 17 0 (by decide +kernel) rfl (by decide)

private theorem cover16 : LGh 4 107653 1763580 17 0 :=
  lchk_sound [] lsk_nil
    4 107653 1763580 17 0 (by decide +kernel) rfl (by decide)

private theorem cover17 : LGh 4 1399489 22927281 17 0 :=
  lchk_sound [] lsk_nil
    4 1399489 22927281 17 0 (by decide +kernel) rfl (by decide)

private theorem cover18 : LGh 4 18193357 298055394 17 0 :=
  lchk_sound [] lsk_nil
    4 18193357 298055394 17 0 (by decide +kernel) rfl (by decide)

private theorem cover19 : LGh 4 236513641 3874720863 17 0 :=
  lchk_sound [] lsk_nil
    4 236513641 3874720863 17 0 (by decide +kernel) rfl (by decide)

private theorem cover20 : LGh 4 3074677333 50371371960 17 0 :=
  lchk_sound [] lsk_nil
    4 3074677333 50371371960 17 0 (by decide +kernel) rfl (by decide)

private theorem cover21 : LGh 4 39970805329 654827836221 17 0 :=
  lchk_sound [] lsk_nil
    4 39970805329 654827836221 17 0 (by decide +kernel) rfl (by decide)

private theorem cover22 : LGh 4 519620469277 8512761871614 17 0 :=
  lchk_sound [] lsk_nil
    4 519620469277 8512761871614 17 0 (by decide +kernel) rfl (by decide)

private theorem cover23 : LGh 4 6755066100601 110665904331723 17 0 :=
  lchk_sound [] lsk_nil
    4 6755066100601 110665904331723 17 0 (by decide +kernel) rfl (by decide)

private theorem cover24 : LGh 4 87815859307813 1438656756313140 17 0 :=
  lchk_sound [] lsk_nil
    4 87815859307813 1438656756313140 17 0 (by decide +kernel) rfl (by decide)

private theorem cover25 : LGh 4 1141606171001569 18702537832071561 17 0 :=
  lchk_sound [] lsk_nil
    4 1141606171001569 18702537832071561 17 0 (by decide +kernel) rfl (by decide)

private theorem cover26 : LGh 4 4459 72800 17 0 :=
  lchk_sound [] lsk_nil
    4 4459 72800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover27 : LGh 4 57967 951600 17 0 :=
  lchk_sound [] lsk_nil
    4 57967 951600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover28 : LGh 4 753571 12376000 17 0 :=
  lchk_sound [] lsk_nil
    4 753571 12376000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover29 : LGh 4 9796423 160893200 17 0 :=
  lchk_sound [] lsk_nil
    4 9796423 160893200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover30 : LGh 4 127353499 2091616800 17 0 :=
  lchk_sound [] lsk_nil
    4 127353499 2091616800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover31 : LGh 4 1655595487 27191023600 17 0 :=
  lchk_sound [] lsk_nil
    4 1655595487 27191023600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover32 : LGh 4 21522741331 353483312000 17 0 :=
  lchk_sound [] lsk_nil
    4 21522741331 353483312000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover33 : LGh 4 279795637303 4595283061200 17 0 :=
  lchk_sound [] lsk_nil
    4 279795637303 4595283061200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover34 : LGh 4 3637343284939 59738679800800 17 0 :=
  lchk_sound [] lsk_nil
    4 3637343284939 59738679800800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover35 : LGh 4 47285462704207 776602837415600 17 0 :=
  lchk_sound [] lsk_nil
    4 47285462704207 776602837415600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover36 : LGh 4 614711015154691 10095836886408000 17 0 :=
  lchk_sound [] lsk_nil
    4 614711015154691 10095836886408000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover37 : LGh 4 31213 509782 17 0 :=
  lchk_sound [] lsk_nil
    4 31213 509782 17 0 (by decide +kernel) rfl (by decide)

private theorem cover38 : LGh 4 405769 6663579 17 0 :=
  lchk_sound [] lsk_nil
    4 405769 6663579 17 0 (by decide +kernel) rfl (by decide)

private theorem cover39 : LGh 4 5274997 86662940 17 0 :=
  lchk_sound [] lsk_nil
    4 5274997 86662940 17 0 (by decide +kernel) rfl (by decide)

private theorem cover40 : LGh 4 68574961 1126654633 17 0 :=
  lchk_sound [] lsk_nil
    4 68574961 1126654633 17 0 (by decide +kernel) rfl (by decide)

private theorem cover41 : LGh 4 891474493 14646546642 17 0 :=
  lchk_sound [] lsk_nil
    4 891474493 14646546642 17 0 (by decide +kernel) rfl (by decide)

private theorem cover42 : LGh 4 11589168409 190405142759 17 0 :=
  lchk_sound [] lsk_nil
    4 11589168409 190405142759 17 0 (by decide +kernel) rfl (by decide)

private theorem cover43 : LGh 4 150659189317 2475266892280 17 0 :=
  lchk_sound [] lsk_nil
    4 150659189317 2475266892280 17 0 (by decide +kernel) rfl (by decide)

private theorem cover44 : LGh 4 1958569461121 32178469636053 17 0 :=
  lchk_sound [] lsk_nil
    4 1958569461121 32178469636053 17 0 (by decide +kernel) rfl (by decide)

private theorem cover45 : LGh 4 25461402994573 418320105305102 17 0 :=
  lchk_sound [] lsk_nil
    4 25461402994573 418320105305102 17 0 (by decide +kernel) rfl (by decide)

private theorem cover46 : LGh 4 330998238929449 5438161369002739 17 0 :=
  lchk_sound [] lsk_nil
    4 330998238929449 5438161369002739 17 0 (by decide +kernel) rfl (by decide)

private theorem cover47 : LGh 4 218491 3568656 17 0 :=
  lchk_sound [] lsk_nil
    4 218491 3568656 17 0 (by decide +kernel) rfl (by decide)

private theorem cover48 : LGh 4 2840383 46647432 17 0 :=
  lchk_sound [] lsk_nil
    4 2840383 46647432 17 0 (by decide +kernel) rfl (by decide)

private theorem cover49 : LGh 4 36924979 606671520 17 0 :=
  lchk_sound [] lsk_nil
    4 36924979 606671520 17 0 (by decide +kernel) rfl (by decide)

private theorem cover50 : LGh 4 480024727 7886984664 17 0 :=
  lchk_sound [] lsk_nil
    4 480024727 7886984664 17 0 (by decide +kernel) rfl (by decide)

private theorem cover51 : LGh 4 6240321451 102531055536 17 0 :=
  lchk_sound [] lsk_nil
    4 6240321451 102531055536 17 0 (by decide +kernel) rfl (by decide)

private theorem cover52 : LGh 4 81124178863 1332903976872 17 0 :=
  lchk_sound [] lsk_nil
    4 81124178863 1332903976872 17 0 (by decide +kernel) rfl (by decide)

private theorem cover53 : LGh 4 1054614325219 17327751954240 17 0 :=
  lchk_sound [] lsk_nil
    4 1054614325219 17327751954240 17 0 (by decide +kernel) rfl (by decide)

private theorem cover54 : LGh 4 13709986227847 225260775660024 17 0 :=
  lchk_sound [] lsk_nil
    4 13709986227847 225260775660024 17 0 (by decide +kernel) rfl (by decide)

private theorem cover55 : LGh 4 178229820962011 2928390083835216 17 0 :=
  lchk_sound [] lsk_nil
    4 178229820962011 2928390083835216 17 0 (by decide +kernel) rfl (by decide)

private theorem cover56 : LGh 4 1529437 24980774 17 0 :=
  lchk_sound [] lsk_nil
    4 1529437 24980774 17 0 (by decide +kernel) rfl (by decide)

private theorem cover57 : LGh 4 19882681 326534403 17 0 :=
  lchk_sound [] lsk_nil
    4 19882681 326534403 17 0 (by decide +kernel) rfl (by decide)

private theorem cover58 : LGh 4 258474853 4246731580 17 0 :=
  lchk_sound [] lsk_nil
    4 258474853 4246731580 17 0 (by decide +kernel) rfl (by decide)

private theorem cover59 : LGh 4 3360173089 55209294881 17 0 :=
  lchk_sound [] lsk_nil
    4 3360173089 55209294881 17 0 (by decide +kernel) rfl (by decide)

private theorem cover60 : LGh 4 43682250157 717722617794 17 0 :=
  lchk_sound [] lsk_nil
    4 43682250157 717722617794 17 0 (by decide +kernel) rfl (by decide)

private theorem cover61 : LGh 4 567869252041 9330395815663 17 0 :=
  lchk_sound [] lsk_nil
    4 567869252041 9330395815663 17 0 (by decide +kernel) rfl (by decide)

private theorem cover62 : LGh 4 7382300276533 121295147387960 17 0 :=
  lchk_sound [] lsk_nil
    4 7382300276533 121295147387960 17 0 (by decide +kernel) rfl (by decide)

private theorem cover63 : LGh 4 95969903594929 1576836917827821 17 0 :=
  lchk_sound [] lsk_nil
    4 95969903594929 1576836917827821 17 0 (by decide +kernel) rfl (by decide)

private theorem cover64 : LGh 4 1247608746734077 20498879933546014 17 0 :=
  lchk_sound [] lsk_nil
    4 1247608746734077 20498879933546014 17 0 (by decide +kernel) rfl (by decide)

private theorem cover65 : LGh 4 10706059 174865600 17 0 :=
  lchk_sound [] lsk_nil
    4 10706059 174865600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover66 : LGh 4 139178767 2285743200 17 0 :=
  lchk_sound [] lsk_nil
    4 139178767 2285743200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover67 : LGh 4 1809323971 29727152000 17 0 :=
  lchk_sound [] lsk_nil
    4 1809323971 29727152000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover68 : LGh 4 23521211623 386465466400 17 0 :=
  lchk_sound [] lsk_nil
    4 23521211623 386465466400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover69 : LGh 4 305775751099 5024063553600 17 0 :=
  lchk_sound [] lsk_nil
    4 305775751099 5024063553600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover70 : LGh 4 3975084764287 65312838687200 17 0 :=
  lchk_sound [] lsk_nil
    4 3975084764287 65312838687200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover71 : LGh 4 51676101935731 849066915424000 17 0 :=
  lchk_sound [] lsk_nil
    4 51676101935731 849066915424000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover72 : LGh 4 671789325164503 11037869913002400 17 0 :=
  lchk_sound [] lsk_nil
    4 671789325164503 11037869913002400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover73 : LGh 4 74942413 1224059382 17 0 :=
  lchk_sound [] lsk_nil
    4 74942413 1224059382 17 0 (by decide +kernel) rfl (by decide)

private theorem cover74 : LGh 4 974251369 16000204779 17 0 :=
  lchk_sound [] lsk_nil
    4 974251369 16000204779 17 0 (by decide +kernel) rfl (by decide)

private theorem cover75 : LGh 4 12665267797 208090094940 17 0 :=
  lchk_sound [] lsk_nil
    4 12665267797 208090094940 17 0 (by decide +kernel) rfl (by decide)

private theorem cover76 : LGh 4 164648481361 2705258667033 17 0 :=
  lchk_sound [] lsk_nil
    4 164648481361 2705258667033 17 0 (by decide +kernel) rfl (by decide)

private theorem cover77 : LGh 4 2140430257693 35168450104242 17 0 :=
  lchk_sound [] lsk_nil
    4 2140430257693 35168450104242 17 0 (by decide +kernel) rfl (by decide)

private theorem cover78 : LGh 4 27825593350009 457189938787959 17 0 :=
  lchk_sound [] lsk_nil
    4 27825593350009 457189938787959 17 0 (by decide +kernel) rfl (by decide)

private theorem cover79 : LGh 4 361732713550117 5943469291676280 17 0 :=
  lchk_sound [] lsk_nil
    4 361732713550117 5943469291676280 17 0 (by decide +kernel) rfl (by decide)

private theorem cover80 : LGh 4 524596891 8568415856 17 0 :=
  lchk_sound [] lsk_nil
    4 524596891 8568415856 17 0 (by decide +kernel) rfl (by decide)

private theorem cover81 : LGh 4 6819759583 112001435832 17 0 :=
  lchk_sound [] lsk_nil
    4 6819759583 112001435832 17 0 (by decide +kernel) rfl (by decide)

private theorem cover82 : LGh 4 88656874579 1456630695520 17 0 :=
  lchk_sound [] lsk_nil
    4 88656874579 1456630695520 17 0 (by decide +kernel) rfl (by decide)

private theorem cover83 : LGh 4 1152539369527 18936811071464 17 0 :=
  lchk_sound [] lsk_nil
    4 1152539369527 18936811071464 17 0 (by decide +kernel) rfl (by decide)

private theorem cover84 : LGh 4 14983011803851 246179155958736 17 0 :=
  lchk_sound [] lsk_nil
    4 14983011803851 246179155958736 17 0 (by decide +kernel) rfl (by decide)

private theorem cover85 : LGh 4 194779153450063 3200329639493272 17 0 :=
  lchk_sound [] lsk_nil
    4 194779153450063 3200329639493272 17 0 (by decide +kernel) rfl (by decide)

private theorem cover86 : LGh 4 3672178237 59978911174 17 0 :=
  lchk_sound [] lsk_nil
    4 3672178237 59978911174 17 0 (by decide +kernel) rfl (by decide)

private theorem cover87 : LGh 4 47738317081 784010053203 17 0 :=
  lchk_sound [] lsk_nil
    4 47738317081 784010053203 17 0 (by decide +kernel) rfl (by decide)

private theorem cover88 : LGh 4 620598122053 10196414899580 17 0 :=
  lchk_sound [] lsk_nil
    4 620598122053 10196414899580 17 0 (by decide +kernel) rfl (by decide)

private theorem cover89 : LGh 4 8067775586689 132557677902481 17 0 :=
  lchk_sound [] lsk_nil
    4 8067775586689 132557677902481 17 0 (by decide +kernel) rfl (by decide)

private theorem cover90 : LGh 4 104881082626957 1723254096940194 17 0 :=
  lchk_sound [] lsk_nil
    4 104881082626957 1723254096940194 17 0 (by decide +kernel) rfl (by decide)

private theorem cover91 : LGh 4 25705247659 419852378400 17 0 :=
  lchk_sound [] lsk_nil
    4 25705247659 419852378400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover92 : LGh 4 334168219567 5488070374800 17 0 :=
  lchk_sound [] lsk_nil
    4 334168219567 5488070374800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover93 : LGh 4 4344186854371 71374904328000 17 0 :=
  lchk_sound [] lsk_nil
    4 4344186854371 71374904328000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover94 : LGh 4 56474429106823 927903745719600 17 0 :=
  lchk_sound [] lsk_nil
    4 56474429106823 927903745719600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover95 : LGh 4 734167578388699 12062778683810400 17 0 :=
  lchk_sound [] lsk_nil
    4 734167578388699 12062778683810400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover96 : LGh 4 179936733613 2938966648982 17 0 :=
  lchk_sound [] lsk_nil
    4 179936733613 2938966648982 17 0 (by decide +kernel) rfl (by decide)

private theorem cover97 : LGh 4 2339177536969 38416492625979 17 0 :=
  lchk_sound [] lsk_nil
    4 2339177536969 38416492625979 17 0 (by decide +kernel) rfl (by decide)

private theorem cover98 : LGh 4 30409307980597 499624330326940 17 0 :=
  lchk_sound [] lsk_nil
    4 30409307980597 499624330326940 17 0 (by decide +kernel) rfl (by decide)

private theorem cover99 : LGh 4 395321003747761 6495326220439433 17 0 :=
  lchk_sound [] lsk_nil
    4 395321003747761 6495326220439433 17 0 (by decide +kernel) rfl (by decide)

private theorem cover100 : LGh 4 1259557135291 20572766543056 17 0 :=
  lchk_sound [] lsk_nil
    4 1259557135291 20572766543056 17 0 (by decide +kernel) rfl (by decide)

private theorem cover101 : LGh 4 16374242758783 268915448384232 17 0 :=
  lchk_sound [] lsk_nil
    4 16374242758783 268915448384232 17 0 (by decide +kernel) rfl (by decide)

private theorem cover102 : LGh 4 212865155864179 3497370312319520 17 0 :=
  lchk_sound [] lsk_nil
    4 212865155864179 3497370312319520 17 0 (by decide +kernel) rfl (by decide)

private theorem cover103 : LGh 4 8816899947037 144009365801574 17 0 :=
  lchk_sound [] lsk_nil
    4 8816899947037 144009365801574 17 0 (by decide +kernel) rfl (by decide)

private theorem cover104 : LGh 4 114619699311481 1882408138692003 17 0 :=
  lchk_sound [] lsk_nil
    4 114619699311481 1882408138692003 17 0 (by decide +kernel) rfl (by decide)

private theorem cover105 : LGh 4 61718299629259 1008065560611200 17 0 :=
  lchk_sound [] lsk_nil
    4 61718299629259 1008065560611200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover106 : LGh 4 802337895180367 13176856970846400 17 0 :=
  lchk_sound [] lsk_nil
    4 802337895180367 13176856970846400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover107 : LGh 4 432028097404813 7056458924278582 17 0 :=
  lchk_sound [] lsk_nil
    4 432028097404813 7056458924278582 17 0 (by decide +kernel) rfl (by decide)

private theorem seed1 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 1 * 13 ^ b) * 17 ^ 4 < NB) : Seed 1 b := by
  have hmax : b ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 1 * 13 ^ 13) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 91) (s := 1456) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover0
  · exact seed_of_checks (u := 1183) (s := 19032) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover1
  · exact seed_of_checks (u := 15379) (s := 247520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover2
  · exact seed_of_checks (u := 199927) (s := 3217864) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover3
  · exact seed_of_checks (u := 2599051) (s := 41832336) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover4
  · exact seed_of_checks (u := 33787663) (s := 543820472) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover5
  · exact seed_of_checks (u := 439239619) (s := 7069666240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover6
  · exact seed_of_checks (u := 5710115047) (s := 91905661224) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover7
  · exact seed_of_checks (u := 74231495611) (s := 1194773596016) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover8
  · exact seed_of_checks (u := 965009442943) (s := 15532056748312) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover9
  · exact seed_of_checks (u := 12545122758259) (s := 201916737728160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover10
  · exact seed_of_checks (u := 163086595857367) (s := 2624917590466184) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover11

private theorem seed2 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 2 * 13 ^ b) * 17 ^ 4 < NB) : Seed 2 b := by
  have hmax : b ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 2 * 13 ^ 13) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 637) (s := 10374) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover13
  · exact seed_of_checks (u := 8281) (s := 135603) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover15
  · exact seed_of_checks (u := 107653) (s := 1763580) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover16
  · exact seed_of_checks (u := 1399489) (s := 22927281) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover17
  · exact seed_of_checks (u := 18193357) (s := 298055394) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover18
  · exact seed_of_checks (u := 236513641) (s := 3874720863) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover19
  · exact seed_of_checks (u := 3074677333) (s := 50371371960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover20
  · exact seed_of_checks (u := 39970805329) (s := 654827836221) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover21
  · exact seed_of_checks (u := 519620469277) (s := 8512761871614) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover22
  · exact seed_of_checks (u := 6755066100601) (s := 110665904331723) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover23
  · exact seed_of_checks (u := 87815859307813) (s := 1438656756313140) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover24
  · exact seed_of_checks (u := 1141606171001569) (s := 18702537832071561) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover25

private theorem seed3 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 3 * 13 ^ b) * 17 ^ 4 < NB) : Seed 3 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 3 * 13 ^ 12) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4459) (s := 72800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover26
  · exact seed_of_checks (u := 57967) (s := 951600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover27
  · exact seed_of_checks (u := 753571) (s := 12376000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover28
  · exact seed_of_checks (u := 9796423) (s := 160893200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover29
  · exact seed_of_checks (u := 127353499) (s := 2091616800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover30
  · exact seed_of_checks (u := 1655595487) (s := 27191023600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover31
  · exact seed_of_checks (u := 21522741331) (s := 353483312000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover32
  · exact seed_of_checks (u := 279795637303) (s := 4595283061200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover33
  · exact seed_of_checks (u := 3637343284939) (s := 59738679800800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover34
  · exact seed_of_checks (u := 47285462704207) (s := 776602837415600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover35
  · exact seed_of_checks (u := 614711015154691) (s := 10095836886408000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover36

private theorem seed4 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 4 * 13 ^ b) * 17 ^ 4 < NB) : Seed 4 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 4 * 13 ^ 11) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 31213) (s := 509782) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover37
  · exact seed_of_checks (u := 405769) (s := 6663579) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover38
  · exact seed_of_checks (u := 5274997) (s := 86662940) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover39
  · exact seed_of_checks (u := 68574961) (s := 1126654633) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover40
  · exact seed_of_checks (u := 891474493) (s := 14646546642) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover41
  · exact seed_of_checks (u := 11589168409) (s := 190405142759) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover42
  · exact seed_of_checks (u := 150659189317) (s := 2475266892280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover43
  · exact seed_of_checks (u := 1958569461121) (s := 32178469636053) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover44
  · exact seed_of_checks (u := 25461402994573) (s := 418320105305102) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover45
  · exact seed_of_checks (u := 330998238929449) (s := 5438161369002739) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover46

private theorem seed5 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 5 * 13 ^ b) * 17 ^ 4 < NB) : Seed 5 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 5 * 13 ^ 10) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 218491) (s := 3568656) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover47
  · exact seed_of_checks (u := 2840383) (s := 46647432) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover48
  · exact seed_of_checks (u := 36924979) (s := 606671520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover49
  · exact seed_of_checks (u := 480024727) (s := 7886984664) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover50
  · exact seed_of_checks (u := 6240321451) (s := 102531055536) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover51
  · exact seed_of_checks (u := 81124178863) (s := 1332903976872) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover52
  · exact seed_of_checks (u := 1054614325219) (s := 17327751954240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover53
  · exact seed_of_checks (u := 13709986227847) (s := 225260775660024) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover54
  · exact seed_of_checks (u := 178229820962011) (s := 2928390083835216) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover55

private theorem seed6 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 6 * 13 ^ b) * 17 ^ 4 < NB) : Seed 6 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 6 * 13 ^ 10) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1529437) (s := 24980774) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover56
  · exact seed_of_checks (u := 19882681) (s := 326534403) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover57
  · exact seed_of_checks (u := 258474853) (s := 4246731580) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover58
  · exact seed_of_checks (u := 3360173089) (s := 55209294881) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover59
  · exact seed_of_checks (u := 43682250157) (s := 717722617794) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover60
  · exact seed_of_checks (u := 567869252041) (s := 9330395815663) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover61
  · exact seed_of_checks (u := 7382300276533) (s := 121295147387960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover62
  · exact seed_of_checks (u := 95969903594929) (s := 1576836917827821) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover63
  · exact seed_of_checks (u := 1247608746734077) (s := 20498879933546014) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover64

private theorem seed7 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 7 * 13 ^ b) * 17 ^ 4 < NB) : Seed 7 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 7 * 13 ^ 9) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 10706059) (s := 174865600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover65
  · exact seed_of_checks (u := 139178767) (s := 2285743200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover66
  · exact seed_of_checks (u := 1809323971) (s := 29727152000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover67
  · exact seed_of_checks (u := 23521211623) (s := 386465466400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover68
  · exact seed_of_checks (u := 305775751099) (s := 5024063553600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover69
  · exact seed_of_checks (u := 3975084764287) (s := 65312838687200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover70
  · exact seed_of_checks (u := 51676101935731) (s := 849066915424000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover71
  · exact seed_of_checks (u := 671789325164503) (s := 11037869913002400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover72

private theorem seed8 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 8 * 13 ^ b) * 17 ^ 4 < NB) : Seed 8 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 8 * 13 ^ 8) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 74942413) (s := 1224059382) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover73
  · exact seed_of_checks (u := 974251369) (s := 16000204779) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover74
  · exact seed_of_checks (u := 12665267797) (s := 208090094940) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover75
  · exact seed_of_checks (u := 164648481361) (s := 2705258667033) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover76
  · exact seed_of_checks (u := 2140430257693) (s := 35168450104242) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover77
  · exact seed_of_checks (u := 27825593350009) (s := 457189938787959) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover78
  · exact seed_of_checks (u := 361732713550117) (s := 5943469291676280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover79

private theorem seed9 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 9 * 13 ^ b) * 17 ^ 4 < NB) : Seed 9 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 9 * 13 ^ 7) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 524596891) (s := 8568415856) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover80
  · exact seed_of_checks (u := 6819759583) (s := 112001435832) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover81
  · exact seed_of_checks (u := 88656874579) (s := 1456630695520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover82
  · exact seed_of_checks (u := 1152539369527) (s := 18936811071464) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover83
  · exact seed_of_checks (u := 14983011803851) (s := 246179155958736) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover84
  · exact seed_of_checks (u := 194779153450063) (s := 3200329639493272) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover85

private theorem seed10 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 10 * 13 ^ b) * 17 ^ 4 < NB) : Seed 10 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 10 * 13 ^ 6) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3672178237) (s := 59978911174) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover86
  · exact seed_of_checks (u := 47738317081) (s := 784010053203) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover87
  · exact seed_of_checks (u := 620598122053) (s := 10196414899580) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover88
  · exact seed_of_checks (u := 8067775586689) (s := 132557677902481) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover89
  · exact seed_of_checks (u := 104881082626957) (s := 1723254096940194) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover90

private theorem seed11 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 11 * 13 ^ b) * 17 ^ 4 < NB) : Seed 11 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 11 * 13 ^ 6) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 25705247659) (s := 419852378400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover91
  · exact seed_of_checks (u := 334168219567) (s := 5488070374800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover92
  · exact seed_of_checks (u := 4344186854371) (s := 71374904328000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover93
  · exact seed_of_checks (u := 56474429106823) (s := 927903745719600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover94
  · exact seed_of_checks (u := 734167578388699) (s := 12062778683810400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover95

private theorem seed12 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 12 * 13 ^ b) * 17 ^ 4 < NB) : Seed 12 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 12 * 13 ^ 5) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 179936733613) (s := 2938966648982) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover96
  · exact seed_of_checks (u := 2339177536969) (s := 38416492625979) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover97
  · exact seed_of_checks (u := 30409307980597) (s := 499624330326940) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover98
  · exact seed_of_checks (u := 395321003747761) (s := 6495326220439433) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover99

private theorem seed13 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 13 * 13 ^ b) * 17 ^ 4 < NB) : Seed 13 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 13 * 13 ^ 4) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1259557135291) (s := 20572766543056) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover100
  · exact seed_of_checks (u := 16374242758783) (s := 268915448384232) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover101
  · exact seed_of_checks (u := 212865155864179) (s := 3497370312319520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover102

private theorem seed14 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 14 * 13 ^ b) * 17 ^ 4 < NB) : Seed 14 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 14 * 13 ^ 3) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 8816899947037) (s := 144009365801574) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover103
  · exact seed_of_checks (u := 114619699311481) (s := 1882408138692003) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover104

private theorem seed15 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 15 * 13 ^ b) * 17 ^ 4 < NB) : Seed 15 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 15 * 13 ^ 3) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 61718299629259) (s := 1008065560611200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover105
  · exact seed_of_checks (u := 802337895180367) (s := 13176856970846400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover106

private theorem seed16 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 16 * 13 ^ b) * 17 ^ 4 < NB) : Seed 16 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 16 * 13 ^ 2) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 432028097404813) (s := 7056458924278582) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cover107

private theorem seed_all {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 9 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB) : Seed a b := by
  have hmax : a ≤ 16 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 17 * 13 ^ 1) * 17 ^ 4))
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

/- Since σ(9) = 13 and 13 divides n, the excess is a multiple of 13.
   For 78 include the first new prime, which abundance forces below 45. -/
private lemma tiny_sub {m n : ℕ} (hd : m ∣ n) (hn : n ≠ 0) {T : Finset ℕ}
    (h : ∀ d ∈ T, m % d = 0 ∧ d < m) : T ⊆ n.properDivisors := by
  intro d hD
  exact prop_mono hd hn (Nat.mem_properDivisors.mpr
    ⟨Nat.dvd_of_mod_eq_zero (h d hD).1, (h d hD).2⟩)

private lemma gap78 {q n : ℕ} (hp : q.Prime) (hl : 17 ≤ q) (hu : q ≤ 44)
    (hd : 819 * q ∣ n) (hn : n ≠ 0) : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = 78 := by
  interval_cases q
  · exact ⟨{1,21,39,17}, tiny_sub hd hn (by decide), by decide⟩
  · exact False.elim ((by decide : ¬ Nat.Prime 18) hp)
  · exact ⟨{7,13,39,19}, tiny_sub hd hn (by decide), by decide⟩
  · exact False.elim ((by decide : ¬ Nat.Prime 20) hp)
  · exact False.elim ((by decide : ¬ Nat.Prime 21) hp)
  · exact False.elim ((by decide : ¬ Nat.Prime 22) hp)
  · exact ⟨{3,13,39,23}, tiny_sub hd hn (by decide), by decide⟩
  · exact False.elim ((by decide : ¬ Nat.Prime 24) hp)
  · exact False.elim ((by decide : ¬ Nat.Prime 25) hp)
  · exact False.elim ((by decide : ¬ Nat.Prime 26) hp)
  · exact False.elim ((by decide : ¬ Nat.Prime 27) hp)
  · exact False.elim ((by decide : ¬ Nat.Prime 28) hp)
  · exact ⟨{1,9,39,29}, tiny_sub hd hn (by decide), by decide⟩
  · exact False.elim ((by decide : ¬ Nat.Prime 30) hp)
  · exact ⟨{1,7,39,31}, tiny_sub hd hn (by decide), by decide⟩
  · exact False.elim ((by decide : ¬ Nat.Prime 32) hp)
  · exact False.elim ((by decide : ¬ Nat.Prime 33) hp)
  · exact False.elim ((by decide : ¬ Nat.Prime 34) hp)
  · exact False.elim ((by decide : ¬ Nat.Prime 35) hp)
  · exact False.elim ((by decide : ¬ Nat.Prime 36) hp)
  · exact ⟨{7,13,21,37}, tiny_sub hd hn (by decide), by decide⟩
  · exact False.elim ((by decide : ¬ Nat.Prime 38) hp)
  · exact False.elim ((by decide : ¬ Nat.Prime 39) hp)
  · exact False.elim ((by decide : ¬ Nat.Prime 40) hp)
  · exact ⟨{3,13,21,41}, tiny_sub hd hn (by decide), by decide⟩
  · exact False.elim ((by decide : ¬ Nat.Prime 42) hp)
  · exact ⟨{1,13,21,43}, tiny_sub hd hn (by decide), by decide⟩
  · exact False.elim ((by decide : ¬ Nat.Prime 44) hp)

private lemma tiny {q n t : ℕ} (hp : q.Prime) (hl : 17 ≤ q) (hu : q ≤ 44)
    (hd : 819 * q ∣ n) (hn : n ≠ 0) (ht : 0 < t) (hsm : t < 79) (hm : 13 ∣ t) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  have hb := (dvd_mul_right 819 q).trans hd
  have hcases : t = 13 ∨ t = 26 ∨ t = 39 ∨ t = 52 ∨ t = 65 ∨ t = 78 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨{13}, tiny_sub hb hn (by decide), by decide⟩
  · exact ⟨{1,3,9,13}, tiny_sub hb hn (by decide), by decide⟩
  · exact ⟨{39}, tiny_sub hb hn (by decide), by decide⟩
  · exact ⟨{13,39}, tiny_sub hb hn (by decide), by decide⟩
  · exact ⟨{1,3,9,13,39}, tiny_sub hb hn (by decide), by decide⟩
  · exact gap78 hp hl hu hd hn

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

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (9 * u0).divisors, d = S0)
    (hcov0 : Cov (9 * u0)) (h819 : 819 ∣ 9 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 9 * u0)
    (hs13 : 13 ∣ S0) (hr : S0 * 72 ≤ 1183 * u0) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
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
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 h17) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans h17 g1)
  have hb2 : 91 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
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
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  have hq1le := exclude_large hcs rfl hr
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 79
  · have hqD : 819 * q1 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
      rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
        9 * u0 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring]
      exact Nat.mul_dvd_mul h819 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_pow_self q1 (by omega : e1 ≠ 0)) _) _) _)
    have hd13 := (by decide : 13 ∣ 819).trans (h819.trans hdvd1)
    obtain ⟨T,hT,hs⟩ := tiny hq1 h17 hq1le hqD (by omega) (by omega) hsm
      (Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left hs13 _) _) _) _) (dvd_mul_of_dvd_right hd13 _))
    exact finish T hT hs
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have d1 : 819 ∣ 9 * (u0 * q1 ^ e1) := h819.trans ⟨q1 ^ e1, by ring⟩
  have d2 : 819 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2) := d1.trans ⟨q2 ^ e2, by ring⟩
  have d3 : 819 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := d2.trans ⟨q3 ^ e3, by ring⟩
  have L1 : 3 * q1 + 158 ≤ ∑ d ∈ (9 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) h819 (by omega) hcov0 L1 e1
  rw [show 9 * u0 * q1 ^ e1 = 9 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 3 * q2 + 158 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 d1 (by omega) cov1 L2 e2
  rw [show 9 * (u0 * q1 ^ e1) * q2 ^ e2 = 9 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 3 * q3 + 158 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 d2 (by omega) cov2 L3 e3
  rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 3 * q4 + 158 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 d3 (by omega) cov3 L4 e4
  rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 9 * (7 ^ a * 13 ^ b) := by
  rw [show 9 * (7 ^ a * 13 ^ b) = 3 ^ 2 * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma2 (a b : ℕ) :
    ∑ d ∈ (9 * (7 ^ a * 13 ^ b)).divisors, d = 13 * sigmaPE 7 a * sigmaPE 13 b := by
  have hn : ¬ 13 ∣ 9 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 13).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 13 ∣ 9) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    show (9 : ℕ) = 3 ^ 2 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 9 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (9 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (9 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * 13 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 13) (by decide) hb)
  have hcov : Cov (9 * (7 ^ a * 13 ^ b)) := by
    obtain ⟨j,rfl⟩ : ∃ j, a = j+1 := ⟨a-1,by omega⟩
    rw [show 9 * (7 ^ (j + 1) * 13 ^ b) = 9 * 13 ^ b * 7 ^ (j + 1) by ring]
    exact cov7 hb j
  have small : 9 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 9 * (7 ^ a * 13 ^ b) * 17 ^ 4 =
      9 * (7 ^ a * 13 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  exact core_gen hu0 (sigma2 a b) hcov (base_dvd ha hb) (fun q hq h => nd_zero hq h)
    (dvd_mul_of_dvd_left (dvd_mul_right 13 _) _) (seed_ratio a b) (seed_all ha hb small)
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Square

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
    (c22 : Closes [(3,3,true),(7,2,true),(13,2,true)] 17 4 (10^21))
    (c4 : Closes [(3,3,true),(7,4,true),(13,1,false)] 17 4 (10^21))
    (c3 : Closes [(3,3,true),(7,3,true),(13,1,false)] 17 4 (10^21))
    (c1 : Closes [(3,3,true),(7,1,true),(13,1,false)] 17 4 (10^21))
    (chi : Closes [(3,4,false),(7,1,false),(13,1,false)] 17 4 (10^21)) :
    Closes [(3,2,false),(7,1,false),(13,1,false)] 17 4 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ hp
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, he, _⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h13 with ⟨_, rfl, hb, _⟩
  change 2 ≤ e at he
  change 1 ≤ a at ha
  change 1 ≤ b at hb
  intro n hn hW hdef
  by_cases hhi : 4 ≤ e
  · exact chi [(3,e),(7,a),(13,b)] ys
      ⟨.cons ⟨(by decide : Nat.Prime 3), rfl, hhi, by simp⟩ (.cons ⟨(by decide : Nat.Prime 7), rfl, ha, by simp⟩
        (.cons ⟨(by decide : Nat.Prime 13), rfl, hb, by simp⟩ .nil)), hys, hlen⟩ hp hn hW hdef
  have hcubic : e = 3 → (a = 2 ∧ b = 2) ∨ a = 4 ∨ a = 3 ∨ a = 1 → False := by
    rintro rfl (⟨rfl, rfl⟩ | rfl | rfl | rfl)
    · exact c22 [(3,3),(7,2),(13,2)] ys
        ⟨.cons ⟨(by decide : Nat.Prime 3), rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨(by decide : Nat.Prime 7), rfl,le_rfl,fun _ => rfl⟩
          (.cons ⟨(by decide : Nat.Prime 13), rfl,le_rfl,fun _ => rfl⟩ .nil)), hys, hlen⟩ hp hn hW hdef
    · exact c4 [(3,3),(7,4),(13,b)] ys
        ⟨.cons ⟨(by decide : Nat.Prime 3), rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨(by decide : Nat.Prime 7), rfl,le_rfl,fun _ => rfl⟩
          (.cons ⟨(by decide : Nat.Prime 13), rfl,hb,by simp⟩ .nil)), hys, hlen⟩ hp hn hW hdef
    · exact c3 [(3,3),(7,3),(13,b)] ys
        ⟨.cons ⟨(by decide : Nat.Prime 3), rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨(by decide : Nat.Prime 7), rfl,le_rfl,fun _ => rfl⟩
          (.cons ⟨(by decide : Nat.Prime 13), rfl,hb,by simp⟩ .nil)), hys, hlen⟩ hp hn hW hdef
    · exact c1 [(3,3),(7,1),(13,b)] ys
        ⟨.cons ⟨(by decide : Nat.Prime 3), rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨(by decide : Nat.Prime 7), rfl,le_rfl,fun _ => rfl⟩
          (.cons ⟨(by decide : Nat.Prime 13), rfl,hb,by simp⟩ .nil)), hys, hlen⟩ hp hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 3 ^ e * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  rcases (by omega : e = 2 ∨ e = 3) with rfl | rfl
  · exact Square.core ha hb hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · have hex := hcubic rfl
    exact Cubic.core ha hb (fun h => hex (.inr (.inr (.inr h))))
      (fun h => hex (.inr (.inr (.inl h)))) (fun h => hex (.inr (.inl h)))
      (fun h => hex (.inl h)) hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H1.lean
-- Use the sorted support argument of OddWeirdCover.sorted_support for the first three primes.
private lemma support {n : ℕ} (hn : n ≠ 0) (ho : Odd n) (hcard : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : 13 ∣ n) :
    ∃ q r s t, n.primeFactors.sort = [3,7,13,q,r,s,t] := by
  have info (p : ℕ) (hp : p ∈ n.primeFactors.sort) :
      p.Prime ∧ Odd p ∧ p ≠ 5 ∧ p ≠ 11 := by
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hd := Nat.dvd_of_mem_primeFactors hm
    exact ⟨Nat.prime_of_mem_primeFactors hm, ho.of_dvd_nat hd,
      fun heq => h5 (heq ▸ hd), fun heq => h11 (heq ▸ hd)⟩
  have hlen : n.primeFactors.sort.length = 7 := by simpa using hcard
  have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩ : p ∈ n.primeFactors)
  have m3 := hmem (by decide) h3
  have m7 := hmem (by decide) h7
  have m13 := hmem (by decide) h13
  have ord : n.primeFactors.sort.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  generalize n.primeFactors.sort = L at info hlen m3 m7 m13 ord ⊢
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
    obtain ⟨_, ⟨k,hk⟩, hn5, _⟩ := info b (by simp)
    rcases List.mem_cons.mp (List.mem_cons.mp m7 |>.resolve_left (by decide)) with h | h
    · exact h.symm
    · have := hb 7 h
      omega
  subst b
  have c13 : c = 13 := by
    obtain ⟨hp, ⟨k,hk⟩, _, hn11⟩ := info c (by simp)
    have hn9 : c ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
    have h := (List.mem_cons.mp m13).resolve_left (by decide)
    rcases List.mem_cons.mp ((List.mem_cons.mp h).resolve_left (by decide)) with h | h
    · exact h.symm
    · have := hc 13 h
      omega
  exact ⟨q,r,s,t, by rw [c13]⟩

private lemma finish {n : ℕ} (cl : Closes [(3,2,false),(7,1,false),(13,1,false)] 17 4 (10^21))
    (hn : n < 10^21) (ho : Odd n) (ha : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 7)
    (he : 2 ≤ n.factorization 3) (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : 13 ∣ n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rintro rfl; exact h5 (dvd_zero _)
  obtain ⟨q,r,s,t,hsort⟩ := support hn0 ho hc h3 h5 h7 h11 h13
  have hi (p : ℕ) (hp : p ∈ [3,7,13,q,r,s,t]) : p.Prime ∧ Odd p ∧ 0 < n.factorization p := by
    rw [← hsort] at hp
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hp' := Nat.prime_of_mem_primeFactors hm
    have hd' := Nat.dvd_of_mem_primeFactors hm
    exact ⟨hp', ho.of_dvd_nat hd', hp'.factorization_pos_of_dvd hn0 hd'⟩
  have horder := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at horder
  have tail : [13,q,r,s,t].Pairwise (· < ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp horder).2).2
  obtain ⟨hl0,ht0⟩ := List.pairwise_cons.mp tail
  obtain ⟨hl1,ht1⟩ := List.pairwise_cons.mp ht0
  obtain ⟨hl2,ht2⟩ := List.pairwise_cons.mp ht1
  obtain ⟨hl3,_⟩ := List.pairwise_cons.mp ht2
  have h13q := hl0 q (by simp)
  have hqr := hl1 r (by simp)
  have hrs := hl2 s (by simp)
  have hst := hl3 t (by simp)
  obtain ⟨pq,oq,eq⟩ := hi q (by simp)
  obtain ⟨pr,orr,er⟩ := hi r (by simp)
  obtain ⟨ps,os,es⟩ := hi s (by simp)
  obtain ⟨pt,ot,et⟩ := hi t (by simp)
  have hn15 : q ≠ 15 := by rintro rfl; exact (by decide : ¬ Nat.Prime 15) pq
  have ⟨_,hq⟩ := oq
  have ⟨_,hr⟩ := orr
  have ⟨_,hs⟩ := os
  have ⟨_,ht⟩ := ot
  let F := fun p => (p, n.factorization p)
  let xs := [F 3,F 7,F 13]
  let ys := [F q,F r,F s,F t]
  have heq : xs ++ ys = [3,7,13,q,r,s,t].map F := rfl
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
      (.cons ⟨(by decide : Nat.Prime 13), rfl,(hi 13 (by simp)).2.2,by simp⟩ .nil)),
    ⟨by change 17 ≤ q; omega,by change 2 < q; omega,pq,oq,eq,
      by change q+2 ≤ r; omega,by change 2 < r; omega,pr,orr,er,
      by change r+2 ≤ s; omega,by change 2 < s; omega,ps,os,es,
      by change s+2 ≤ t; omega,by change 2 < t; omega,pt,ot,et,trivial⟩, rfl⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c22 c4 c3 c1 chi n hn ho ha hd h3 hc he _ h5 h7 h11 h13
  exact finish (close_all c22 c4 c3 c1 chi) hn ho ha hd h3 hc he h5 h7 h11 h13
