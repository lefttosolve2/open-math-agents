import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2

/-
Lift the central divisor interval on 495 through 11 and 5. Low valuations force
a multiple of six as the excess and provide a deficiency bound for each lift.
The other cases reduce to three possible primes via the supplied hypotheses.

Uses the interval and near-perfect search of S105 by @adammcarter, PR #242664.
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

private def Cov (N : ℕ) : Prop :=
  ∀ t, 23 ≤ t → t + 23 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 23 ≤ t → t + 23 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 23 ≤ t → t < 23 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 46 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 23 ≤ t → t + 23 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 23 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 23 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 23 ≤ x := by
        have h0 : p * 23 = 23 * p := Nat.mul_comm p 23
        have : p * 23 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 23 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 46) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 23 ≤ t → t < 23 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 46 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 23 && Nat.ble (s - m - 23) iv.2)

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

private def Res (p n : ℕ) : Prop := ∀ c, c < p → ∃ R : Finset ℕ,
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ 33 ∧ (∑ d ∈ R, d) % p = c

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

private lemma res_ok {p m : ℕ} (hp : p ≤ 11) (l : List ℕ) (hn : nodupBool l = true)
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

private def baseL : List ℕ := [495,165,99,55,45,33,15,11,9,5,3,1]

private lemma approximate (j : ℕ) (h : j ≤ 25) :
    ∃ U ⊆ (495 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 1 := by
  have cert : ∀ i : Fin 26, (subsetSumIvs baseL.tail).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 1)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 1)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL.tail (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL.tail, 495 % d = 0 ∧ d < 495 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 495 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 2*q + 46 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 23 ≤ t) (ht' : t < 23*q + (23 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 23) / q
  have hj : j ≤ 25 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 23 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 23 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 23) q
    have hm := Nat.mod_lt (t - 23) hp.pos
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hd : 495 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hlarge : 495 ≤ M) (hbig : 2 * q + 46 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hd hM hcov hlarge hbig k
    refine cov_lift hq hnd hM (23 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 23 < q * (23 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 23 q
        have := Nat.mod_lt 23 hq.pos
        omega
      have hhi := Nat.mul_div_le 23 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (23 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 495).trans hd) hM
      have aux := Nat.mul_le_mul_right ((∑ d ∈ M.properDivisors, d) - 46) hq9
      rw [Nat.mul_sub, Nat.mul_sub] at aux
      have hx := Nat.mul_le_mul_left q (show 46 ≤ ∑ d ∈ M.properDivisors, d by omega)
      have hy := Nat.mul_le_mul_left q h1
      omega

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma sigma495 : ∑ d ∈ (495 : ℕ).divisors, d = 936 := by
  rw [show (495 : ℕ) = 3^2*5^1*11^1 by decide, sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma root495 : Cov 495 := root_ok (by decide) sigma495 baseL.tail (by decide +kernel)

private lemma repeat_base {m p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp11 : p ≤ 11)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hr : Res p n) (hdiv : n ∣ m)
    (hd : 495 ∣ m*p) (hc : Cov (m*p)) : ∀ b : ℕ, 1 ≤ b → Cov (m * p^b)
  | 0, hb => by omega
  | 1, _ => by simpa using hc
  | b+2, _ => by
    have ih := repeat_base hp hp5 hp11 hm hnd hr hdiv hd hc (b+1) (by omega)
    have hh : p ≤ p^(b+1) := Nat.le_self_pow (by omega) _
    have hl : 0 < m * p^(b+1) := by have := hp.pos; positivity
    have hD := hd.trans (Nat.mul_dvd_mul_left m (dvd_pow_self p (by omega : b+1 ≠ 0)))
    have hS := propsum_mono hD hl.ne'
    have h0 := propsum (by decide : 0 < 495)
    rw [sigma495] at h0
    refine cov_lift hp hnd hm 33 ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨R,hR,hs⟩ := hr c hc
      exact ⟨R, fun d hd => Nat.mem_divisors.mpr ⟨(hR d hd).trans hdiv,hm.ne'⟩,hs⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T,hT.trans (prop_mono ⟨p,by rw [pow_succ _ (b+1),mul_assoc]⟩ (by have := hp.pos; positivity)),hs⟩
    · have hsub : m.divisors ⊆ (m*p^(b+1)).properDivisors := by
        intro d hd
        have dd := Nat.dvd_of_mem_divisors hd
        exact Nat.mem_properDivisors.mpr ⟨dd.trans (dvd_mul_right m _),lt_of_le_of_lt (Nat.le_of_dvd hm dd)
          (by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p^(b+1)) hm)⟩
      have hmono := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
      exact le_trans (by omega) (Nat.mul_le_mul_right (∑ d ∈ (m * p ^ (b+1)).properDivisors, d) hp5)

private lemma initial_cov {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Cov (9*5^a*11^b) := by
  have r11 : Res 11 45 := res_ok (by decide) [45,15,9,5,3,1] (by decide) (by decide) (by decide +kernel)
  have r5 : Res 5 99 := res_ok (by decide) [99,33,11,9,3,1] (by decide) (by decide) (by decide +kernel)
  have h11 : Cov (45*11^b) := repeat_base (by decide) (by decide) (by decide) (by decide) (by decide)
    r11 dvd_rfl (by decide) root495 b hb
  have hd : 99 ∣ 9*11^b := Nat.mul_dvd_mul dvd_rfl (dvd_pow_self 11 (by omega : b ≠ 0))
  rw [mul_right_comm]
  exact repeat_base (by decide) (by decide) (by decide) (by positivity)
    (no_prod (by decide) (by decide) (not_dvd_pow (by decide) (by decide) (by decide)))
    r5 hd (Nat.mul_dvd_mul_right hd 5) (by rw [mul_right_comm]; exact h11) a ha

private lemma large_prop {M : ℕ} (hd : 495 ∣ M) (hp : 0 < M) :
    8 * M ≤ 9 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨a,rfl⟩ := hd
  have ha : 0 < a := by omega
  have hsum := sigma495
  have h := propsum (by decide : 0 < 495)
  rw [hsum] at h
  have hs : ∑ d ∈ (495 : ℕ).properDivisors, d = 441 := Nat.add_right_cancel
    (show (∑ d ∈ (495 : ℕ).properDivisors, d) + 495 = 441 + 495 from h)
  have hsub : (495 : ℕ).properDivisors.image (· * a) ⊆ (495*a).properDivisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have hh := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hh.1 (dvd_refl a), Nat.mul_lt_mul_of_pos_right hh.2 ha⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [Finset.sum_image (fun d _ e _ h => Nat.eq_of_mul_eq_mul_right ha h), ← Finset.sum_mul, hs] at hle
  omega

private def Tail (M q k : ℕ) : Prop :=
  2 * M * (q - k) < (∑ d ∈ M.divisors, d) * q

private lemma peel {M p a q k : ℕ} (hp : p.Prime) (hn : ¬ p ∣ M) (hq : 9 ≤ q) (hl : q ≤ p)
    (hk : k ≤ 3) (h : Tail (M * p ^ a) q k) : Tail M q (k+1) := by
  unfold Tail at *
  rw [sig_mul_pow hp hn] at h
  have h0 : (q - (k+1)) * q ≤ (q-k) * (q-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.sub_mul, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega
  have h1 := sigmaPE_mul_sub_lt_of_le (by omega : 2 ≤ q) hl a
  exact Nat.lt_of_mul_lt_mul_right (calc
    2 * M * (q - (k+1)) * (p ^ a * q) = 2 * (M * p ^ a) * ((q - (k+1)) * q) := by ring
    _ ≤ 2 * (M * p ^ a) * ((q-k) * (q-1)) := Nat.mul_le_mul_left _ h0
    _ = 2 * (M * p ^ a) * (q-k) * (q-1) := by ring
    _ < ((∑ d ∈ M.divisors, d) * sigmaPE p a * q) * (q-1) := Nat.mul_lt_mul_of_pos_right h (by omega)
    _ = ((∑ d ∈ M.divisors, d) * q) * (sigmaPE p a * (q-1)) := by ring
    _ ≤ ((∑ d ∈ M.divisors, d) * q) * (p ^ a * q) := Nat.mul_le_mul_left _ h1.le)

private lemma close_tail {N : ℕ} (hp : 0 < N) (ha : N.Abundant) {q : ℕ} (hq : 9 ≤ q) : Tail N q 0 := by
  have hs := propsum hp
  unfold Nat.Abundant at ha
  exact Nat.mul_lt_mul_of_pos_right (by omega : 2 * N < ∑ d ∈ N.divisors, d) (by omega)

private lemma advance_gap {M q k : ℕ} (hm : 495 ≤ M) (hd : 495 ∣ M)
    (ht : Tail M q k)
    (hg : (∑ d ∈ M.divisors, d) + 6 * k ≤ 2 * M) :
    2*q + 46 ≤ ∑ d ∈ M.properDivisors, d := by
  have hp := large_prop hd (by omega)
  have h := Nat.mul_le_mul_right q hg
  unfold Tail at ht
  rw [Nat.mul_sub] at ht
  rw [add_mul] at h
  have ha : 6 * k * q < 2 * M * k := by omega
  rw [mul_right_comm] at ha
  have := Nat.lt_of_mul_lt_mul_right ha
  omega

private lemma scarce_gap (r x : ℕ) (hr : 19 ≤ r) (hrx : r + 2 ≤ x)
    {A S : ℕ} (h : A = 2475 ∧ S = 4836 ∨ A = 5445 ∧ S = 10374) :
    S * (1+r) * (1+x) + 6 ≠ 2 * (A*r*x) := by
  intro hh
  have h85 : r < 85 := by
    by_contra! hr'
    have hl := Nat.mul_le_mul_right x hr'
    have hu := Nat.mul_le_mul_left r (by omega : 85 ≤ x)
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> nlinarith
  have hd : (2*A*r - S*(1+r)) ∣ (S*(1+r) + 6) := by
    refine ⟨x,?_⟩
    rw [Nat.sub_mul]
    rw [mul_add, mul_one] at hh
    rw [← mul_assoc 2 (A*r) x, ← mul_assoc 2 A r] at hh
    omega
  have hn : ∀ r ∈ Finset.Ico 19 85, ¬ (2*A*r - S*(1+r)) ∣ (S*(1+r) + 6) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  exact hn r (Finset.mem_Ico.mpr ⟨hr,h85⟩) hd

private lemma seed_sig (a b : ℕ) :
    ∑ d ∈ (9*5^a*11^b).divisors, d = 13 * sigmaPE 5 a * sigmaPE 11 b := by
  rw [show 9 = 3^2 by decide,
    sig_mul_pow (by decide) (no_prod (by decide) (by decide)
      (not_dvd_pow (by decide) (by decide) (by decide))),
    sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma seed_low {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hl : a = 1 ∨ b = 1) :
    let M := 9*5^a*11^b
    let S := ∑ d ∈ M.divisors, d
    S + 24 ≤ 2*M ∧ 6 ∣ S ∧ (M < 46000 →
      18 ∣ S ∨ M = 2475 ∧ S = 4836 ∨ M = 5445 ∧ S = 10374) := by
  dsimp only
  rw [seed_sig]
  constructor
  · rcases hl with rfl|rfl
    · have := sigmaPE_mul_sub_lt (by decide : 1 ≤ 11) b
      have := pow_ge_self (q := 11) (by decide) hb
      change 78 * sigmaPE 11 b + 24 ≤ 2 * (45 * 11^b)
      omega
    · by_cases h : a = 1
      · subst a; decide
      have := sigmaPE_mul_sub_lt (by decide : 1 ≤ 5) a
      have hh : 25 ≤ 5^a := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a)
      change 13 * sigmaPE 5 a * 12 + 24 ≤ 2 * (9 * 5^a * 11)
      omega
  constructor
  · rcases hl with rfl|rfl
    · exact dvd_mul_of_dvd_left (by decide) _
    · exact dvd_mul_of_dvd_right (by decide) _
  intro hm
  rcases hl with rfl|rfl
  · have hb' : b < 3 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 11) h
      omega
    interval_cases b <;> decide
  · have ha' : a < 4 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 5) h
      omega
    interval_cases a <;> decide

private lemma gap_B {A r c : ℕ} (hr : 19 ≤ r) (hc : 1 ≤ c)
    (h9 : 9 ∣ A) (hnr : ¬ r ∣ A) (hpr : r.Prime)
    (hs : A < 46000 → 18 ∣ ∑ d ∈ A.divisors, d ∨
      A = 2475 ∧ (∑ d ∈ A.divisors, d) = 4836 ∨ A = 5445 ∧ (∑ d ∈ A.divisors, d) = 10374)
    (hd : (∑ d ∈ (A*r^c).divisors, d) < 2*(A*r^c)) (hm : A*r^c < 400000) :
    (∑ d ∈ (A*r^c).divisors, d) + 18 ≤ 2*(A*r^c) := by
  have hr' := hr.trans (pow_ge_self hpr.pos hc)
  have := Nat.mul_le_mul_left A hr'
  rw [sig_mul_pow hpr hnr] at hd ⊢
  rcases hs (by omega) with h|h
  · have hh := dvd_mul_of_dvd_left h (sigmaPE r c)
    have hj : 18 ∣ 2*(A*r^c) := Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left h9 _)
    omega
  have ha : 2475 ≤ A := by rcases h with hh|hh <;> omega
  have hc1 : c = 1 := by
    by_contra h
    have hh : 19^2 ≤ r^c := (Nat.pow_le_pow_left hr 2).trans (Nat.pow_le_pow_right hpr.pos (by omega))
    have := Nat.mul_le_mul ha hh
    omega
  rw [hc1,pow_one,sigmaPE_succ_eq r 0,show sigmaPE r 0 = 1 by rfl,mul_one] at hd ⊢
  rcases h with ⟨hh,hh'⟩|⟨hh,hh'⟩ <;> rw [hh',hh] at hd ⊢ <;> omega

private lemma gap_C {A r c x i : ℕ} (hr : 19 ≤ r) (hrx : r + 2 ≤ x) (hc : 1 ≤ c) (hi : 1 ≤ i)
    (h9 : 9 ∣ A) (hnr : ¬ r ∣ A) (hnx : ¬ x ∣ A*r^c) (hpr : r.Prime) (hpx : x.Prime)
    (h6 : 6 ∣ ∑ d ∈ A.divisors, d)
    (hs : A < 46000 → 18 ∣ ∑ d ∈ A.divisors, d ∨
      A = 2475 ∧ (∑ d ∈ A.divisors, d) = 4836 ∨ A = 5445 ∧ (∑ d ∈ A.divisors, d) = 10374)
    (hd : (∑ d ∈ (A*r^c*x^i).divisors, d) < 2*(A*r^c*x^i)) (hm : A*r^c*x^i < 18000000) :
    (∑ d ∈ (A*r^c*x^i).divisors, d) + 12 ≤ 2*(A*r^c*x^i) := by
  have hr' := hr.trans (pow_ge_self hpr.pos hc)
  have hx' := (show 21 ≤ x by omega).trans (pow_ge_self hpx.pos hi)
  have := Nat.mul_le_mul (Nat.mul_le_mul_left A hr') hx'
  have hj : 18 ∣ 2*(A*r^c*x^i) :=
    Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
  rw [sig_mul_pow hpx hnx,sig_mul_pow hpr hnr] at hd ⊢
  rcases hs (by omega) with h|h
  · have hh := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h (sigmaPE r c)) (sigmaPE x i)
    omega
  have ha : 2475 ≤ A := by rcases h with hh|hh <;> omega
  have hc1 : c = 1 := by
    by_contra h
    have hh : 19^2 ≤ r^c := (Nat.pow_le_pow_left hr 2).trans (Nat.pow_le_pow_right hpr.pos (by omega))
    have := Nat.mul_le_mul (Nat.mul_le_mul ha hh) hx'
    omega
  have hi1 : i = 1 := by
    by_contra h
    have hh : 21^2 ≤ x^i := (Nat.pow_le_pow_left (by omega : 21 ≤ x) 2).trans (Nat.pow_le_pow_right hpx.pos (by omega))
    have := Nat.mul_le_mul (Nat.mul_le_mul ha hr') hh
    omega
  subst c i
  have hh := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h6 (1+r)) (1+x)
  simp only [pow_one, sigmaPE_succ_eq, show sigmaPE r 0 = 1 by rfl, show sigmaPE x 0 = 1 by rfl, mul_one] at hd hj ⊢
  have hn := scarce_gap r x hr hrx h
  omega

/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2,7,22]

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
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0)

-- At a deficient prefix m, the remaining product T satisfies s | 2mT+D.
-- A negative inverse x of m modulo s pins down 2T·gcd(m,s) modulo s. We check
-- the inverse identity explicitly before discarding a branch.
private def negInv : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | _ + 1, 1, b => b - 1
  | f + 1, a + 2, b => b - (b * negInv f (b % (a + 2)) (a + 2) + 1) / (a + 2)

private def resB (m s D : ℕ) : Bool :=
  let d := Nat.gcd m s
  let x := negInv 64 ((m/d) % (s/d)) (s/d)
  if Nat.beq ((m*x+d) % s) 0 then Nat.blt (m * ((D*x) % s)) (2*d*NB) else true

private lemma resB_of {m s W T D : ℕ} (he : s * W = 2 * (m * T) + D)
    (hb : m * T < NB) (hm : 0 < m) : resB m s D = true := by
  unfold resB
  let d := Nat.gcd m s
  let x := negInv 64 ((m/d) % (s/d)) (s/d)
  change (if Nat.beq ((m*x+d) % s) 0 then Nat.blt (m * ((D*x) % s)) (2*d*NB) else true) = true
  split
  · rename_i h
    obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)
    have hl : D*x + s * (2*T*a) = 2*d*T + s * (x*W) := by
      calc D*x + s * (2*T*a) = D*x + 2*T*(s*a) := by ring
           _ = 2*d*T + x*(s*W) := by rw [he,← ha]; ring
           _ = _ := by ring
    have hh := congrArg (fun t => t % s) hl
    simp only [Nat.add_mul_mod_self_left] at hh
    rw [Nat.blt_eq,hh]
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
    exact lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.mod_le _ _))
      (by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hb (by positivity))
  · rfl

private def okB (u s : ℕ) : Bool :=
  Nat.blt s (2 * (9*u)) && Ds.any (fun D => Nat.beq (D % Nat.gcd s (2 * (9*u))) 0 && resB (9*u) s D)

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
    (hlt : s < 2 * (9 * u)) {lo : ℕ} {ys : List (ℕ × ℕ)}
    (hsol : Sol D u s lo ys) : okB u s = true := by
  obtain ⟨W,T,hW,hb,_⟩ := sol_total D ys _ _ _ hsol
  rw [← mul_assoc 9] at hW
  rw [← mul_assoc] at hb
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  refine ⟨hlt,List.any_eq_true.mpr ⟨D,hD,?_⟩⟩
  simp only [Bool.and_eq_true,Nat.beq_eq]
  exact ⟨Nat.mod_eq_zero_of_dvd hd,resB_of hW hb (by omega)⟩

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
        have hok := okB_of hD (sol_filter hsol) hdef hsol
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
  rw [okB_of hD (sol_filter hsol) hdef hsol] at h
  cases h

/- ### Coverage of proper divisors -/

private lemma small_cases {N : ℕ} (hN : 495 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 23)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  let L := [15,11,9,5,3,1]
  have hchk : ∀ i ∈ Finset.Ico 1 23, i ∉ Ds → hit (subsetSumIvs L) i = true := by
    unfold L; decide +kernel
  obtain ⟨T,hT,h⟩ := hit_ok (l := L) (by unfold L; decide) (hchk t (Finset.mem_Ico.mpr ⟨ht0,ht⟩) hD)
  refine ⟨T,?_,h⟩
  apply Finset.Subset.trans _ (prop_mono hN hN0)
  intro d hd
  have hs : ∀ i ∈ L, i ∣ 495 ∧ i < 495 := by unfold L; decide +kernel
  exact Nat.mem_properDivisors.mpr (hs d (List.mem_toFinset.mp (hT hd)))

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

private lemma core_gen {u0 S0 lim q1 e1 q2 e2 q3 e3 : ℕ}
    (hu0 : 214775 ≤ u0) (hS0 : ∑ d ∈ (9 * u0).divisors, d = S0)
    (hcov0 : Cov (9 * u0)) (h495 : 495 ∣ 9 * u0)
    (nd0 : ∀ q, q.Prime → 315 ≤ q → ¬ q ∣ 9 * u0)
    (hroot : Good 3 u0 S0 315 lim) (hhi : q1 < lim)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hlo : 315 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hn : 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) < NB)
    (hW : (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).Weird)
    (hdef : ∀ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have nd2 : ¬ q2 ∣ 9 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hb1 : 214775 * 315 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
  have hb2 : 214775 * 315 * 317 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 214775 * 315 * 317 * 319 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hdvd1 : 9 * u0 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3, by ring⟩
  have m0 : 9 * u0 ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
      9 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 9 * (u0 * q1 ^ e1) ∈
      (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
      9 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 9 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
      9 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3) by ring]
    exact mem_prop_mul (by omega) hp3
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  have hP0 := propsum (N := 9 * u0) (by omega)
  have hP1 := propsum (N := 9 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 9 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by omega
  have finish : ∀ T ⊆ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 -
        2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) → False := by
    intro T hT hs
    exact hW.2 (pseudoperfect_of_complement (by omega) (by rw [hS3]; exact hAb) hT (by rw [hS3]; exact hs))
  by_cases hDs : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 -
      2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hhi
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 -
      2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) < 23
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h495 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  unfold NB at hn
  have h1 : q1 < 81000 := by
    by_contra! hl
    have h := Nat.mul_le_mul hu0 (le_trans hl g1)
    have h' := Nat.mul_le_mul h (le_trans (by omega : 81000 ≤ q2) g2)
    have := Nat.mul_le_mul h' (le_trans (by omega : 81000 ≤ q3) g3)
    omega
  have h2 : q2 < 1500000 := by
    by_contra! hl
    have h := Nat.mul_le_mul hb1 (le_trans hl g2)
    have := Nat.mul_le_mul h (le_trans (by omega : 1500000 ≤ q3) g3)
    omega
  have h3 : q3 < 6150000000 := by
    by_contra! hl
    have := Nat.mul_le_mul hb2 (le_trans hl g3)
    omega
  have hL1 : 495 ∣ 9 * u0 := (by decide : 495 ∣ 495).trans h495
  have hL2 : 495 ∣ 9 * (u0*q1^e1) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hL1 _
  have hL3 : 495 ∣ 9 * (u0*q1^e1*q2^e2) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hL2 _
  have low {M q : ℕ} (hd : 495 ∣ M) (hm : 0 < M) (hq : 6*q + 138 ≤ M) :
      2*q + 46 ≤ ∑ d ∈ M.properDivisors, d := by
    have := three_le_prop ((by decide : 3 ∣ 495).trans hd) hm
    omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) hL1 (by omega) hcov0
    (by omega) (low hL1 (by omega) (by omega)) e1
  rw [mul_assoc] at cov1
  have cov2 := cov_qlift hq2 (by omega) nd2 hL2 (by omega) cov1
    (by omega) (low hL2 (by omega) (by omega)) e2
  rw [mul_assoc] at cov2
  have cov3 := cov_qlift hq3 (by omega) nd3 hL3 (by omega) cov2
    (by omega) (low hL3 (by omega) (by omega)) e3
  rw [mul_assoc] at cov3
  obtain ⟨T, hT, hs⟩ := cov3 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 -
    2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3))) (by omega) (by omega)
  exact finish T hT hs


private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma apply_gap {N M d p c s : ℕ}
    (hd : d ∣ M) (hs : (∑ a ∈ d.divisors, a) = s)
    (hpr : p.Prime) (hn : ¬ p ∣ M) (hc : 1 ≤ c)
    (hM : M*p^c ∈ N.properDivisors) (hdn : ∀ v ∈ N.properDivisors, v.Deficient) :
    s*(1+p) < 2*(d*p) := by
  have hdiv : d*p ∣ M*p^c := Nat.mul_dvd_mul hd (dvd_pow_self p (by omega : c ≠ 0))
  obtain ⟨hm,hl⟩ := Nat.mem_properDivisors.mp hM
  have hp : 0 < M*p^c := Nat.pos_of_dvd_of_pos hm (by omega)
  have h := hdn _ (Nat.mem_properDivisors.mpr ⟨hdiv.trans hm,lt_of_le_of_lt (Nat.le_of_dvd hp hdiv) hl⟩)
  have ht := def_sig (Nat.pos_of_dvd_of_pos hdiv hp) h
  have hh := sig_mul_pow hpr (fun h => hn (h.trans hd)) 1
  rw [pow_one,hs,sigmaPE_succ_eq p 0,show sigmaPE p 0 = 1 by rfl,mul_one] at hh
  rwa [← hh]

private lemma next_gap {M q k : ℕ} (hm : 495 ≤ M) (hd : 495 ∣ M) (ht : Tail M q k)
    (hs : (∑ d ∈ M.divisors, d) + 6*k ≤ 2*M ∨ 9*(2*q+46) ≤ 8*M) :
    2*q+46 ≤ ∑ d ∈ M.properDivisors, d := by
  rcases hs with h|h
  · exact advance_gap hm hd ht h
  · have := large_prop hd (by omega)
    omega

set_option maxHeartbeats 3000000 in
private lemma close_low { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 11 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 2) (hp11 : p = 11) (hl : a = 1 ∨ b = 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) < 10^21)
    (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hw : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  let A := 3 ^ e * 5 ^ a * p ^ b
  let B := A * r ^ c
  let C := B * x ^ i
  let D := C * y ^ j
  let N := D * z ^ k
  change N.Weird at hw
  change D * z ^ k < 10^21 at hn
  have dA : 495 ∣ A := by
    unfold A
    rw [he,hp11]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl (dvd_pow_self 5 (by omega : a ≠ 0)))
      (dvd_pow_self 11 (by omega : b ≠ 0))
  have ae : A = 9*5^a*11^b := by unfold A; rw [he,hp11]; rfl
  have cA : Cov A := ae.symm ▸ initial_cov ha hb
  have mA : 495 ≤ A := Nat.le_of_dvd (by unfold A; have := hp.pos; positivity) dA
  have lr := pow_ge_self hr.pos hc
  have lx := pow_ge_self hx.pos hi
  have ly := pow_ge_self hy.pos hj
  have lz := pow_ge_self hz.pos hk
  have lb : A * r ≤ B := Nat.mul_le_mul_left _ lr
  have lc : B * x ≤ C := Nat.mul_le_mul_left _ lx
  have ld : C * y ≤ D := Nat.mul_le_mul_left _ ly
  have ln : D * z ≤ N := Nat.mul_le_mul_left _ lz
  have gB : A < B := lt_of_lt_of_le (show A < A * r by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < r) (by omega : 0 < A)) lb
  have gC : B < C := lt_of_lt_of_le (show B < B * x by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < x) (by omega : 0 < B)) lc
  have gD : C < D := lt_of_lt_of_le (show C < C * y by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < y) (by omega : 0 < C)) ld
  have gN : D < N := lt_of_lt_of_le (show D < D * z by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < z) (by omega : 0 < D)) ln
  change (∀ d ∈ N.properDivisors, d.Deficient) at hdef
  have dd : D ∣ N := dvd_mul_right _ _
  have dc : C ∣ N := (dvd_mul_right C _).trans dd
  have db : B ∣ N := (dvd_mul_right B _).trans dc
  have da : A ∣ N := (dvd_mul_right A _).trans db
  have dB : 495 ∣ B := dvd_mul_of_dvd_left dA _
  have dC : 495 ∣ C := dvd_mul_of_dvd_left dB _
  have dD : 495 ∣ D := dvd_mul_of_dvd_left dC _
  have dN : 495 ∣ N := dvd_mul_of_dvd_left dD _
  have nr : ¬ r ∣ A := (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))
  have nx : ¬ x ∣ B := (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))
  have ny : ¬ y ∣ C := (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))
  have nz : ¬ z ∣ D := (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))
  have hn' : D * z < 10 ^ 21 := lt_of_le_of_lt ln hn
  have hB : B ∈ N.properDivisors := Nat.mem_properDivisors.mpr ⟨db,by omega⟩
  have hC : C ∈ N.properDivisors := Nat.mem_properDivisors.mpr ⟨dc,by omega⟩
  have hD : D ∈ N.properDivisors := Nat.mem_properDivisors.mpr ⟨dd,by omega⟩
  have h19 : 19 ≤ r := by
    have := apply_gap dA sigma495 hr nr hc hB hdef
    exact prime_gap hr (a := 18) (by omega) (by decide)
  have low_spec := seed_low ha hb hl
  rw [← ae] at low_spec
  obtain ⟨h24,h6,hsmall⟩ := low_spec
  have h9 : 9 ∣ A := (by decide : 9 ∣ 495).trans dA
  have htail {q : ℕ} (hq : 9 ≤ q) (hqz : q ≤ z) : Tail D q 1 :=
    peel hz nz hq hqz (by decide) (close_tail (by omega : 0 < N) hw.1 hq)
  have tail2 {q : ℕ} (hq : 9 ≤ q) (hqy : q ≤ y) : Tail C q 2 :=
    peel hy ny hq hqy (by decide) (htail hq (by omega))
  have tail3 {q : ℕ} (hq : 9 ≤ q) (hqx : q ≤ x) : Tail B q 3 :=
    peel hx nx hq hqx (by decide) (tail2 hq (by omega))
  have tail4 : Tail A r 4 := peel hr nr (by omega) le_rfl (by decide) (tail3 (by omega) (by omega))
  have bA := advance_gap mA dA tail4 h24
  have bB : 2*x + 46 ≤ ∑ d ∈ B.properDivisors, d := by
    refine next_gap (by omega) dB (tail3 (by omega) le_rfl) ?_
    by_cases hm : B < 400000
    · exact Or.inl (gap_B h19 hc h9 nr hr hsmall (def_sig (by omega : 0 < B) (hdef _ hB)) hm)
    right
    by_contra! h
    have h1 := (Nat.mul_le_mul (by omega : 400000 ≤ B) (by omega : 160000 ≤ x)).trans lc
    have h2 := (Nat.mul_le_mul h1 (by omega : 160000 ≤ y)).trans ld
    have := Nat.mul_le_mul h2 (by omega : 160000 ≤ z)
    omega
  have bC : 2*y + 46 ≤ ∑ d ∈ C.properDivisors, d := by
    refine next_gap (by omega) dC (tail2 (by omega) le_rfl) ?_
    by_cases hm : C < 18000000
    · exact Or.inl (gap_C h19 hrx hc hi h9 nr nx hr hx h6 hsmall (def_sig (by omega : 0 < C) (hdef _ hC)) hm)
    right
    by_contra! h
    have h1 := (Nat.mul_le_mul (by omega : 18000000 ≤ C) (by omega : 7500000 ≤ y)).trans ld
    have := Nat.mul_le_mul h1 (by omega : 7500000 ≤ z)
    omega
  have h6D : 6 ∣ ∑ d ∈ D.divisors, d := by
    unfold D C B
    rw [sig_mul_pow hy ny,sig_mul_pow hx nx,sig_mul_pow hr nr]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h6 _) _) _
  have bD : 2*z + 46 ≤ ∑ d ∈ D.properDivisors, d := by
    refine advance_gap (by omega) dD (htail (by omega) le_rfl) ?_
    have := def_sig (by omega : 0 < D) (hdef _ hD)
    have h6' : 6 ∣ 2 * D := Nat.mul_dvd_mul_left 2 ((by decide : 3 ∣ 495).trans dD)
    omega
  have cB : Cov B := cov_qlift hr (by omega) nr dA (by omega) cA (by omega) bA c
  have cC : Cov C := cov_qlift hx (by omega) nx dB (by omega) cB (by omega) bB i
  have cD : Cov D := cov_qlift hy (by omega) ny dC (by omega) cC (by omega) bC j
  have cN : Cov N := cov_qlift hz (by omega) nz dD (by omega) cD (by omega) bD k
  have h6s : 6 ∣ ∑ d ∈ N.divisors, d := by
    unfold N
    rw [sig_mul_pow hz nz]
    exact dvd_mul_of_dvd_left h6D _
  have hs := propsum (by omega : 0 < N)
  have ha' := hw.1
  unfold Nat.Abundant at ha'
  have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
  let t := (∑ d ∈ N.divisors, d) - 2 * N
  have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hi' : 23 ≤ t
    · exact cN t hi' (by unfold t; omega)
    · have hd : 6 ∣ t := Nat.dvd_sub h6s (Nat.mul_dvd_mul_left 2 ((by decide : 3 ∣ 495).trans dN))
      exact small_cases dN (by omega) t (by omega) (by unfold t; omega) (by simp [Ds];omega)
  obtain ⟨T,hT,heq⟩ := ht
  exact hw.2 (pseudoperfect_of_complement (by omega) hab hT heq)

private theorem near0 : Good 2 9805123075 176489286428 645 NB :=
  (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 645 3045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 3045 5445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 5445 7845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 7845 10245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 10245 12645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 12645 15045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 15045 17445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 17445 19845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 19845 22245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 22245 24645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 24645 27045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 27045 29445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 29445 31845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 31845 34245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 34245 36645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 36645 39045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 39045 41445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 41445 43845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 43845 46245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 46245 48645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 48645 51045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 51045 53445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 53445 55845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 55845 58245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 58245 60645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 60645 63045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 63045 65445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 65445 67845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 67845 70245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 70245 72645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 72645 75045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 75045 77445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 77445 79845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 79845 82245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 82245 84645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 84645 87045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 87045 89445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 89445 91845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 91845 94245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 94245 96645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 96645 99045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 99045 101445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 101445 103845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9805123075 176489286428 103845 106245 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9805123075 176489286428 106245 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))))))))))))))))))))))

private theorem near1 : Good 2 10171099675 183066526916 669 NB :=
  (good_split (chkN_sound [] sk_nil 2 10171099675 183066526916 669 3069 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10171099675 183066526916 3069 5469 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10171099675 183066526916 5469 7869 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10171099675 183066526916 7869 10269 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10171099675 183066526916 10269 12669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10171099675 183066526916 12669 15069 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10171099675 183066526916 15069 17469 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10171099675 183066526916 17469 19869 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10171099675 183066526916 19869 22269 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10171099675 183066526916 22269 24669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10171099675 183066526916 24669 27069 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10171099675 183066526916 27069 NB (by decide +kernel) rfl (by decide)))))))))))))

private theorem near2 : Good 2 12824430025 230751520454 843 NB :=
  (good_split (chkN_sound [] sk_nil 2 12824430025 230751520454 843 3243 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 12824430025 230751520454 3243 NB (by decide +kernel) rfl (by decide)))

private theorem near3 : Good 2 13739371525 247194621674 903 NB :=
  (good_split (chkN_sound [] sk_nil 2 13739371525 247194621674 903 3303 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 13739371525 247194621674 3303 NB (by decide +kernel) rfl (by decide)))

private theorem near4 : Good 2 15752242825 283369444358 1035 NB :=
  (chkN_sound [] sk_nil 2 15752242825 283369444358 1035 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 20784421075 373806501068 1365 NB :=
  (chkN_sound [] sk_nil 2 20784421075 373806501068 1365 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 22156833325 398471152898 1455 NB :=
  (chkN_sound [] sk_nil 2 22156833325 398471152898 1455 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 22980280675 413269943996 1509 NB :=
  (chkN_sound [] sk_nil 2 22980280675 413269943996 1509 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 3 15249025 274051687 315 NB :=
  (good_split (chkN_sound [(2, 9805123075, 176489286428, 645), (2, 10171099675, 183066526916, 669), (2, 12824430025, 230751520454, 843), (2, 13739371525, 247194621674, 903), (2, 15752242825, 283369444358, 1035), (2, 20784421075, 373806501068, 1365), (2, 22156833325, 398471152898, 1455), (2, 22980280675, 413269943996, 1509)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 sk_nil)))))))) 3 15249025 274051687 315 1529 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15249025 274051687 1529 NB (by decide +kernel) rfl (by decide)))

private theorem near9 : Good 2 107541775 1935567088 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 107541775 1935567088 489 2889 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 107541775 1935567088 2889 5289 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 107541775 1935567088 5289 7689 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 107541775 1935567088 7689 10089 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 107541775 1935567088 10089 12489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 107541775 1935567088 12489 14889 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 107541775 1935567088 14889 17289 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 107541775 1935567088 17289 19689 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 107541775 1935567088 19689 NB (by decide +kernel) rfl (by decide))))))))))

private theorem near10 : Good 2 53236711825 958157270798 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 53236711825 958157270798 493 2893 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 53236711825 958157270798 2893 5293 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 53236711825 958157270798 5293 7693 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 53236711825 958157270798 7693 10093 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 53236711825 958157270798 10093 12493 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 53236711825 958157270798 12493 14893 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 53236711825 958157270798 14893 17293 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 53236711825 958157270798 17293 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near11 : Good 2 108866725 1959365044 495 NB :=
  (good_split (chkN_sound [] sk_nil 2 108866725 1959365044 495 2895 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 108866725 1959365044 2895 5295 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 108866725 1959365044 5295 7695 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 108866725 1959365044 7695 10095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 108866725 1959365044 10095 12495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 108866725 1959365044 12495 14895 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 108866725 1959365044 14895 NB (by decide +kernel) rfl (by decide))))))))

private theorem near12 : Good 2 114166525 2054556868 519 NB :=
  (good_split (chkN_sound [] sk_nil 2 114166525 2054556868 519 2919 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 114166525 2054556868 2919 5319 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 114166525 2054556868 5319 7719 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 114166525 2054556868 7719 NB (by decide +kernel) rfl (by decide)))))

private theorem near13 : Good 2 115491475 2078354824 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 115491475 2078354824 525 2925 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 115491475 2078354824 2925 5325 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 115491475 2078354824 5325 7725 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 115491475 2078354824 7725 NB (by decide +kernel) rfl (by decide)))))

private theorem near14 : Good 2 119466325 2149748692 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 119466325 2149748692 543 2943 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 119466325 2149748692 2943 5343 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 119466325 2149748692 5343 NB (by decide +kernel) rfl (by decide))))

private theorem near15 : Good 2 120791275 2173546648 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 120791275 2173546648 549 2949 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 120791275 2173546648 2949 5349 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 120791275 2173546648 5349 NB (by decide +kernel) rfl (by decide))))

private theorem near16 : Good 2 126091075 2268738472 573 NB :=
  (good_split (chkN_sound [] sk_nil 2 126091075 2268738472 573 2973 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 126091075 2268738472 2973 NB (by decide +kernel) rfl (by decide)))

private theorem near17 : Good 2 127416025 2292536428 579 NB :=
  (good_split (chkN_sound [] sk_nil 2 127416025 2292536428 579 2979 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 127416025 2292536428 2979 NB (by decide +kernel) rfl (by decide)))

private theorem nearLo2 : Good 3 220825 3966326 315 579 :=
  chkN_sound [(2, 107541775, 1935567088, 489), (2, 53236711825, 958157270798, 493), (2, 108866725, 1959365044, 495), (2, 114166525, 2054556868, 519), (2, 115491475, 2078354824, 525), (2, 119466325, 2149748692, 543), (2, 120791275, 2173546648, 549), (2, 126091075, 2268738472, 573), (2, 127416025, 2292536428, 579)] (sk_cons near9 (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 sk_nil)))))))))
    3 220825 3966326 315 579 (by decide +kernel) rfl (by decide)

private theorem nearLo6 : Good 3 3233098825 58114638374 315 579 :=
  chkN_sound [] sk_nil
    3 3233098825 58114638374 315 579 (by decide +kernel) rfl (by decide)

private theorem verified71 {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c)
    (hn : 9*(25*11^b*71^c)*(315*317*319) < NB) :
    Good 3 (25*11^b*71^c) (403*sigmaPE 11 b*sigmaPE 71 c) 315 NB := by
  unfold NB at hn
  have h8 : b ≤ 8 := by
    by_contra! hn'
    have h : 9*(25*11^9*71^1)*(315*317*319) ≤ 9*(25*11^b*71^c)*(315*317*319) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 11) hn'))
        (Nat.pow_le_pow_right (by decide : 0 < 71) hc)))
    omega
  interval_cases b
  · have h : c ≤ 4 := by
      by_contra! h'
      have h : 9*(25*11^2*71^5)*(315*317*319) ≤ 9*(25*11^2*71^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 71) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact near8
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 4 := by
      by_contra! h'
      have h : 9*(25*11^3*71^5)*(315*317*319) ≤ 9*(25*11^3*71^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 71) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 3 := by
      by_contra! h'
      have h : 9*(25*11^4*71^4)*(315*317*319) ≤ 9*(25*11^4*71^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 71) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 3 := by
      by_contra! h'
      have h : 9*(25*11^5*71^4)*(315*317*319) ≤ 9*(25*11^5*71^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 71) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 2 := by
      by_contra! h'
      have h : 9*(25*11^6*71^3)*(315*317*319) ≤ 9*(25*11^6*71^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 71) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 2 := by
      by_contra! h'
      have h : 9*(25*11^7*71^3)*(315*317*319) ≤ 9*(25*11^7*71^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 71) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 1 := by
      by_contra! h'
      have h : 9*(25*11^8*71^2)*(315*317*319) ≤ 9*(25*11^8*71^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 71) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)

private theorem verified73 {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c)
    (hn : 9*(25*11^b*73^c)*(315*317*319) < NB) :
    Good 3 (25*11^b*73^c) (403*sigmaPE 11 b*sigmaPE 73 c) 315 579 := by
  unfold NB at hn
  have h8 : b ≤ 8 := by
    by_contra! hn'
    have h : 9*(25*11^9*73^1)*(315*317*319) ≤ 9*(25*11^b*73^c)*(315*317*319) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 11) hn'))
        (Nat.pow_le_pow_right (by decide : 0 < 73) hc)))
    omega
  interval_cases b
  · have h : c ≤ 4 := by
      by_contra! h'
      have h : 9*(25*11^2*73^5)*(315*317*319) ≤ 9*(25*11^2*73^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 73) h')))
      omega
    interval_cases c
    · exact nearLo2
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 4 := by
      by_contra! h'
      have h : 9*(25*11^3*73^5)*(315*317*319) ≤ 9*(25*11^3*73^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 73) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 3 := by
      by_contra! h'
      have h : 9*(25*11^4*73^4)*(315*317*319) ≤ 9*(25*11^4*73^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 73) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 3 := by
      by_contra! h'
      have h : 9*(25*11^5*73^4)*(315*317*319) ≤ 9*(25*11^5*73^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 73) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 2 := by
      by_contra! h'
      have h : 9*(25*11^6*73^3)*(315*317*319) ≤ 9*(25*11^6*73^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 73) h')))
      omega
    interval_cases c
    · exact nearLo6
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 2 := by
      by_contra! h'
      have h : 9*(25*11^7*73^3)*(315*317*319) ≤ 9*(25*11^7*73^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 73) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 1 := by
      by_contra! h'
      have h : 9*(25*11^8*73^2)*(315*317*319) ≤ 9*(25*11^8*73^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 73) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)

private theorem verified79 {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c)
    (hn : 9*(25*11^b*79^c)*(315*317*319) < NB) :
    Good 3 (25*11^b*79^c) (403*sigmaPE 11 b*sigmaPE 79 c) 315 NB := by
  unfold NB at hn
  have h8 : b ≤ 8 := by
    by_contra! hn'
    have h : 9*(25*11^9*79^1)*(315*317*319) ≤ 9*(25*11^b*79^c)*(315*317*319) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 11) hn'))
        (Nat.pow_le_pow_right (by decide : 0 < 79) hc)))
    omega
  interval_cases b
  · have h : c ≤ 4 := by
      by_contra! h'
      have h : 9*(25*11^2*79^5)*(315*317*319) ≤ 9*(25*11^2*79^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 79) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 4 := by
      by_contra! h'
      have h : 9*(25*11^3*79^5)*(315*317*319) ≤ 9*(25*11^3*79^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 79) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 3 := by
      by_contra! h'
      have h : 9*(25*11^4*79^4)*(315*317*319) ≤ 9*(25*11^4*79^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 79) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 3 := by
      by_contra! h'
      have h : 9*(25*11^5*79^4)*(315*317*319) ≤ 9*(25*11^5*79^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 79) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 2 := by
      by_contra! h'
      have h : 9*(25*11^6*79^3)*(315*317*319) ≤ 9*(25*11^6*79^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 79) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 2 := by
      by_contra! h'
      have h : 9*(25*11^7*79^3)*(315*317*319) ≤ 9*(25*11^7*79^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 79) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have h : c ≤ 1 := by
      by_contra! h'
      have h : 9*(25*11^8*79^2)*(315*317*319) ≤ 9*(25*11^8*79^c)*(315*317*319) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < 79) h')))
      omega
    interval_cases c
    · exact good_of_okB (by decide +kernel)

private lemma invVerified {b c r : ℕ} (hr : r = 71 ∨ r = 73 ∨ r = 79)
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hn : 9*(25*11^b*r^c)*(315*317*319) < NB) :
    Good 3 (25*11^b*r^c) (403*sigmaPE 11 b*sigmaPE r c) 315 (if r = 73 then 579 else NB) := by
  rcases hr with rfl|rfl|rfl
  · exact verified71 hb hc hn
  · exact verified73 hb hc hn
  · exact verified79 hb hc hn

set_option maxHeartbeats 3000000 in
private lemma close_high { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 11 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 2) (hp11 : p = 11) (hr85 : r < 85) (h67 : r ≠ 67) (h83 : r ≠ 83)
    (hcut : a = 2 → r = 73 → x < 579)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) < 10^21)
    (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hw : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  subst e p
  let A := 9 * 5^a * 11^b
  let B := A * r^c
  let C := B * x^i
  let D := C * y^j
  let N := D * z^k
  change D * z^k < 10^21 at hn
  change N.Weird at hw
  have dA : 27225 ∣ A := Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 9 (pow_dvd_pow 5 ha))
    (pow_dvd_pow 11 hb)
  have mA := Nat.le_of_dvd (by unfold A; positivity) dA
  have lr := pow_ge_self hr.pos hc
  have lx := pow_ge_self hx.pos hi
  have ly := pow_ge_self hy.pos hj
  have lz := pow_ge_self hz.pos hk
  have lb : A * r ≤ B := Nat.mul_le_mul_left _ lr
  have lc : B * x ≤ C := Nat.mul_le_mul_left _ lx
  have ld : C * y ≤ D := Nat.mul_le_mul_left _ ly
  have ln : D * z ≤ N := Nat.mul_le_mul_left _ lz
  have gB : A < B := lt_of_lt_of_le (show A < A * r by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < r) (by omega : 0 < A)) lb
  have gC : B < C := lt_of_lt_of_le (show B < B * x by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < x) (by omega : 0 < B)) lc
  have gD : C < D := lt_of_lt_of_le (show C < C * y by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < y) (by omega : 0 < C)) ld
  have gN : D < N := lt_of_lt_of_le (show D < D * z by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < z) (by omega : 0 < D)) ln
  change (∀ d ∈ N.properDivisors, d.Deficient) at hdef
  have dd : D ∣ N := dvd_mul_right _ _
  have dc : C ∣ N := (dvd_mul_right C _).trans dd
  have db : B ∣ N := (dvd_mul_right B _).trans dc
  have da : A ∣ N := (dvd_mul_right A _).trans db
  have nr : ¬ r ∣ A := no_prod hr (no_prod hr (not_dvd_pow (e := 2) hr (by decide : Nat.Prime 3) (by omega))
    (not_dvd_pow hr (by decide) (by omega))) (not_dvd_pow hr hp (by omega))
  have nx : ¬ x ∣ B := no_prod hx (no_prod hx (no_prod hx
    (not_dvd_pow (e := 2) hx (by decide : Nat.Prime 3) (by omega))
    (not_dvd_pow hx (by decide) (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega))
  have hB : B ∈ N.properDivisors := Nat.mem_properDivisors.mpr ⟨db,by omega⟩
  have hC : C ∈ N.properDivisors := Nat.mem_properDivisors.mpr ⟨dc,by omega⟩
  have sA : (∑ d ∈ (27225 : ℕ).divisors, d) = 53599 := seed_sig 2 2
  have h63 := apply_gap dA sA hr nr hc hB hdef
  have a2 : a = 2 := by
    by_contra h
    have hd : 136125 ∣ A := Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 9
      (pow_dvd_pow 5 (by omega : 3 ≤ a))) (pow_dvd_pow 11 hb)
    have hs : (∑ d ∈ (136125 : ℕ).divisors, d) = 269724 := seed_sig 3 2
    have := apply_gap hd hs hr nr hc hB hdef
    omega
  have hrs : r = 71 ∨ r = 73 ∨ r = 79 :=
    (by decide +kernel : ∀ q ∈ Finset.Ico 63 85, Nat.Prime q → q ≠ 67 → q ≠ 83 → q = 71 ∨ q = 73 ∨ q = 79)
      r (Finset.mem_Ico.mpr ⟨by omega,hr85⟩) hr h67 h83
  have hdx : 27225*r ∣ B := Nat.mul_dvd_mul dA (dvd_pow_self r (by omega : c ≠ 0))
  have sx : (∑ d ∈ (27225*r).divisors, d) = 53599*(1+r) := by
    have hh := sig_mul_pow hr (fun h => nr (h.trans dA)) 1
    rw [pow_one,sA,sigmaPE_succ_eq r 0,show sigmaPE r 0 = 1 by rfl,mul_one] at hh
    exact hh
  have hx315 : 315 ≤ x := by
    have hh := apply_gap hdx sx hx nx hi hC hdef
    rcases hrs with h|h|h <;> rw [h] at hh <;> omega
  have hdiv : 495 ∣ A := (by decide : 495 ∣ 27225).trans dA
  have cvA : Cov A := initial_cov (by omega) (by omega)
  have big := large_prop hdiv (by omega)
  have cvB : Cov B := cov_qlift hr (by omega) nr hdiv (by omega) cvA (by omega) (by omega) c
  have dvB : 495 ∣ B := dvd_mul_of_dvd_left hdiv _
  let u := 25*11^b*r^c
  have hBu : B = 9*u := by unfold B A u; rw [a2]; ring
  have S0 : (∑ d ∈ (9*u).divisors, d) = 403*sigmaPE 11 b*sigmaPE r c := by
    rw [← hBu]
    unfold B
    rw [sig_mul_pow hr nr]
    have hSA : (∑ d ∈ A.divisors, d) = 403*sigmaPE 11 b := by
      unfold A
      rw [a2,seed_sig]
      rfl
    rw [hSA]
  have nd0 : ∀ q, q.Prime → 315 ≤ q → ¬ q ∣ 9*u := by
    intro q hq hlo
    rw [← hBu]
    exact no_prod hq (no_prod hq (no_prod hq
      (not_dvd_pow (e := 2) hq (by decide : Nat.Prime 3) (by omega))
      (not_dvd_pow hq (by decide) (by omega))) (not_dvd_pow hq hp (by omega))) (not_dvd_pow hq hr (by omega))
  have hu : 214775 ≤ u := Nat.mul_le_mul (Nat.mul_le_mul_left 25
    (Nat.pow_le_pow_right (by decide : 0 < 11) hb)) (le_trans (by omega : 71 ≤ r) lr)
  have rep : N = 9*(u*x^i*y^j*z^k) := by unfold N D C; rw [hBu]; ring
  have hn0 : N < NB := hn
  have hnb : 9*u*(315*317*319) < NB := by
    rw [← hBu]
    have hh := Nat.mul_le_mul_left B (Nat.mul_le_mul
      (Nat.mul_le_mul (hx315.trans lx) (le_trans (by omega : 317 ≤ y) ly)) (le_trans (by omega : 319 ≤ z) lz))
    apply lt_of_le_of_lt hh
    simpa only [N,D,C,mul_assoc] using hn0
  have hhi : x < (if r = 73 then 579 else NB) := by
    split
    · exact hcut a2 (by assumption)
    · have := Nat.le_mul_of_pos_left (x^i) (by omega : 0 < B)
      change x^i ≤ C at this
      omega
  rw [hBu] at cvB dvB
  rw [rep] at hn0 hw hdef
  exact core_gen hu S0 cvB dvB nd0 (invVerified hrs hb hc hnb) hhi hx hy hz hx315 hxy hyz hi hj hk hn0 hw hdef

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

end Eleven

open Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2.H1 := by
  intro hclose n hn ho ha hdef h3 hc h5 h7 he
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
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
  have hne : u ≠ 7 := by
    intro hu7
    have hm : 7 ∈ n.primeFactors.sort := by rw [hsort,hu7]; simp
    exact h7 (Nat.dvd_of_mem_primeFactors (by simpa using hm : 7 ∈ n.primeFactors))
  have h11 : 11 ≤ u := prime_gap pu (a := 8) (by omega) (by decide)
  by_contra hw
  by_cases h25 : 13 ≤ u
  · let xs := [(3,n.factorization 3),(5,n.factorization 5)]
    let ys := [(u,n.factorization u),(q,n.factorization q),(r,n.factorization r),
        (s,n.factorization s),(t,n.factorization t)]
    have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
      simpa [xs,ys,mul_assoc] using hprod
    apply hclose.1 xs ys
    · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 2 ≤ n.factorization 3; omega, fun _ => he.symm⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, (hi 5 (by simp)).2.2, by simp⟩ List.Forall₂.nil), ?_, rfl⟩
      exact ⟨h25, by change 2 < u; omega, pu, ou, eu,
        by change u + 2 ≤ q; omega, by change 2 < q; omega, pq, oq, eq,
        by change q + 2 ≤ r; omega, by change 2 < r; omega, pr, orr, er,
        by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
        by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
    · constructor
      · intro x hx
        simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Nat.prime_three
        · exact (by decide : Nat.Prime 5)
        · exact pu
        · exact pq
        · exact pr
        · exact ps
        · exact pt
      · simpa [xs,ys,List.pairwise_cons] using horder
    · rw [hN]; exact hn
    · rw [hN]; exact ⟨ha,hw⟩
    · rw [hN]; exact hdef
  have hu11 : u = 11 := by
    by_contra h
    have : 13 ≤ u := prime_gap pu (a := 12) (by omega) (by decide)
    omega
  have e5 := (hi 5 (by simp)).2.2
  by_cases hl : n.factorization 5 = 1 ∨ n.factorization u = 1
  · exact close_low pu pq pr ps pt h11 (by omega) (by omega) (by omega) (by omega)
      he hu11 hl e5 eu eq er es et (by rw [hprod]; exact hn)
      (by rw [hprod]; exact hdef) (by rw [hprod]; exact ⟨ha,hw⟩)
  have ha2 : 2 ≤ n.factorization 5 := by omega
  have hb2 : 2 ≤ n.factorization u := by omega
  have h67 : q ≠ 67 := by
    intro hqe
    let xs := [(3,n.factorization 3),(5,n.factorization 5),(u,n.factorization u),(q,n.factorization q)]
    let ys := [(r,n.factorization r),(s,n.factorization s),(t,n.factorization t)]
    have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
      simpa [xs,ys,mul_assoc] using hprod
    apply hclose.2.1 xs ys
    · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 2 ≤ n.factorization 3; omega, fun _ => he.symm⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, ha2,by simp⟩
          (List.Forall₂.cons ⟨pu,hu11.symm,eu,by simp⟩ (List.Forall₂.cons ⟨pq,hqe.symm,eq,by simp⟩ List.Forall₂.nil))), ?_, rfl⟩
      exact ⟨by change 69 ≤ r; omega, by change 2 < r; omega, pr, orr, er,
        by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
        by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
    · constructor
      · intro x hx
        simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Nat.prime_three
        · exact (by decide : Nat.Prime 5)
        · exact pu
        · exact pq
        · exact pr
        · exact ps
        · exact pt
      · simpa [xs,ys,List.pairwise_cons] using horder
    · rw [hN]; exact hn
    · rw [hN]; exact ⟨ha,hw⟩
    · rw [hN]; exact hdef
  have h83 : q ≠ 83 := by
    intro hqe
    let xs := [(3,n.factorization 3),(5,n.factorization 5),(u,n.factorization u),(q,n.factorization q)]
    let ys := [(r,n.factorization r),(s,n.factorization s),(t,n.factorization t)]
    have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
      simpa [xs,ys,mul_assoc] using hprod
    apply hclose.2.2.1 xs ys
    · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 2 ≤ n.factorization 3; omega, fun _ => he.symm⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, ha2,by simp⟩
          (List.Forall₂.cons ⟨pu,hu11.symm,eu,by simp⟩ (List.Forall₂.cons ⟨pq,hqe.symm,eq,by simp⟩ List.Forall₂.nil))), ?_, rfl⟩
      exact ⟨by change 85 ≤ r; omega, by change 2 < r; omega, pr, orr, er,
        by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
        by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
    · constructor
      · intro x hx
        simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Nat.prime_three
        · exact (by decide : Nat.Prime 5)
        · exact pu
        · exact pq
        · exact pr
        · exact ps
        · exact pt
      · simpa [xs,ys,List.pairwise_cons] using horder
    · rw [hN]; exact hn
    · rw [hN]; exact ⟨ha,hw⟩
    · rw [hN]; exact hdef
  have h85 : q < 85 := by
    by_contra! hlo
    let xs := [(3,n.factorization 3),(5,n.factorization 5),(u,n.factorization u)]
    let ys := [(q,n.factorization q),(r,n.factorization r),(s,n.factorization s),(t,n.factorization t)]
    have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
      simpa [xs,ys,mul_assoc] using hprod
    apply hclose.2.2.2.1 xs ys
    · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 2 ≤ n.factorization 3; omega, fun _ => he.symm⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, ha2,by simp⟩
          (List.Forall₂.cons ⟨pu,hu11.symm,eu,by simp⟩ List.Forall₂.nil)), ?_, rfl⟩
      exact ⟨hlo, by change 2 < q; omega, pq, oq, eq,
        by change q + 2 ≤ r; omega, by change 2 < r; omega, pr, orr, er,
        by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
        by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
    · constructor
      · intro x hx
        simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Nat.prime_three
        · exact (by decide : Nat.Prime 5)
        · exact pu
        · exact pq
        · exact pr
        · exact ps
        · exact pt
      · simpa [xs,ys,List.pairwise_cons] using horder
    · rw [hN]; exact hn
    · rw [hN]; exact ⟨ha,hw⟩
    · rw [hN]; exact hdef
  have h579 : n.factorization 5 = 2 → q = 73 → r < 579 := by
    intro ha2eq hqe
    by_contra! hlo
    let xs := [(3,n.factorization 3),(5,n.factorization 5),(u,n.factorization u),(q,n.factorization q)]
    let ys := [(r,n.factorization r),(s,n.factorization s),(t,n.factorization t)]
    have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
      simpa [xs,ys,mul_assoc] using hprod
    apply hclose.2.2.2.2 xs ys
    · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 2 ≤ n.factorization 3; omega, fun _ => he.symm⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, ha2,fun _ => ha2eq.symm⟩
          (List.Forall₂.cons ⟨pu,hu11.symm,hb2,by simp⟩ (List.Forall₂.cons ⟨pq,hqe.symm,eq,by simp⟩ List.Forall₂.nil))), ?_, rfl⟩
      exact ⟨hlo, by change 2 < r; omega, pr, orr, er,
        by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
        by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
    · constructor
      · intro x hx
        simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Nat.prime_three
        · exact (by decide : Nat.Prime 5)
        · exact pu
        · exact pq
        · exact pr
        · exact ps
        · exact pt
      · simpa [xs,ys,List.pairwise_cons] using horder
    · rw [hN]; exact hn
    · rw [hN]; exact ⟨ha,hw⟩
    · rw [hN]; exact hdef
  exact close_high pu pq pr ps pt h11 (by omega) (by omega) (by omega) (by omega)
    he hu11 h85 h67 h83 h579 ha2 hb2 eq er es et (by rw [hprod]; exact hn)
    (by rw [hprod]; exact hdef) (by rw [hprod]; exact ⟨ha,hw⟩)
