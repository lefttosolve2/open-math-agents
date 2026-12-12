import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1

/-
Here σ(27)=40, so every prefix with 3³ and 5 has deficiency divisible by ten.
Start with a middle interval at 135p or 675p, then extend it through powers
and the four later primes. The positive deficiency controls the next prime.
For the first two extensions, also use the size bound to rule out deficiency
ten in the few cases where the next prime could be too large.

Uses the interval and complement argument of S105 by @adammcarter, PR #242664.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace CubicFive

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
  ∀ t, 68 ≤ t → t + 68 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 68 ≤ t → t + 68 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 68 ≤ t → t < 68 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 136 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 68 ≤ t → t + 68 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 68 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 68 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 68 ≤ x := by
        have h0 : p * 68 = 68 * p := Nat.mul_comm p 68
        have : p * 68 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 68 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 136) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 68 ≤ t → t < 68 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 136 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 68 && Nat.ble (s - m - 68) iv.2)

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


private lemma large_prop {M : ℕ} (hd : 135 ∣ M) (hp : 0 < M) :
    7 * M ≤ 9 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨a,rfl⟩ := hd
  have ha : 0 < a := by omega
  have hsum : ∑ d ∈ (135 : ℕ).divisors, d = 240 := by
    rw [show 135 = 3 ^ 3 * 5 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  have h := propsum (by decide : 0 < 135)
  rw [hsum] at h
  have hs : ∑ d ∈ (135 : ℕ).properDivisors, d = 105 := Nat.add_right_cancel
    (show (∑ d ∈ (135 : ℕ).properDivisors, d) + 135 = 105 + 135 from h)
  have hsub : (135 : ℕ).properDivisors.image (· * a) ⊆ (135*a).properDivisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have hh := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hh.1 (dvd_refl a), Nat.mul_lt_mul_of_pos_right hh.2 ha⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [Finset.sum_image (fun d _ e _ h => Nat.eq_of_mul_eq_mul_right ha h), ← Finset.sum_mul, hs] at hle
  omega

private def Res (p n : ℕ) : Prop := ∀ c, c < p → ∃ R : Finset ℕ,
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ 240 ∧ (∑ d ∈ R, d) % p = c

private lemma repeat_prime {m p n w : ℕ} (hp : p.Prime) (hlo : 5 ≤ p)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hd : n ∣ m) (hres : Res p n)
    (h3 : 3 ∣ m) (h6 : 135 ∣ m * p ^ w) (hl : 1350 ≤ m * p ^ w) (hs : 135 * p ≤ m * p ^ w) (hc : Cov (m * p ^ w)) :
    ∀ k, w ≤ k → Cov (m * p ^ k)
  | 0, hk => by have hw : w = 0 := by omega
                subst w
                exact hc
  | k + 1, hk => by
    by_cases he : k + 1 = w
    · rw [he]; exact hc
    have ih := repeat_prime hp hlo hm hnd hd hres h3 h6 hl hs hc k (by omega)
    have hM : 0 < m * p ^ k := Nat.mul_pos hm (pow_pos hp.pos _)
    have hprop := large_prop (h6.trans (Nat.mul_dvd_mul_left m (pow_dvd_pow p (by omega : w ≤ k)))) hM
    have hh := hl.trans (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos (by omega : w ≤ k)))
    have hbig := hs.trans (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos (by omega : w ≤ k)))
    refine cov_lift hp hnd hm 240 ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨R,hR,hs⟩ := hres c hc
      exact ⟨R, fun d hd' => Nat.mem_divisors.mpr ⟨(hR d hd').trans hd,hm.ne'⟩,hs⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨p, by rw [pow_succ _ k, mul_assoc]⟩ (Nat.mul_pos hm (pow_pos hp.pos _)).ne'), hs⟩
    · have hm3 := three_le_prop h3 hm
      have hb := propsum_mono (dvd_mul_right m (p ^ k)) hM.ne'
      have := propsum hm
      have hm5 := Nat.mul_le_mul_right (∑ d ∈ (m*p^k).properDivisors, d) hlo
      have haux := Nat.mul_le_mul_left (p - 5) (show 136 ≤ ∑ d ∈ (m*p^k).properDivisors, d by omega)
      rw [Nat.sub_mul, Nat.sub_mul] at haux
      omega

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

private def baseL : List ℕ := [135,45,27,15,9,5,3,1]

private lemma small_five {n t : ℕ} (hd : 135 ∣ n) (hb : 135 < n) (ht : t < 68) (h5 : 5 ∣ t) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  have chk : (List.range 14).all (fun j => hit (subsetSumIvs baseL) (5*j)) = true := by decide +kernel
  obtain ⟨j,rfl⟩ := h5
  obtain ⟨T,hT,h⟩ := hit_ok (l := baseL) (by decide) (List.all_eq_true.mp chk j (List.mem_range.mpr (by omega)))
  refine ⟨T, ?_, h⟩
  intro d h'
  have hdiv : ∀ d ∈ baseL, d ∣ 135 := by decide
  have hd' := hdiv d (List.mem_toFinset.mp (hT h'))
  exact Nat.mem_properDivisors.mpr ⟨hd'.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by decide) hd') hb⟩

private lemma approximate (j : ℕ) (h : j ≤ 70) :
    ∃ U ⊆ (135 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 1 := by
  have cert : ∀ i : Fin 71, (subsetSumIvs baseL.tail).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 1)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 1)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL.tail (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL.tail, 135 % d = 0 ∧ d < 135 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 135 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 2*q + 136 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 68 ≤ t) (ht' : t < 68*q + (68 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 68) / q
  have hj : j ≤ 70 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 68 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 68 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 68) q
    have hm := Nat.mod_lt (t - 68) hp.pos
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hd : 135 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hlarge : 1485 ≤ M) (hbig : 2 * q + 136 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hd hM hcov hlarge hbig k
    refine cov_lift hq hnd hM (68 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 68 < q * (68 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 68 q
        have := Nat.mod_lt 68 hq.pos
        omega
      have hhi := Nat.mul_div_le 68 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (68 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 135).trans hd) hM
      have aux := Nat.mul_le_mul_right ((∑ d ∈ M.properDivisors, d) - 136) hq9
      rw [Nat.mul_sub, Nat.mul_sub] at aux
      have hx := Nat.mul_le_mul_left q (show 136 ≤ ∑ d ∈ M.properDivisors, d by omega)
      have hy := Nat.mul_le_mul_left q h1
      omega

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma root_test_1 {p : ℕ} (hp : p.Prime) (h7 : 11 ≤ p) (h79 : p ≤ 31)
    (l : List ℕ) (hr : rootChk (135*p) (240*(1+p)) l = true) (hs : resChk p [135, 45, 27, 15, 9, 5, 3, 1] = true) :
    Cov (27 * 5 ^ 1 * p) ∧ Res p 135 := by
  have hh : ∑ d ∈ (135*p).divisors, d = 240*(1+p) := by
    rw [show 135*p = 3 ^ 3 * 5 ^ 1 * p ^ 1 by ring,
      sig_mul_pow hp (no_prod hp (not_dvd_pow hp (by decide) (by omega)) (not_dvd_pow hp (by decide) (by omega))),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rw [sigmaPE_succ_eq p 0]
    change 240 * (1 + p * 1) = _
    rw [mul_one]
  exact ⟨root_ok (by omega) hh l hr, res_ok (by omega) [135, 45, 27, 15, 9, 5, 3, 1] (by decide) (by decide) hs⟩

private lemma root_cases_1 {p : ℕ} (hp : p.Prime) (h7 : 11 ≤ p) (h79 : p ≤ 31) :
    Cov (27 * 5 ^ 1 * p) ∧ Res p 135 := by
  have wh : ∀ p ∈ Finset.Icc 11 31, Nat.Prime p → p ∈ ([11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
  have h := wh p (Finset.mem_Icc.mpr ⟨h7,h79⟩) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_test_1 hp h7 h79 [495, 297, 165, 135, 99, 55, 45, 33, 27, 15, 11, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_1 hp h7 h79 [585, 351, 195, 135, 117, 65, 45, 39, 27, 15, 13, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_1 hp h7 h79 [765, 459, 255, 153, 135, 85, 51, 45, 27, 17, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_1 hp h7 h79 [855, 513, 285, 171, 135, 95, 57, 45, 27, 19, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_1 hp h7 h79 [1035, 621, 345, 207, 135, 115, 69, 45, 27, 23, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_1 hp h7 h79 [1305, 783, 435, 261, 145, 135, 87, 45, 29, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_1 hp h7 h79 [1395, 837, 465, 279, 155, 135, 93, 45, 31, 27, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)

private lemma root_test_2 {p : ℕ} (hp : p.Prime) (h7 : 11 ≤ p) (h79 : p ≤ 66)
    (l : List ℕ) (hr : rootChk (675*p) (1240*(1+p)) l = true) (hs : resChk p [675, 225, 135, 75, 45, 27, 25, 15, 9, 5, 3, 1] = true) :
    Cov (27 * 5 ^ 2 * p) ∧ Res p 675 := by
  have hh : ∑ d ∈ (675*p).divisors, d = 1240*(1+p) := by
    rw [show 675*p = 3 ^ 3 * 5 ^ 2 * p ^ 1 by ring,
      sig_mul_pow hp (no_prod hp (not_dvd_pow hp (by decide) (by omega)) (not_dvd_pow hp (by decide) (by omega))),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rw [sigmaPE_succ_eq p 0]
    change 1240 * (1 + p * 1) = _
    rw [mul_one]
  exact ⟨root_ok (by omega) hh l hr, res_ok (by omega) [675, 225, 135, 75, 45, 27, 25, 15, 9, 5, 3, 1] (by decide) (by decide) hs⟩

private lemma root_cases_2 {p : ℕ} (hp : p.Prime) (h7 : 11 ≤ p) (h79 : p ≤ 66) :
    Cov (27 * 5 ^ 2 * p) ∧ Res p 675 := by
  have wh : ∀ p ∈ Finset.Icc 11 66, Nat.Prime p → p ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ) := by decide +kernel
  have h := wh p (Finset.mem_Icc.mpr ⟨h7,h79⟩) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_test_2 hp h7 h79 [2475, 1485, 825, 675, 495, 297, 275, 225, 165, 135, 99, 75, 55, 45, 33, 27, 25, 15, 11, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [2925, 1755, 975, 675, 585, 351, 325, 225, 195, 135, 117, 75, 65, 45, 39, 27, 25, 15, 13, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [3825, 2295, 1275, 765, 675, 459, 425, 255, 225, 153, 135, 85, 75, 51, 45, 27, 25, 17, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [4275, 2565, 1425, 855, 675, 513, 475, 285, 225, 171, 135, 95, 75, 57, 45, 27, 25, 19, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [5175, 3105, 1725, 1035, 675, 621, 575, 345, 225, 207, 135, 115, 75, 69, 45, 27, 25, 23, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [6525, 3915, 2175, 1305, 783, 725, 675, 435, 261, 225, 145, 135, 87, 75, 45, 29, 27, 25, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [6975, 4185, 2325, 1395, 837, 775, 675, 465, 279, 225, 155, 135, 93, 75, 45, 31, 27, 25, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [8325, 4995, 2775, 1665, 999, 925, 675, 555, 333, 225, 185, 135, 111, 75, 45, 37, 27, 25, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [9225, 5535, 3075, 1845, 1107, 1025, 675, 615, 369, 225, 205, 135, 123, 75, 45, 41, 27, 25, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [9675, 5805, 3225, 1935, 1161, 1075, 675, 645, 387, 225, 215, 135, 129, 75, 45, 43, 27, 25, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [10575, 6345, 3525, 2115, 1269, 1175, 705, 675, 423, 235, 225, 141, 135, 75, 47, 45, 27, 25, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [11925, 7155, 3975, 2385, 1431, 1325, 795, 675, 477, 265, 225, 159, 135, 75, 53, 45, 27, 25, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [13275, 7965, 4425, 2655, 1593, 1475, 885, 675, 531, 295, 225, 177, 135, 75, 59, 45, 27, 25, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test_2 hp h7 h79 [13725, 8235, 4575, 2745, 1647, 1525, 915, 675, 549, 305, 225, 183, 135, 75, 61, 45, 27, 25, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)

private lemma start {a p b : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) (h66 : p ≤ 66) (h31 : a = 1 → p ≤ 31)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : Cov (3 ^ 3 * 5 ^ a * p ^ b) := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hn := no_prod hp (not_dvd_pow (e := 3) hp h3 (by omega)) (not_dvd_pow (e := a) hp h5 (by omega))
  have h3a : 3 ∣ 3 ^ 3 * 5 ^ a := dvd_mul_of_dvd_left (by decide) _
  have h135 : 135 ∣ 3 ^ 3 * 5 ^ a := Nat.mul_dvd_mul_left 27 (dvd_pow_self 5 (by omega : a ≠ 0))
  have hsize : 135 * p ≤ 3 ^ 3 * 5 ^ a * p ^ 1 := by
    rw [pow_one]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) h135)
  by_cases h : a = 1
  · obtain ⟨h0,hr⟩ := root_cases_1 hp h11 (h31 h)
    subst a
    refine repeat_prime (w := 1) hp (by omega) (by positivity) hn h135 hr h3a
      (dvd_mul_of_dvd_left h135 _) (by omega) hsize ?_ b hb
    rw [pow_one p]; exact h0
  obtain ⟨h0,hr⟩ := root_cases_2 hp h11 h66
  have h5p : ¬ 5 ∣ p := fun h => (by omega : 5 ≠ p) ((Nat.prime_dvd_prime_iff_eq h5 hp).mp h)
  have hres : Res 5 27 := res_ok (by decide) [27,9,3,1] (by decide) (by decide) (by decide +kernel)
  rw [show 27 * 5 ^ 2 * p = 27 * p * 5 ^ 2 by ring] at h0
  have h1 := repeat_prime (w := 2) h5 le_rfl (by omega : 0 < 27 * p) (no_prod h5 (by decide) h5p)
    (dvd_mul_right 27 p) hres (dvd_mul_of_dvd_left (by decide) _)
    (by rw [show 27 * p * 5 ^ 2 = 135 * (p*5) by ring]; exact dvd_mul_right _ _)
    (by norm_num; omega) (by norm_num; omega) h0 a (by omega)
  rw [show 27 * p * 5 ^ a = 27 * 5 ^ a * p by ring] at h1
  have h675 : 675 ∣ 3 ^ 3 * 5 ^ a := Nat.mul_dvd_mul_left 27 (pow_dvd_pow 5 (by omega : 2 ≤ a))
  refine repeat_prime (w := 1) hp (by omega) (by positivity) hn h675 hr h3a
    (dvd_mul_of_dvd_left h135 _) (by omega) hsize ?_ b hb
  rw [pow_one]; exact h1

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

private lemma next_prime {M q k : ℕ} (hm : 1485 ≤ M) (hd : 135 ∣ M) (hq : 9 ≤ q)
    (hk : k ≤ 4) (ht : Tail M q k) (hdef : M.Deficient) (h10 : 10 ∣ ∑ d ∈ M.divisors, d)
    (hspecial : k ≤ 2 ∨ 2 * q + 136 ≤ ∑ d ∈ M.properDivisors, d ∨
      (∑ d ∈ M.divisors, d) + 10 ≠ 2 * M) : 2 * q + 136 ≤ ∑ d ∈ M.properDivisors, d := by
  let S := ∑ d ∈ M.divisors, d
  unfold Nat.Deficient at hdef
  have hsum := propsum (by omega : 0 < M)
  have h5 : 5 ∣ M := (by decide : 5 ∣ 135).trans hd
  have h10' : 10 ∣ 2 * M := Nat.mul_dvd_mul_left 2 h5
  have ht' : 2 * M * q < S * q + 2 * M * k := by
    unfold Tail at ht
    rw [Nat.mul_sub] at ht
    unfold S; omega
  have bound (b : ℕ) (hb : S + b ≤ 2 * M) : b * q < 2 * M * k := by
    have := Nat.mul_le_mul_right q hb
    rw [Nat.add_mul] at this
    omega
  have hsum' := large_prop hd (by omega : 0 < M)
  rcases hspecial with h | h | h
  · have := bound 10 (by unfold S; omega)
    have hle := Nat.mul_le_mul_left (2*M) h
    have hss : S + 10 = 2 * M ∨ S + 20 ≤ 2 * M := by unfold S; omega
    rcases hss with heq|hle'
    · unfold S at heq; omega
    · have := bound 20 hle'; omega
  · exact h
  · have := bound 20 (by unfold S; omega)
    have hle := Nat.mul_le_mul_left (2*M) hk
    have hss : S + 20 = 2 * M ∨ S + 30 ≤ 2 * M := by unfold S; omega
    rcases hss with heq|hle'
    · unfold S at heq; omega
    · have := bound 30 hle'; omega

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

private lemma ratio { U V a p b r c x i y j z k P R X Y Z : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 7 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (hp2 : 2 ≤ P) (hr2 : 2 ≤ R) (hx2 : 2 ≤ X) (hy2 : 2 ≤ Y) (hz2 : 2 ≤ Z)
    (hp3 : P ≤ p) (hr3 : R ≤ r) (hx3 : X ≤ x) (hy3 : Y ≤ y) (hz3 : Z ≤ z)
    (hW : (3 ^ 3 * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird)
    (b0 : sigmaPE 5 a * V ≤ 5 ^ a * U) (hV : 0 < V)
    (hcoef : 40 * (U * P * R * X * Y * Z) ≤
      54 * (V * (P-1) * (R-1) * (X-1) * (Y-1) * (Z-1))) : False := by
  have s6 := sig_all (e := 3) (a := a) (b := b) (c := c) (i := i) (j := j) (k := k) hp hr hx hy hz hp1 hpr hrx hxy hyz
  have b1 := (sigmaPE_mul_sub_lt_of_le hp2 hp3 b).le
  have b2 := (sigmaPE_mul_sub_lt_of_le hr2 hr3 c).le
  have b3 := (sigmaPE_mul_sub_lt_of_le hx2 hx3 i).le
  have b4 := (sigmaPE_mul_sub_lt_of_le hy2 hy3 j).le
  have b5 := (sigmaPE_mul_sub_lt_of_le hz2 hz3 k).le
  have hv := Nat.mul_le_mul_left (sigmaPE 3 3)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4) b5)
  let d := V * (P-1) * (R-1) * (X-1) * (Y-1) * (Z-1)
  have hm : sigmaPE 3 3 * (U * P * R * X * Y * Z) ≤ 2 * 3 ^ 3 * d := hcoef
  have hle : (sigmaPE 3 3 * sigmaPE 5 a * sigmaPE p b * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k) * d ≤ 2 * (3 ^ 3 * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) * d := by
    calc _ = sigmaPE 3 3 * ((sigmaPE 5 a * V) * (sigmaPE p b * (P-1)) * (sigmaPE r c * (R-1)) *
          (sigmaPE x i * (X-1)) * (sigmaPE y j * (Y-1)) * (sigmaPE z k * (Z-1))) := by unfold d; ring
      _ ≤ _ := hv
      _ = sigmaPE 3 3 * (U * P * R * X * Y * Z) * (5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) := by ring
      _ ≤ 2 * 3 ^ 3 * d * (5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) := Nat.mul_le_mul_right _ hm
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
  have hs := propsum (N := 3 ^ 3 * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) (by
    have := hp.pos; have := hr.pos; have := hx.pos; have := hy.pos; have := hz.pos; positivity)
  rw [s6] at hs
  omega

private lemma exceptional_A {a p b : ℕ} (ha : 1 ≤ a) (hp : 11 ≤ p) (hb : 1 ≤ b)
    (h : 27 * 5 ^ a * p ^ b < 50000) :
    40 * sigmaPE 5 a * sigmaPE p b + 10 ≠ 2 * (27 * 5 ^ a * p ^ b) := by
  have hpb := pow_ge_self (by omega : 1 ≤ p) hb
  have ha4 : a ≤ 3 := by
    by_contra! hh
    have h4 := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 4 ≤ a)
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 27 h4) (hp.trans hpb)
    omega
  interval_cases a
  · rw [← mul_assoc 2]
    change 240 * sigmaPE p b + 10 ≠ 270 * p ^ b
    omega
  · have he : b = 1 := by
      by_contra! hn
      have := (Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2 ≤ b))
      omega
    subst b
    rw [sigmaPE_succ_eq p 0, pow_one p]
    change 1240 * (1 + p * 1) + 10 ≠ 2 * (675 * p)
    omega
  · rw [← mul_assoc 2]
    change 6240 * sigmaPE p b + 10 ≠ 6750 * p ^ b
    omega

private lemma exceptional_B {a p b r c : ℕ} (ha : 1 ≤ a) (hp : 11 ≤ p) (hb : 1 ≤ b)
    (hr : p+2 ≤ r) (hc : 1 ≤ c) (hp' : p.Prime) (h : 27 * 5 ^ a * p ^ b * r ^ c < 400000) :
    40 * sigmaPE 5 a * sigmaPE p b * sigmaPE r c + 10 ≠ 2 * (27 * 5 ^ a * p ^ b * r ^ c) := by
  have hpb := pow_ge_self (by omega : 1 ≤ p) hb
  have hrc := pow_ge_self (by omega : 1 ≤ r) hc
  have hr0 := le_trans (by omega : 13 ≤ r) hrc
  have ha4 : a ≤ 3 := by
    by_contra! hh
    have h4 := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 4 ≤ a)
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h4) (hp.trans hpb)) hr0
    omega
  interval_cases a
  · rw [mul_assoc (40 * sigmaPE 5 1), mul_assoc (27 * 5 ^ 1)]
    change 240 * (sigmaPE p b * sigmaPE r c) + 10 ≠ 2 * (135 * (p ^ b * r ^ c))
    omega
  · have he : b = 1 := by
      by_contra! hn
      have hl := (Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2 ≤ b))
      have := Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 5 ^ 2) hl) hr0
      omega
    have hf : c = 1 := by
      by_contra! hn
      have hl := (Nat.pow_le_pow_left (by omega : 13 ≤ r) 2).trans (Nat.pow_le_pow_right (by omega : 0 < r) (by omega : 2 ≤ c))
      have := Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 5 ^ 2) (hp.trans hpb)) hl
      omega
    have h24 : p ≤ 24 := by
      by_contra! hh
      have := Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 5 ^ 2) ((by omega : 25 ≤ p).trans hpb)) ((by omega : 27 ≤ r).trans hrc)
      omega
    subst b c
    rw [sigmaPE_succ_eq p 0, sigmaPE_succ_eq r 0, pow_one p, pow_one r]
    change 1240 * (1 + p * 1) * (1 + r * 1) + 10 ≠ 2 * (675 * p * r)
    have hl : ∀ p ∈ Finset.Icc 11 24, Nat.Prime p → p ∈ ([11,13,17,19,23] : List ℕ) := by decide
    have hh := hl p (Finset.mem_Icc.mpr ⟨hp,h24⟩) hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> omega
  · rw [mul_assoc (40 * sigmaPE 5 3), mul_assoc (27 * 5 ^ 3)]
    change 6240 * (sigmaPE p b * sigmaPE r c) + 10 ≠ 2 * (3375 * (p ^ b * r ^ c))
    omega

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

set_option maxHeartbeats 2000000 in
private lemma close { a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 11 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : (3 ^ 3 * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) < 10^21)
    (hdef : ∀ d ∈ (3 ^ 3 * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hw : (3 ^ 3 * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  have h7 : 7 ≤ p := by omega
  have h66 : p ≤ 66 := by
    by_contra! hl
    exact ratio hp hr hx hy hz h7 hpr hrx hxy hyz (by decide : 2 ≤ 67) (by decide : 2 ≤ 67)
      (by decide : 2 ≤ 67) (by decide : 2 ≤ 67) (by decide : 2 ≤ 67)
      hl (by omega) (by omega) (by omega) (by omega) hw
      (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) le_rfl a).le (by decide) (by decide)
  have h31 : a = 1 → p ≤ 31 := by
    intro he
    subst a
    by_contra! hl
    have h37 := prime_gap hp (a := 32) (b := 37) hl (by decide)
    have h41 := prime_gap hr (a := 39) (b := 41) (by omega) (by decide)
    have h43 : 43 ≤ x := by omega
    have h47 := prime_gap hy (a := 45) (b := 47) (by omega) (by decide)
    have h53 := prime_gap hz (a := 49) (b := 53) (by omega) (by decide)
    exact ratio hp hr hx hy hz h7 hpr hrx hxy hyz (by decide : 2 ≤ 37) (by decide : 2 ≤ 41)
      (by decide : 2 ≤ 43) (by decide : 2 ≤ 47) (by decide : 2 ≤ 53)
      h37 h41 h43 h47 h53 hw (by decide : sigmaPE 5 1 * 5 ≤ 5 ^ 1 * 6) (by decide) (by decide)
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  let A := 3 ^ 3 * 5 ^ a * p ^ b
  let B := A * r ^ c
  let C := B * x ^ i
  let D := C * y ^ j
  let N := D * z ^ k
  change N.Weird at hw
  change N < 10^21 at hn
  have cA : Cov A := start hp hp1 h66 h31 ha hb
  have dA : 135 ∣ A := dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 27 (dvd_pow_self 5 (by omega : a ≠ 0))) _
  have mA : 1485 ≤ A := Nat.mul_le_mul (Nat.mul_le_mul_left 27 (pow_ge_self (q := 5) (by decide) ha)) (hp1.trans (pow_ge_self hp.pos hb))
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
  have dB : 135 ∣ B := dvd_mul_of_dvd_left dA _
  have dC : 135 ∣ C := dvd_mul_of_dvd_left dB _
  have dD : 135 ∣ D := dvd_mul_of_dvd_left dC _
  have dN : 135 ∣ N := dvd_mul_of_dvd_left dD _
  have nr : ¬ r ∣ A := (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))
  have nx : ¬ x ∣ B := (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))
  have ny : ¬ y ∣ C := (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))
  have nz : ¬ z ∣ D := (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))
  have sA : ∑ d ∈ A.divisors, d = 40 * sigmaPE 5 a * sigmaPE p b := by
    have h := sig_all (e := 3) (a := a) (b := b) (c := 0) (i := 0) (j := 0) (k := 0)
      hp hr hx hy hz h7 hpr hrx hxy hyz
    simp only [pow_zero, mul_one, sigmaPE] at h
    exact h
  have fA : A.Deficient := hdef A (Nat.mem_properDivisors.mpr ⟨da, by omega⟩)
  have tA : 10 ∣ ∑ d ∈ A.divisors, d := by rw [sA]; exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 10 ∣ 40) _) _)
  have sB : ∑ d ∈ B.divisors, d = 40 * sigmaPE 5 a * sigmaPE p b * sigmaPE r c := by
    unfold B; rw [sig_mul_pow hr nr, sA]
  have fB : B.Deficient := hdef B (Nat.mem_properDivisors.mpr ⟨db, by omega⟩)
  have tB : 10 ∣ ∑ d ∈ B.divisors, d := by rw [sB]; exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 10 ∣ 40) _) _) _)
  have sC : ∑ d ∈ C.divisors, d = 40 * sigmaPE 5 a * sigmaPE p b * sigmaPE r c * sigmaPE x i := by
    unfold C; rw [sig_mul_pow hx nx, sB]
  have fC : C.Deficient := hdef C (Nat.mem_properDivisors.mpr ⟨dc, by omega⟩)
  have tC : 10 ∣ ∑ d ∈ C.divisors, d := by rw [sC]; exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 10 ∣ 40) _) _) _) _)
  have sD : ∑ d ∈ D.divisors, d = 40 * sigmaPE 5 a * sigmaPE p b * sigmaPE r c * sigmaPE x i * sigmaPE y j := by
    unfold D; rw [sig_mul_pow hy ny, sC]
  have fD : D.Deficient := hdef D (Nat.mem_properDivisors.mpr ⟨dd, by omega⟩)
  have tD : 10 ∣ ∑ d ∈ D.divisors, d := by rw [sD]; exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 10 ∣ 40) _) _) _) _) _)
  have eA : 2 * r + 136 ≤ ∑ d ∈ A.properDivisors, d ∨ (∑ d ∈ A.divisors, d) + 10 ≠ 2 * A := by
    by_cases h : A < 50000
    · right; rw [sA]; exact exceptional_A ha hp1 hb h
    left
    have hsum := large_prop dA (by omega)
    have hnr : r < 12000 := by
      by_contra! hl
      have h1 : 50000 * 12000 ≤ B := (Nat.mul_le_mul (by omega : 50000 ≤ A) hl).trans lb
      have h2 := (Nat.mul_le_mul h1 (by omega : 12000 ≤ x)).trans lc
      have h3' := (Nat.mul_le_mul h2 (by omega : 12000 ≤ y)).trans ld
      have := (Nat.mul_le_mul h3' (by omega : 12000 ≤ z)).trans ln
      omega
    omega
  have eB : 2 * x + 136 ≤ ∑ d ∈ B.properDivisors, d ∨ (∑ d ∈ B.divisors, d) + 10 ≠ 2 * B := by
    by_cases h : B < 400000
    · right; rw [sB]; exact exceptional_B ha hp1 hb hpr hc hp h
    left
    have hsum := large_prop dB (by omega)
    have hnx : x < 150000 := by
      by_contra! hl
      have h1 := (Nat.mul_le_mul (by omega : 400000 ≤ B) hl).trans lc
      have h2 := (Nat.mul_le_mul h1 (by omega : 150000 ≤ y)).trans ld
      have := (Nat.mul_le_mul h2 (by omega : 150000 ≤ z)).trans ln
      omega
    omega
  have tailA : Tail A r 4 := by
    have h0 := close_tail (by omega : 0 < N) hw.1 (by omega : 9 ≤ r)
    have h1 := peel hz nz (by omega : 9 ≤ r) (by omega) (by decide) h0
    have h2 := peel hy ny (by omega : 9 ≤ r) (by omega) (by decide) h1
    have h3 := peel hx nx (by omega : 9 ≤ r) (by omega) (by decide) h2
    have h4 := peel hr nr (by omega : 9 ≤ r) (by omega) (by decide) h3
    exact h4
  have qA := next_prime (by omega : 1485 ≤ A) dA (by omega : 9 ≤ r) (by decide : 4 ≤ 4)
    tailA fA tA (Or.inr eA)
  have cB : Cov B := cov_qlift hr (by omega) nr dA (by omega) cA (by omega) qA c
  have tailB : Tail B x 3 := by
    have h0 := close_tail (by omega : 0 < N) hw.1 (by omega : 9 ≤ x)
    have h1 := peel hz nz (by omega : 9 ≤ x) (by omega) (by decide) h0
    have h2 := peel hy ny (by omega : 9 ≤ x) (by omega) (by decide) h1
    have h3 := peel hx nx (by omega : 9 ≤ x) (by omega) (by decide) h2
    exact h3
  have qB := next_prime (by omega : 1485 ≤ B) dB (by omega : 9 ≤ x) (by decide : 3 ≤ 4)
    tailB fB tB (Or.inr eB)
  have cC : Cov C := cov_qlift hx (by omega) nx dB (by omega) cB (by omega) qB i
  have tailC : Tail C y 2 := by
    have h0 := close_tail (by omega : 0 < N) hw.1 (by omega : 9 ≤ y)
    have h1 := peel hz nz (by omega : 9 ≤ y) (by omega) (by decide) h0
    have h2 := peel hy ny (by omega : 9 ≤ y) (by omega) (by decide) h1
    exact h2
  have qC := next_prime (by omega : 1485 ≤ C) dC (by omega : 9 ≤ y) (by decide : 2 ≤ 4)
    tailC fC tC (Or.inl (by decide))
  have cD : Cov D := cov_qlift hy (by omega) ny dC (by omega) cC (by omega) qC j
  have tailD : Tail D z 1 := by
    have h0 := close_tail (by omega : 0 < N) hw.1 (by omega : 9 ≤ z)
    have h1 := peel hz nz (by omega : 9 ≤ z) (by omega) (by decide) h0
    exact h1
  have qD := next_prime (by omega : 1485 ≤ D) dD (by omega : 9 ≤ z) (by decide : 1 ≤ 4)
    tailD fD tD (Or.inl (by decide))
  have cN : Cov N := cov_qlift hz (by omega) nz dD (by omega) cD (by omega) qD k
  have h5s : 5 ∣ ∑ d ∈ N.divisors, d := by
    unfold N; rw [sig_mul_pow hz nz]; exact dvd_mul_of_dvd_left ((by decide : 5 ∣ 10).trans tD) _
  have hN : 135 < N := by omega
  have hs := propsum (by omega : 0 < N)
  have ha' := hw.1
  unfold Nat.Abundant at ha'
  have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
  let t := (∑ d ∈ N.divisors, d) - 2 * N
  have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hi' : 68 ≤ t
    · exact cN t hi' (by unfold t; omega)
    · have hd : 5 ∣ t := Nat.dvd_sub h5s (dvd_mul_of_dvd_right ((by decide : 5 ∣ 135).trans dN) 2)
      exact small_five dN hN (by omega) hd
  obtain ⟨T,hT,heq⟩ := ht
  exact hw.2 (pseudoperfect_of_complement (by omega) hab hT heq)

set_option maxHeartbeats 1500000 in
private lemma no_seven {n : ℕ} (hn : 945 < n) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ^ 3 ∣ n)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) : False := by
  have hd : 945 ∣ n := by
    have h27 := (by decide : 27 ∣ 3 ^ 3).trans h3
    exact (by decide : Nat.Coprime 135 7).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 27 5).mul_dvd_of_dvd_of_dvd h27 h5) h7
  have h := hdef 945 (Nat.mem_properDivisors.mpr ⟨hd,by omega⟩)
  have he : ∑ d ∈ (945 : ℕ).divisors, d = 1920 := by
    rw [show 945 = 3 ^ 3 * 5 ^ 1 * 7 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  unfold Nat.Deficient at h
  have hs := propsum (by decide : 0 < 945)
  rw [he] at hs
  have hh : (∑ d ∈ (945 : ℕ).properDivisors, d) = 975 := Nat.add_right_cancel (show (∑ d ∈ (945 : ℕ).properDivisors, d) + 945 = 975 + 945 from hs)
  rw [hh] at h
  exact (by decide : ¬ 975 < 945) h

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

private lemma finish {n : ℕ} (hn : n < 10^21) (ho : Odd n) (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 7) (h5 : 5 ∣ n)
    (he : n.factorization 3 = 3) : n.Pseudoperfect := by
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
  have h7 : u ≠ 7 := by
    intro h
    have hd : 7 ∣ n := by
      rw [← hprod]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [← h]; exact dvd_pow_self u (by omega)) _) _) _) _) _
    have h3' : 3 ^ 3 ∣ n := by
      have h3' := pow_dvd_pow 3 (by omega : 3 ≤ n.factorization 3)
      conv_rhs => rw [← hprod]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3' _) _) _) _) _) _
    have hbig : 945 < n := by
      have hq : 9 ≤ q ^ n.factorization q := le_trans (by omega : 9 ≤ q) (pow_ge_self pq.pos eq)
      have hlarge := Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3 ≤ n.factorization 3))
          (pow_ge_self (by decide : 1 ≤ 5) (hi 5 (by simp)).2.2))
        (le_trans (by omega : 7 ≤ u) (pow_ge_self pu.pos eu))) hq
      have ht := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hlarge
        (show 1 ≤ r ^ n.factorization r from pow_pos pr.pos _)) (show 1 ≤ s ^ n.factorization s from pow_pos ps.pos _)) (show 1 ≤ t ^ n.factorization t from pow_pos pt.pos _)
      rw [hprod] at ht
      omega
    exact no_seven hbig hdef h3' h5 hd
  have h11 : 11 ≤ u := prime_gap pu (a := 8) (by omega) (by decide)
  by_contra hw
  rw [he] at hprod
  exact close pu pq pr ps pt (by omega) (by omega) (by omega) (by omega) (by omega)
    (hi 5 (by simp)).2.2 eu eq er es et (by rw [hprod]; exact hn) (by rw [hprod]; exact hdef)
    (by rw [hprod]; exact ⟨ha, hw⟩)

end CubicFive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1.H1 := by
  intro n hn ho ha hdef h3 hc h5 he
  exact CubicFive.finish hn ho ha hdef h3 hc h5 he
