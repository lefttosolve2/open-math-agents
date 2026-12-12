import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-
Abundancy confines the next two primes p,q to a small range.
Lift the interval from 975p through p, 13 and the three remaining
prime powers. In small prefixes a narrow positive deficit determines
the next prime by a single quotient. For excesses missed by the initial
interval, use a scaled modular inverse in a finite prime-power search.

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
  ∀ t, 52 ≤ t → t + 52 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 52 ≤ t → t + 52 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 52 ≤ t → t < 52 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 104 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 52 ≤ t → t + 52 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 52 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 52 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 52 ≤ x := by
        have h0 : p * 52 = 52 * p := Nat.mul_comm p 52
        have : p * 52 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 52 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 104) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 52 ≤ t → t < 52 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 104 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 52 && Nat.ble (s - m - 52) iv.2)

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
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ 240 ∧ (∑ d ∈ R, d) % p = c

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

private def baseL : List ℕ := [975, 325, 195, 75, 65, 39, 25, 15, 13, 5, 3, 1]

private lemma approximate (j : ℕ) (h : j ≤ 54) :
    ∃ U ⊆ (975 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 3 := by
  have cert : ∀ i : Fin 55, (subsetSumIvs baseL.tail).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 3)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 3)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL.tail (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL.tail, 975 % d = 0 ∧ d < 975 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 975 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 4*q + 104 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 52 ≤ t) (ht' : t < 52*q + (52 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 52) / q
  have hj : j ≤ 54 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 52 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 52 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 52) q
    have hm := Nat.mod_lt (t - 52) hp.pos
    unfold j
    omega
  have hupper := Nat.mul_le_mul_left q hhi
  rw [Nat.mul_add, mul_comm q 3] at hupper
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hd : 975 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hlarge : 975 ≤ M) (hbig : 4 * q + 104 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hd hM hcov hlarge hbig k
    refine cov_lift hq hnd hM (52 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 52 < q * (52 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 52 q
        have := Nat.mod_lt 52 hq.pos
        omega
      have hhi := Nat.mul_div_le 52 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (52 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 975).trans hd) hM
      have aux := Nat.mul_le_mul_right ((∑ d ∈ M.properDivisors, d) - 104) hq9
      rw [Nat.mul_sub, Nat.mul_sub] at aux
      have hx := Nat.mul_le_mul_left q (show 104 ≤ ∑ d ∈ M.properDivisors, d by omega)
      have hy := Nat.mul_le_mul_left q h1
      omega

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def Ps : List ℕ := [17,19,23,29,31,37]

private lemma root_p {p : ℕ} (hp : p ∈ Ps) : Cov (975*p) := by
  simp only [Ps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · have hsum : ∑ d ∈ (975 * 17 : ℕ).divisors, d = 31248 := by
      rw [show (975 * 17 : ℕ) = 3^1 * 5^2 * 13^1 * 17^1 by decide,
        sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
        sum_divisors_prime_pow_eq_sigmaPE (by decide)]
      rfl
    exact root_ok (by decide) hsum [5525, 3315, 1275, 1105, 975, 663, 425, 325, 255, 221, 195, 85, 75, 65, 51, 39, 25, 17, 15, 13, 5, 3, 1] (by decide +kernel)
  · have hsum : ∑ d ∈ (975 * 19 : ℕ).divisors, d = 34720 := by
      rw [show (975 * 19 : ℕ) = 3^1 * 5^2 * 13^1 * 19^1 by decide,
        sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
        sum_divisors_prime_pow_eq_sigmaPE (by decide)]
      rfl
    exact root_ok (by decide) hsum [6175, 3705, 1425, 1235, 975, 741, 475, 325, 285, 247, 195, 95, 75, 65, 57, 39, 25, 19, 15, 13, 5, 3, 1] (by decide +kernel)
  · have hsum : ∑ d ∈ (975 * 23 : ℕ).divisors, d = 41664 := by
      rw [show (975 * 23 : ℕ) = 3^1 * 5^2 * 13^1 * 23^1 by decide,
        sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
        sum_divisors_prime_pow_eq_sigmaPE (by decide)]
      rfl
    exact root_ok (by decide) hsum [7475, 4485, 1725, 1495, 975, 897, 575, 345, 325, 299, 195, 115, 75, 69, 65, 39, 25, 23, 15, 13, 5, 3, 1] (by decide +kernel)
  · have hsum : ∑ d ∈ (975 * 29 : ℕ).divisors, d = 52080 := by
      rw [show (975 * 29 : ℕ) = 3^1 * 5^2 * 13^1 * 29^1 by decide,
        sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
        sum_divisors_prime_pow_eq_sigmaPE (by decide)]
      rfl
    exact root_ok (by decide) hsum [9425, 5655, 2175, 1885, 1131, 975, 725, 435, 377, 325, 195, 145, 87, 75, 65, 39, 29, 25, 15, 13, 5, 3, 1] (by decide +kernel)
  · have hsum : ∑ d ∈ (975 * 31 : ℕ).divisors, d = 55552 := by
      rw [show (975 * 31 : ℕ) = 3^1 * 5^2 * 13^1 * 31^1 by decide,
        sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
        sum_divisors_prime_pow_eq_sigmaPE (by decide)]
      rfl
    exact root_ok (by decide) hsum [10075, 6045, 2325, 2015, 1209, 975, 775, 465, 403, 325, 195, 155, 93, 75, 65, 39, 31, 25, 15, 13, 5, 3, 1] (by decide +kernel)
  · have hsum : ∑ d ∈ (975 * 37 : ℕ).divisors, d = 65968 := by
      rw [show (975 * 37 : ℕ) = 3^1 * 5^2 * 13^1 * 37^1 by decide,
        sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
        sum_divisors_prime_pow_eq_sigmaPE (by decide)]
      rfl
    exact root_ok (by decide) hsum [12025, 7215, 2775, 2405, 1443, 975, 925, 555, 481, 325, 195, 185, 111, 75, 65, 39, 37, 25, 15, 13, 5, 3, 1] (by decide +kernel)

private lemma repeat_step {p m k : ℕ} (hp : p.Prime) (hp₀ : 13 ≤ p) (hp₁ : p ≤ 37)
    (hnd : ¬ p ∣ m) (h3 : 3 ∣ m) (hres : Res p m) (hm : 0 < m)
    (hL : 16575 ≤ m*p^k) (ih : Cov (m*p^k)) : Cov (m*p^(k+1)) := by
  have hM : 0 < m*p^k := by omega
  have hprop := three_le_prop (dvd_mul_of_dvd_left h3 _) hM
  refine cov_lift hp hnd hm 240 ih ?_ ?_ ?_
  · intro c hc
    obtain ⟨T,hT,hs⟩ := hres c hc
    exact ⟨T,fun d hd => Nat.mem_divisors.mpr ⟨hT d hd,hm.ne'⟩,hs⟩
  · intro t ht hu
    obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
    exact ⟨T,hT.trans (prop_mono ⟨p,by rw [pow_succ _ k,mul_assoc]⟩ (by positivity)),hs⟩
  · have hsub := propsum_mono (N := m*p^k) (d := m) ⟨p^k,rfl⟩ hM.ne'
    have hh := propsum hm
    have hm' := Nat.le_mul_of_pos_right m (pow_pos hp.pos k)
    have hmul := Nat.mul_le_mul_right (∑ d ∈ (m*p^k).properDivisors, d) hp₀
    omega

private lemma repeat_p {p : ℕ} (hp : p.Prime) (hp₀ : 17 ≤ p) (hp₁ : p ≤ 37)
    (hnd : ¬ p ∣ 975) (hpL : p ∈ Ps) : ∀ b : ℕ, 1 ≤ b → Cov (975*p^b)
  | 0, hb => by omega
  | 1, _ => by simpa using root_p hpL
  | b+2, _ => by
    have hres : Res p 975 := by
      have check : ∀ x ∈ Ps, resChk x [75,65,39,25,15,13,5,3,1] = true := by decide +kernel
      exact res_ok (by omega) _ (by decide) (by decide) (check p hpL)
    have hlow := hp₀.trans (pow_ge_self hp.one_lt.le (by omega : 1 ≤ b+1))
    exact repeat_step hp (by omega) hp₁ hnd (by decide) hres (by decide)
      (Nat.mul_le_mul_left 975 hlow) (repeat_p hp hp₀ hp₁ hnd hpL (b+1) (by omega))

private lemma repeat_thirteen {p b : ℕ} (hp : p.Prime) (hp₀ : 17 ≤ p) (hp₁ : p ≤ 37)
    (hnd : ¬ p ∣ 975) (hpL : p ∈ Ps) (hb : 1 ≤ b) : ∀ a : ℕ, 1 ≤ a → Cov (75*p^b*13^a)
  | 0, ha => by omega
  | 1, _ => by
    rw [pow_one, mul_right_comm]
    exact repeat_p hp hp₀ hp₁ hnd hpL b hb
  | a+2, _ => by
    have hres : Res 13 (75*p^b) := by
      have hr : Res 13 75 := res_ok (by decide) [75,25,15,5,3,1] (by decide) (by decide) (by decide +kernel)
      intro c hc
      obtain ⟨T,hT,hs⟩ := hr c hc
      exact ⟨T,fun d hd => dvd_mul_of_dvd_left (hT d hd) _,hs⟩
    have hlow := hp₀.trans (pow_ge_self hp.one_lt.le hb)
    have hnd' : ¬ 13 ∣ 75*p^b := no_prod (by decide) (by decide) (not_dvd_pow (by decide) hp (by omega))
    exact repeat_step (by decide : Nat.Prime 13) le_rfl (by decide) hnd' (dvd_mul_of_dvd_left (by decide) _)
      hres (by positivity) (Nat.mul_le_mul (Nat.mul_le_mul_left 75 hlow)
        (pow_ge_self (q := 13) (by decide) (by omega : 1 ≤ a+1)))
      (repeat_thirteen hp hp₀ hp₁ hnd hpL hb (a+1) (by omega))

private lemma large_prop {M : ℕ} (hd : 975 ∣ M) (hp : 0 < M) :
    3 * M ≤ 4 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨a,rfl⟩ := hd
  have ha : 0 < a := by omega
  have hsum : ∑ d ∈ (975 : ℕ).divisors, d = 1736 := by
    rw [show 975 = 3^1*5^2*13^1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  have h := propsum (by decide : 0 < 975)
  rw [hsum] at h
  have hs : ∑ d ∈ (975 : ℕ).properDivisors, d = 761 := Nat.add_right_cancel
    (show (∑ d ∈ (975 : ℕ).properDivisors, d) + 975 = 761 + 975 from h)
  have hsub : (975 : ℕ).properDivisors.image (· * a) ⊆ (975*a).properDivisors := by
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

/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2,7,10,11,12,27,35,50,51]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (3 * u) + D ∧ 3 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (3 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (3 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (3 * (u * T)) + D ∧ 3 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (3 * (u * q ^ e * T)) + D := hW
        _ = 2 * (3 * (u * (q ^ e * T))) + D := by ring
    · calc 3 * (u * (q ^ e * T)) = 3 * (u * q ^ e * T) := by ring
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
    2 * (3 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 3 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (3 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (3 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (3 * u) * (q - 1) ^ ys.length)
          = 2 * (3 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 3 * u * q ^ ys.length ≤ 3 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 3 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (3 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (3 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (3 * (u * T)) := by
    rw [show 2 * (3 * (u * T)) = 2 * (3 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (3 * u))) T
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
  Nat.blt s (2 * (3*u)) && Ds.any (fun D => Nat.beq (D % Nat.gcd s (2 * (3*u))) 0 && resB (3*u) s D)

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
  let m := 3 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (3 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (3 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (3 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (3 * u)) ∣ D)
    (hlt : s < 2 * (3 * u)) {lo : ℕ} {ys : List (ℕ × ℕ)}
    (hsol : Sol D u s lo ys) : okB u s = true := by
  obtain ⟨W,T,hW,hb,_⟩ := sol_total D ys _ _ _ hsol
  rw [← mul_assoc 3] at hW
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
    have heq' : s * sigmaPE q e = 2 * (3 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 3 * u * q ^ e < NB := by
      calc 3 * u * q ^ e = 3 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (3 * u) - s) - 1) / (2 * (3 * u) - s)) = true then
        (s - D + (2 * (3 * u) - s) - 1) / (2 * (3 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (3 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (3 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef hsol
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 3 * (u * q ^ j * T) := by
          have hp : 0 < 3 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 3 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 3 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 3 * u * q ^ j * q ^ k' ≤ 3 * (u * q ^ e * T) := by
        calc 3 * u * q ^ j * q ^ k' ≤ 3 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 3 * (u * q ^ e * T) := by ring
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

private lemma small_cases {N : ℕ} (hN : 975 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 52)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  let L := [75,65,39,25,15,13,5,3,1]
  have hchk : ∀ i ∈ Finset.Ico 1 52, i ∉ Ds → hit (subsetSumIvs L) i = true := by
    unfold L; decide +kernel
  obtain ⟨T,hT,h⟩ := hit_ok (l := L) (by unfold L; decide) (hchk t (Finset.mem_Ico.mpr ⟨ht0,ht⟩) hD)
  refine ⟨T,?_,h⟩
  apply Finset.Subset.trans _ (prop_mono hN hN0)
  intro d hd
  have hs : ∀ i ∈ L, i ∣ 975 ∧ i < 975 := by unfold L; decide +kernel
  exact Nat.mem_properDivisors.mpr (hs d (List.mem_toFinset.mp (hT hd)))

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 3 * u)
    (hs : ∑ d ∈ (3 * u).divisors, d = s) :
    ∑ d ∈ (3 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 3 * (u * q ^ e) = 3 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 3 * u) : ¬ q ∣ 3 * (u * p ^ k) := by
  rw [show 3 * (u * p ^ k) = 3 * u * p ^ k by ring]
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

private lemma unique_small {m s q b : ℕ} (hg : s+12 ≤ 2*m) (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hd : s*sigmaPE q b < 2*(m*q^b)) (h : 2*(m*q^b) < s*sigmaPE q b + 12) :
    q = s / (2*m-s) + 1 := by
  let d := 2*m-s
  have h0 : d+s = 2*m := by unfold d; omega
  have h12 : 12 ≤ d := by unfold d; omega
  cases b with
  | zero => omega
  | succ a =>
    have hlo : s < d*q := by
      by_contra! hle
      have hh := Nat.mul_le_mul_right (q^a) hle
      rw [mul_assoc, ← pow_succ'] at hh
      have hi := Nat.mul_le_mul_left s (sigmaPE_ge_pow q a)
      have he := congrArg (· * q^(a+1)) h0
      simp only [Nat.add_mul,mul_assoc 2] at he
      rw [show sigmaPE q (a+1) = sigmaPE q a + q^(a+1) by rfl, Nat.mul_add] at hd
      omega
    have hhi : d*(q-1) ≤ s := by
      by_contra! hh
      have h1 := sigmaPE_mul_sub_add_one (by omega : 1 ≤ q) a
      have hm := Nat.mul_le_mul_right (sigmaPE q a) hh.le
      rw [mul_assoc d, mul_comm (q-1)] at hm
      have h2 : d * q^(a+1) = d*((q-1)*sigmaPE q a) + d := by
        rw [mul_comm (q-1), ← h1, Nat.mul_add, mul_one]
      have he := congrArg (· * q^(a+1)) h0
      simp only [Nat.add_mul,mul_assoc 2] at he
      rw [mul_comm (q-1)] at h2
      rw [show sigmaPE q (a+1) = sigmaPE q a + q^(a+1) by rfl,Nat.mul_add] at h
      omega
    have hl : q-1 ≤ s/d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hhi)
    have hu : s/d < q := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hlo)
    change q = s / d + 1
    omega

private def Qs : List ℕ := [19,23,29,31,37,41,43,47,53,59,61]

private lemma coefs {j p b q a : ℕ} (hp : 17 ≤ p) (hq : 19 ≤ q) :
    124 * sigmaPE 13 j + 15*13^j ≤ 2*(75*13^j) ∧
    124 * sigmaPE 13 j * sigmaPE p b + 7*(13^j*p^b) ≤ 2*(75*13^j*p^b) ∧
    75*13^(j+b+a) ≤ 75*13^j*p^b*q^a := by
  have h1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 13) (le_refl 13) j
  have h2 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 17) hp b
  have h := Nat.mul_le_mul h1.le h2.le
  norm_num only [Nat.reduceSub] at h1 h
  rw [mul_mul_mul_comm, mul_mul_mul_comm (13^j)] at h
  refine ⟨by omega,?_,?_⟩
  · rw [mul_assoc 124,mul_assoc 75]; omega
  · simp only [pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_left (by omega : 13 ≤ p) _) (Nat.pow_le_pow_left (by omega : 13 ≤ q) _)))

private lemma first_gap {j p b q a : ℕ} (hj : 1 ≤ j) (hpP : p ∈ Ps) (hb : 1 ≤ b)
    (hqQ : q ∈ Qs) (ha : 1 ≤ a) (hs : j+b+a ≤ 7)
    (hd : 124 * sigmaPE 13 j * sigmaPE p b * sigmaPE q a < 2*(75*13^j*p^b*q^a)) :
    124 * sigmaPE 13 j * sigmaPE p b * sigmaPE q a + 24 ≤ 2*(75*13^j*p^b*q^a) := by
  have check : ∀ i ∈ Finset.Icc 1 5, ∀ k ∈ Finset.Icc 1 (6-i), ∀ l ∈ Finset.Icc 1 (7-i-k),
      ∀ p ∈ Ps, ∀ q ∈ Qs,
        let s := 124 * sigmaPE 13 i * sigmaPE p k * sigmaPE q l
        let m := 75*13^i*p^k*q^l
        s < 2*m → s + 24 ≤ 2*m := by decide +kernel
  exact check j (Finset.mem_Icc.mpr (by omega)) b (Finset.mem_Icc.mpr (by omega))
    a (Finset.mem_Icc.mpr (by omega)) p hpP q hqQ hd

private lemma second_gap {j p b q a r c : ℕ} (hj : 1 ≤ j) (hpP : p ∈ Ps) (hb : 1 ≤ b)
    (hqQ : q ∈ Qs) (ha : 1 ≤ a) (hr : 2 ≤ r) (hc : 1 ≤ c) (hs : j+b+a+c ≤ 7)
    (hd : 124*sigmaPE 13 j*sigmaPE p b*sigmaPE q a < 2*(75*13^j*p^b*q^a))
    (hd' : 124*sigmaPE 13 j*sigmaPE p b*sigmaPE q a*sigmaPE r c < 2*(75*13^j*p^b*q^a*r^c)) :
    124*sigmaPE 13 j*sigmaPE p b*sigmaPE q a*sigmaPE r c + 12 ≤ 2*(75*13^j*p^b*q^a*r^c) := by
  have check : ∀ i ∈ Finset.Icc 1 4, ∀ k ∈ Finset.Icc 1 (5-i), ∀ l ∈ Finset.Icc 1 (6-i-k),
      ∀ n ∈ Finset.Icc 1 (7-i-k-l), ∀ p ∈ Ps, ∀ q ∈ Qs,
        let s := 124 * sigmaPE 13 i * sigmaPE p k * sigmaPE q l
        let m := 75*13^i*p^k*q^l
        let t := s / (2*m-s) + 1
        s*sigmaPE t n < 2*(m*t^n) → s*sigmaPE t n + 12 ≤ 2*(m*t^n) := by decide +kernel
  by_contra! h
  have hg := first_gap hj hpP hb hqQ ha (by omega) hd
  have hu := unique_small (m := 75*13^j*p^b*q^a) (s := 124*sigmaPE 13 j*sigmaPE p b*sigmaPE q a) (by omega) hr hc hd' h
  have hx := check j (Finset.mem_Icc.mpr (by omega)) b (Finset.mem_Icc.mpr (by omega))
    a (Finset.mem_Icc.mpr (by omega)) c (Finset.mem_Icc.mpr (by omega)) p hpP q hqQ
  dsimp only at hx
  rw [← hu] at hx
  exact h.not_ge (hx hd')

private lemma tail_bound {M q k d : ℕ} (h : Tail M q k) (hg : (∑ i ∈ M.divisors, i) + d ≤ 2*M) :
    d*q < 2*M*k := by
  unfold Tail at h
  have hh := Nat.mul_le_mul_right q hg
  rw [Nat.add_mul] at hh
  rw [Nat.mul_sub] at h
  omega

private lemma bounds {j p b q a r c t f : ℕ} (hj : 1 ≤ j) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (ht : t.Prime) (hp0 : 17 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrt : r+2 ≤ t)
    (hb : 1 ≤ b) (ha : 1 ≤ a) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (nd0 : ¬ p ∣ 75*13^j) (nd1 : ¬ q ∣ 75*13^j*p^b) (nd2 : ¬ r ∣ 75*13^j*p^b*q^a)
    (nd3 : ¬ t ∣ 75*13^j*p^b*q^a*r^c)
    (hn : 75*13^j*p^b*q^a*r^c*t^f < NB)
    (hd1 : 124*sigmaPE 13 j*sigmaPE p b*sigmaPE q a < 2*(75*13^j*p^b*q^a))
    (hd2 : 124*sigmaPE 13 j*sigmaPE p b*sigmaPE q a*sigmaPE r c < 2*(75*13^j*p^b*q^a*r^c))
    (haN : (75*13^j*p^b*q^a*r^c*t^f).Abundant) :
    p ∈ Ps ∧ q ≤ 64 ∧ 4*(4*r+104) ≤ 3*(75*13^j*p^b*q^a) ∧
      4*(4*t+104) ≤ 3*(75*13^j*p^b*q^a*r^c) := by
  have hS : ∑ i ∈ (75*13^j).divisors, i = 124*sigmaPE 13 j := by
    rw [sig_mul_pow (by decide) (by decide),show 75 = 3^1*5^2 by decide,
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  have hq0 : 19 ≤ q := by omega
  obtain ⟨hg0,hg1,hm⟩ := coefs (j := j) (b := b) (a := a) hp0 hq0
  have hm' := Nat.mul_le_mul_left 75 (Nat.pow_le_pow_right (by decide : 0 < 13) (show 3 ≤ j+b+a by omega))
  have h0 : 0 < 75*13^j*p^b*q^a*r^c*t^f := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp.pos _)) (pow_pos hq.pos _)) (pow_pos hr.pos _)) (pow_pos ht.pos _)
  have upper (x : ℕ) (hx : 17 ≤ x) (hxt : x ≤ t) : Tail (75*13^j*p^b*q^a*r^c) x 1 :=
    peel ht nd3 (by omega) hxt (by decide : 0 ≤ 3) (close_tail h0 haN (by omega))
  have first : p ≤ 39 := by
    have hy := peel hp nd0 (by omega : 9 ≤ p) le_rfl (by decide : 3 ≤ 3)
      (peel hq nd1 (by omega) (by omega) (by decide : 2 ≤ 3)
        (peel hr nd2 (by omega) (by omega) (by decide : 1 ≤ 3) (upper p hp0 (by omega))))
    have hx := tail_bound (d := 15*13^j) hy (by rw [hS]; exact hg0)
    by_contra! hh
    have hl := Nat.mul_le_mul_left (15*13^j) hh
    omega
  have hpP : p ∈ Ps := (show ∀ p ∈ Finset.Icc 17 39, Nat.Prime p → p ∈ Ps by decide +kernel)
    p (Finset.mem_Icc.mpr ⟨hp0,first⟩) hp
  have second : q ≤ 64 := by
    have hy := peel hq nd1 (by omega : 9 ≤ q) le_rfl (by decide : 2 ≤ 3)
      (peel hr nd2 (by omega) (by omega) (by decide : 1 ≤ 3) (upper q (by omega) (by omega)))
    have hx := tail_bound (d := 7*(13^j*p^b)) hy (by rw [sig_mul_pow hp nd0,hS]; exact hg1)
    rw [mul_assoc 75] at hx
    by_contra! hh
    have hl := Nat.mul_le_mul_left (7*(13^j*p^b)) hh
    omega
  have hqQ : q ∈ Qs := (show ∀ q ∈ Finset.Icc 19 64, Nat.Prime q → q ∈ Qs by decide +kernel)
    q (Finset.mem_Icc.mpr ⟨hq0,second⟩) hq
  refine ⟨hpP,second,?_,?_⟩
  · by_cases hs : 75*13^j*p^b*q^a < 1000000000
    · have hsum : j+b+a ≤ 7 := by
        by_contra! hh
        have := Nat.mul_le_mul_left 75 (Nat.pow_le_pow_right (by decide : 0 < 13) hh)
        omega
      have hy := peel hr nd2 (by omega : 9 ≤ r) le_rfl (by decide : 1 ≤ 3) (upper r (by omega) (by omega))
      have hgap := first_gap hj hpP hb hqQ ha hsum hd1
      have := tail_bound (d := 24) hy (by rw [sig_mul_pow hq nd1,sig_mul_pow hp nd0,hS]; exact hgap)
      omega
    · by_contra! hh
      have h1 : 1000000 ≤ r := by omega
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_not_gt hs) (h1.trans (pow_ge_self hr.one_lt.le hc)))
        ((show 1000000 ≤ t by omega).trans (pow_ge_self ht.one_lt.le hf))
      exact hn.not_ge h2
  · by_cases hs : 75*13^j*p^b*q^a*r^c < 80000000000
    · have hsum : j+b+a+c ≤ 7 := by
        by_contra! hh
        have h4 : 75*13^5*17*19*21 ≤ 75*13^j*p^b*q^a*r^c := by
          have h5 := Nat.pow_le_pow_right (by decide : 0 < 13) (show 5 ≤ j+(b-1)+(a-1)+(c-1) by omega)
          have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h5)
            (by omega : 17 ≤ p)) (by omega : 19 ≤ q)) (by omega : 21 ≤ r)
          refine hx.trans ?_
          simp only [pow_add]
          calc
            _ = 75*13^j*(p*13^(b-1))*(q*13^(a-1))*(r*13^(c-1)) := by ring
            _ ≤ 75*13^j*(p*p^(b-1))*(q*q^(a-1))*(r*r^(c-1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
            _ = _ := by rw [← pow_succ',← pow_succ',← pow_succ',Nat.sub_add_cancel hb,
              Nat.sub_add_cancel ha,Nat.sub_add_cancel hc]
        omega
      have hgap := second_gap hj hpP hb hqQ ha hr.two_le hc hsum hd1 hd2
      have := tail_bound (d := 12) (upper t (by omega) le_rfl)
        (by rw [sig_mul_pow hr nd2,sig_mul_pow hq nd1,sig_mul_pow hp nd0,hS]; exact hgap)
      have := Nat.le_mul_of_pos_right (75*13^j*p^b*q^a) (pow_pos hr.pos c)
      omega
    · have := Nat.mul_le_mul (Nat.le_of_not_gt hs) (pow_ge_self ht.one_lt.le hf)
      unfold NB at hn
      omega

private theorem near0 : Good 2 2657525 15521328 39 NB :=
  (chkN_sound [] sk_nil 2 2657525 15521328 39 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 98328425 574697592 39 NB :=
  (chkN_sound [] sk_nil 2 98328425 574697592 39 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 2944825 17155152 43 NB :=
  (chkN_sound [] sk_nil 2 2944825 17155152 43 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 4950250825 28854965664 43 NB :=
  (chkN_sound [] sk_nil 2 4950250825 28854965664 43 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 3088475 17972064 45 NB :=
  (chkN_sound [] sk_nil 2 3088475 17972064 45 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 132804425 773207208 45 NB :=
  (chkN_sound [] sk_nil 2 132804425 773207208 45 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 3375775 19605888 49 NB :=
  (chkN_sound [] sk_nil 2 3375775 19605888 49 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 158661425 921885192 49 NB :=
  (chkN_sound [] sk_nil 2 158661425 921885192 49 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 3 71825 408456 19 NB :=
  (good_split (chkN_sound [(2, 2657525, 15521328, 39), (2, 98328425, 574697592, 39), (2, 2944825, 17155152, 43), (2, 4950250825, 28854965664, 43), (2, 3088475, 17972064, 45), (2, 132804425, 773207208, 45), (2, 3375775, 19605888, 49), (2, 158661425, 921885192, 49)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 sk_nil)))))))) 3 71825 408456 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 71825 408456 49 NB (by decide +kernel) rfl (by decide)))

private theorem near9 : Good 2 28083575 167194656 25 NB :=
  (chkN_sound [] sk_nil 2 28083575 167194656 25 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 3429859225 19944929172 55 NB :=
  (chkN_sound [] sk_nil 2 3429859225 19944929172 55 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 3 1221025 6966444 19 NB :=
  (chkN_sound [(2, 28083575, 167194656, 25), (2, 3429859225, 19944929172, 55)] (sk_cons near9 (sk_cons near10 sk_nil)) 3 1221025 6966444 19 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 3 352876225 2013710772 19 NB :=
  (chkN_sound [] sk_nil 3 352876225 2013710772 19 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 3 101981229025 581962821564 19 NB :=
  (chkN_sound [] sk_nil 3 101981229025 581962821564 19 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 3 12138425 69060312 19 NB :=
  (chkN_sound [] sk_nil 3 12138425 69060312 19 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 3 206353225 1177861988 19 NB :=
  (chkN_sound [] sk_nil 3 206353225 1177861988 19 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 3 157799525 897786288 19 NB :=
  (chkN_sound [] sk_nil 3 157799525 897786288 19 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 3 2682591925 15312243912 19 NB :=
  (chkN_sound [] sk_nil 3 2682591925 15312243912 19 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 3 2051393825 11671223976 19 NB :=
  (chkN_sound [] sk_nil 3 2051393825 11671223976 19 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 3 34873695025 199059208924 19 NB :=
  (chkN_sound [] sk_nil 3 34873695025 199059208924 19 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 3 6175 34720 21 NB :=
  (chkN_sound [] sk_nil 3 6175 34720 21 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 3 117325 661416 21 NB :=
  (chkN_sound [] sk_nil 3 117325 661416 21 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 3 2229175 12568640 21 NB :=
  (chkN_sound [] sk_nil 3 2229175 12568640 21 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 3 42354325 238805896 21 NB :=
  (chkN_sound [] sk_nil 3 42354325 238805896 21 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 3 1525225 8645652 21 NB :=
  (chkN_sound [] sk_nil 3 1525225 8645652 21 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 3 550606225 3121534212 21 NB :=
  (chkN_sound [] sk_nil 3 550606225 3121534212 21 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 3 1043575 5902400 21 NB :=
  (chkN_sound [] sk_nil 3 1043575 5902400 21 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 3 376730575 2136668800 21 NB :=
  (chkN_sound [] sk_nil 3 376730575 2136668800 21 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 3 7157880925 40597002320 21 NB :=
  (chkN_sound [] sk_nil 3 7157880925 40597002320 21 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 3 13566475 76733680 21 NB :=
  (chkN_sound [] sk_nil 3 13566475 76733680 21 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 3 257763025 1461776604 21 NB :=
  (chkN_sound [] sk_nil 3 257763025 1461776604 21 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 3 4897497475 27777592160 21 NB :=
  (chkN_sound [] sk_nil 3 4897497475 27777592160 21 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 3 3350919325 19003143096 21 NB :=
  (chkN_sound [] sk_nil 3 3350919325 19003143096 21 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 3 2292734275 12968026640 21 NB :=
  (chkN_sound [] sk_nil 3 2292734275 12968026640 21 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 3 29805545575 168584348800 21 NB :=
  (chkN_sound [] sk_nil 3 29805545575 168584348800 21 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 3 7475 41664 25 NB :=
  (chkN_sound [] sk_nil 3 7475 41664 25 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 3 171925 960008 25 NB :=
  (chkN_sound [] sk_nil 3 171925 960008 25 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 3 90948325 507885896 25 NB :=
  (chkN_sound [] sk_nil 3 90948325 507885896 25 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 3 97175 544608 25 NB :=
  (chkN_sound [] sk_nil 3 97175 544608 25 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 3 2235025 12548676 25 NB :=
  (chkN_sound [] sk_nil 3 2235025 12548676 25 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 3 1182328225 6638794212 25 NB :=
  (chkN_sound [] sk_nil 3 1182328225 6638794212 25 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 3 29055325 163201360 25 NB :=
  (chkN_sound [] sk_nil 3 29055325 163201360 25 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 3 15370266925 86340602320 25 NB :=
  (chkN_sound [] sk_nil 3 15370266925 86340602320 25 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 3 16422575 92080416 25 NB :=
  (chkN_sound [] sk_nil 3 16422575 92080416 25 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 3 377719225 2121686252 25 NB :=
  (chkN_sound [] sk_nil 3 377719225 2121686252 25 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 3 213493475 1197048384 25 NB :=
  (chkN_sound [] sk_nil 3 213493475 1197048384 25 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 3 4910349925 27581989848 25 NB :=
  (chkN_sound [] sk_nil 3 4910349925 27581989848 25 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 3 2775415175 15561631968 25 NB :=
  (chkN_sound [] sk_nil 3 2775415175 15561631968 25 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 3 229866325 1271691176 31 NB :=
  (chkN_sound [] sk_nil 3 229866325 1271691176 31 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 3 2988262225 16622820372 31 NB :=
  (chkN_sound [] sk_nil 3 2988262225 16622820372 31 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 3 38847408925 216187499920 31 NB :=
  (chkN_sound [] sk_nil 3 38847408925 216187499920 31 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 3 12025 65968 39 NB :=
  (chkN_sound [] sk_nil 3 12025 65968 39 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 3 444925 2442552 39 NB :=
  (chkN_sound [] sk_nil 3 444925 2442552 39 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 3 16462225 90376160 39 NB :=
  (chkN_sound [] sk_nil 3 16462225 90376160 39 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 3 609102325 3343919656 39 NB :=
  (chkN_sound [] sk_nil 3 609102325 3343919656 39 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 3 22536786025 123725029008 39 NB :=
  (chkN_sound [] sk_nil 3 22536786025 123725029008 39 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 3 156325 862296 39 NB :=
  (chkN_sound [] sk_nil 3 156325 862296 39 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 3 5784025 31927644 39 NB :=
  (chkN_sound [] sk_nil 3 5784025 31927644 39 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 3 7918330225 43709806932 39 NB :=
  (chkN_sound [] sk_nil 3 7918330225 43709806932 39 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 3 2032225 11214560 39 NB :=
  (chkN_sound [] sk_nil 3 2032225 11214560 39 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 3 2782116025 15363947200 39 NB :=
  (chkN_sound [] sk_nil 3 2782116025 15363947200 39 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 3 26418925 145793992 39 NB :=
  (chkN_sound [] sk_nil 3 26418925 145793992 39 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 3 977500225 5398214388 39 NB :=
  (chkN_sound [] sk_nil 3 977500225 5398214388 39 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 3 36167508325 199737769040 39 NB :=
  (chkN_sound [] sk_nil 3 36167508325 199737769040 39 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 3 343446025 1895326608 39 NB :=
  (chkN_sound [] sk_nil 3 343446025 1895326608 39 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 3 12707502925 70176961512 39 NB :=
  (chkN_sound [] sk_nil 3 12707502925 70176961512 39 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 3 4464798325 24639250616 39 NB :=
  (chkN_sound [] sk_nil 3 4464798325 24639250616 39 NB (by decide +kernel) rfl (by decide))

private lemma v_17_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^2*17^b)*9177 < 10^21) :
    Good 3 (25*13^2*17^b) (124 * sigmaPE 13 2 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 10 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact near8
  · exact near11
  · exact good_of_okB (by decide +kernel)
  · exact near12
  · exact good_of_okB (by decide +kernel)
  · exact near13
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^3*17^b)*9177 < 10^21) :
    Good 3 (25*13^3*17^b) (124 * sigmaPE 13 3 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^4*17^b)*9177 < 10^21) :
    Good 3 (25*13^4*17^b) (124 * sigmaPE 13 4 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact near14
  · exact near15
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^5*17^b)*9177 < 10^21) :
    Good 3 (25*13^5*17^b) (124 * sigmaPE 13 5 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact near16
  · exact near17
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^6*17^b)*9177 < 10^21) :
    Good 3 (25*13^6*17^b) (124 * sigmaPE 13 6 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact near18
  · exact near19
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^7*17^b)*9177 < 10^21) :
    Good 3 (25*13^7*17^b) (124 * sigmaPE 13 7 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^8*17^b)*9177 < 10^21) :
    Good 3 (25*13^8*17^b) (124 * sigmaPE 13 8 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^9*17^b)*9177 < 10^21) :
    Good 3 (25*13^9*17^b) (124 * sigmaPE 13 9 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^10*17^b)*9177 < 10^21) :
    Good 3 (25*13^10*17^b) (124 * sigmaPE 13 10 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^11*17^b)*9177 < 10^21) :
    Good 3 (25*13^11*17^b) (124 * sigmaPE 13 11 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_12 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^12*17^b)*9177 < 10^21) :
    Good 3 (25*13^12*17^b) (124 * sigmaPE 13 12 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_19_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^1*19^b)*12075 < 10^21) :
    Good 3 (25*13^1*19^b) (124 * sigmaPE 13 1 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 10 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near20
  · exact near21
  · exact near22
  · exact near23
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_19_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^2*19^b)*12075 < 10^21) :
    Good 3 (25*13^2*19^b) (124 * sigmaPE 13 2 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 10 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact near24
  · exact good_of_okB (by decide +kernel)
  · exact near25
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_19_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^3*19^b)*12075 < 10^21) :
    Good 3 (25*13^3*19^b) (124 * sigmaPE 13 3 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near26
  · exact good_of_okB (by decide +kernel)
  · exact near27
  · exact near28
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_19_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^4*19^b)*12075 < 10^21) :
    Good 3 (25*13^4*19^b) (124 * sigmaPE 13 4 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near29
  · exact near30
  · exact near31
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_19_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^5*19^b)*12075 < 10^21) :
    Good 3 (25*13^5*19^b) (124 * sigmaPE 13 5 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact near32
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_19_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^6*19^b)*12075 < 10^21) :
    Good 3 (25*13^6*19^b) (124 * sigmaPE 13 6 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near33
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_19_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^7*19^b)*12075 < 10^21) :
    Good 3 (25*13^7*19^b) (124 * sigmaPE 13 7 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near34
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_19_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^8*19^b)*12075 < 10^21) :
    Good 3 (25*13^8*19^b) (124 * sigmaPE 13 8 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_19_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^9*19^b)*12075 < 10^21) :
    Good 3 (25*13^9*19^b) (124 * sigmaPE 13 9 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_19_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^10*19^b)*12075 < 10^21) :
    Good 3 (25*13^10*19^b) (124 * sigmaPE 13 10 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_19_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^11*19^b)*12075 < 10^21) :
    Good 3 (25*13^11*19^b) (124 * sigmaPE 13 11 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_19_12 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^12*19^b)*12075 < 10^21) :
    Good 3 (25*13^12*19^b) (124 * sigmaPE 13 12 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_23_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^1*23^b)*19575 < 10^21) :
    Good 3 (25*13^1*23^b) (124 * sigmaPE 13 1 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 10 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact near35
  · exact near36
  · exact good_of_okB (by decide +kernel)
  · exact near37
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_23_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^2*23^b)*19575 < 10^21) :
    Good 3 (25*13^2*23^b) (124 * sigmaPE 13 2 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact near38
  · exact near39
  · exact good_of_okB (by decide +kernel)
  · exact near40
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_23_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^3*23^b)*19575 < 10^21) :
    Good 3 (25*13^3*23^b) (124 * sigmaPE 13 3 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact near41
  · exact good_of_okB (by decide +kernel)
  · exact near42
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_23_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^4*23^b)*19575 < 10^21) :
    Good 3 (25*13^4*23^b) (124 * sigmaPE 13 4 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact near43
  · exact near44
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_23_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^5*23^b)*19575 < 10^21) :
    Good 3 (25*13^5*23^b) (124 * sigmaPE 13 5 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact near45
  · exact near46
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_23_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^6*23^b)*19575 < 10^21) :
    Good 3 (25*13^6*23^b) (124 * sigmaPE 13 6 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact near47
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_23_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^7*23^b)*19575 < 10^21) :
    Good 3 (25*13^7*23^b) (124 * sigmaPE 13 7 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_23_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^8*23^b)*19575 < 10^21) :
    Good 3 (25*13^8*23^b) (124 * sigmaPE 13 8 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_23_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^9*23^b)*19575 < 10^21) :
    Good 3 (25*13^9*23^b) (124 * sigmaPE 13 9 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_23_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^10*23^b)*19575 < 10^21) :
    Good 3 (25*13^10*23^b) (124 * sigmaPE 13 10 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_23_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^11*23^b)*19575 < 10^21) :
    Good 3 (25*13^11*23^b) (124 * sigmaPE 13 11 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_23_12 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^12*23^b)*19575 < 10^21) :
    Good 3 (25*13^12*23^b) (124 * sigmaPE 13 12 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_29_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^1*29^b)*35805 < 10^21) :
    Good 3 (25*13^1*29^b) (124 * sigmaPE 13 1 * sigmaPE 29 b) 31 NB := by
  have hu : b ≤ 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 29) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact near48
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_29_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^2*29^b)*35805 < 10^21) :
    Good 3 (25*13^2*29^b) (124 * sigmaPE 13 2 * sigmaPE 29 b) 31 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 29) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact near49
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_29_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^3*29^b)*35805 < 10^21) :
    Good 3 (25*13^3*29^b) (124 * sigmaPE 13 3 * sigmaPE 29 b) 31 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 29) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact near50
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_29_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^4*29^b)*35805 < 10^21) :
    Good 3 (25*13^4*29^b) (124 * sigmaPE 13 4 * sigmaPE 29 b) 31 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 29) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_29_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^5*29^b)*35805 < 10^21) :
    Good 3 (25*13^5*29^b) (124 * sigmaPE 13 5 * sigmaPE 29 b) 31 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 29) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_29_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^6*29^b)*35805 < 10^21) :
    Good 3 (25*13^6*29^b) (124 * sigmaPE 13 6 * sigmaPE 29 b) 31 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 29) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_29_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^7*29^b)*35805 < 10^21) :
    Good 3 (25*13^7*29^b) (124 * sigmaPE 13 7 * sigmaPE 29 b) 31 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 29) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_29_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^8*29^b)*35805 < 10^21) :
    Good 3 (25*13^8*29^b) (124 * sigmaPE 13 8 * sigmaPE 29 b) 31 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 29) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_29_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^9*29^b)*35805 < 10^21) :
    Good 3 (25*13^9*29^b) (124 * sigmaPE 13 9 * sigmaPE 29 b) 31 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 29) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_29_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^10*29^b)*35805 < 10^21) :
    Good 3 (25*13^10*29^b) (124 * sigmaPE 13 10 * sigmaPE 29 b) 31 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 29) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_29_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^11*29^b)*35805 < 10^21) :
    Good 3 (25*13^11*29^b) (124 * sigmaPE 13 11 * sigmaPE 29 b) 31 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 29) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_31_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^1*31^b)*42735 < 10^21) :
    Good 3 (25*13^1*31^b) (124 * sigmaPE 13 1 * sigmaPE 31 b) 33 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 31) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_31_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^2*31^b)*42735 < 10^21) :
    Good 3 (25*13^2*31^b) (124 * sigmaPE 13 2 * sigmaPE 31 b) 33 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 31) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_31_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^3*31^b)*42735 < 10^21) :
    Good 3 (25*13^3*31^b) (124 * sigmaPE 13 3 * sigmaPE 31 b) 33 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 31) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_31_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^4*31^b)*42735 < 10^21) :
    Good 3 (25*13^4*31^b) (124 * sigmaPE 13 4 * sigmaPE 31 b) 33 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 31) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_31_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^5*31^b)*42735 < 10^21) :
    Good 3 (25*13^5*31^b) (124 * sigmaPE 13 5 * sigmaPE 31 b) 33 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 31) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_31_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^6*31^b)*42735 < 10^21) :
    Good 3 (25*13^6*31^b) (124 * sigmaPE 13 6 * sigmaPE 31 b) 33 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 31) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_31_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^7*31^b)*42735 < 10^21) :
    Good 3 (25*13^7*31^b) (124 * sigmaPE 13 7 * sigmaPE 31 b) 33 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 31) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_31_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^8*31^b)*42735 < 10^21) :
    Good 3 (25*13^8*31^b) (124 * sigmaPE 13 8 * sigmaPE 31 b) 33 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 31) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_31_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^9*31^b)*42735 < 10^21) :
    Good 3 (25*13^9*31^b) (124 * sigmaPE 13 9 * sigmaPE 31 b) 33 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 31) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_31_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^10*31^b)*42735 < 10^21) :
    Good 3 (25*13^10*31^b) (124 * sigmaPE 13 10 * sigmaPE 31 b) 33 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 31) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_31_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^11*31^b)*42735 < 10^21) :
    Good 3 (25*13^11*31^b) (124 * sigmaPE 13 11 * sigmaPE 31 b) 33 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 31) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_37_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^1*37^b)*68757 < 10^21) :
    Good 3 (25*13^1*37^b) (124 * sigmaPE 13 1 * sigmaPE 37 b) 39 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 37) hh
    omega
  interval_cases b
  · exact near51
  · exact near52
  · exact near53
  · exact near54
  · exact near55
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_37_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^2*37^b)*68757 < 10^21) :
    Good 3 (25*13^2*37^b) (124 * sigmaPE 13 2 * sigmaPE 37 b) 39 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 37) hh
    omega
  interval_cases b
  · exact near56
  · exact near57
  · exact good_of_okB (by decide +kernel)
  · exact near58
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_37_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^3*37^b)*68757 < 10^21) :
    Good 3 (25*13^3*37^b) (124 * sigmaPE 13 3 * sigmaPE 37 b) 39 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 37) hh
    omega
  interval_cases b
  · exact near59
  · exact good_of_okB (by decide +kernel)
  · exact near60
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_37_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^4*37^b)*68757 < 10^21) :
    Good 3 (25*13^4*37^b) (124 * sigmaPE 13 4 * sigmaPE 37 b) 39 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 37) hh
    omega
  interval_cases b
  · exact near61
  · exact near62
  · exact near63
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_37_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^5*37^b)*68757 < 10^21) :
    Good 3 (25*13^5*37^b) (124 * sigmaPE 13 5 * sigmaPE 37 b) 39 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 37) hh
    omega
  interval_cases b
  · exact near64
  · exact near65
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_37_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^6*37^b)*68757 < 10^21) :
    Good 3 (25*13^6*37^b) (124 * sigmaPE 13 6 * sigmaPE 37 b) 39 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 37) hh
    omega
  interval_cases b
  · exact near66
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_37_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^7*37^b)*68757 < 10^21) :
    Good 3 (25*13^7*37^b) (124 * sigmaPE 13 7 * sigmaPE 37 b) 39 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 37) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_37_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^8*37^b)*68757 < 10^21) :
    Good 3 (25*13^8*37^b) (124 * sigmaPE 13 8 * sigmaPE 37 b) 39 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 37) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_37_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^9*37^b)*68757 < 10^21) :
    Good 3 (25*13^9*37^b) (124 * sigmaPE 13 9 * sigmaPE 37 b) 39 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 37) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_37_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^10*37^b)*68757 < 10^21) :
    Good 3 (25*13^10*37^b) (124 * sigmaPE 13 10 * sigmaPE 37 b) 39 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 37) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_37_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(25*13^11*37^b)*68757 < 10^21) :
    Good 3 (25*13^11*37^b) (124 * sigmaPE 13 11 * sigmaPE 37 b) 39 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 37) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma verified {p j b : ℕ} (hj : 1 ≤ j) (hb : 1 ≤ b) (hpP : p ∈ Ps)
    (hpass : j = 1 → p ≠ 17) (hn : 3*(25*13^j*p^b)*((p+2)*(p+4)*(p+6)) < 10^21) :
    Good 3 (25*13^j*p^b) (124 * sigmaPE 13 j * sigmaPE p b) (p+2) NB := by
  simp only [Ps,List.mem_cons,List.not_mem_nil,or_false] at hpP
  rcases hpP with rfl | rfl | rfl | rfl | rfl | rfl
  · have hlow : 2 ≤ j := by omega
    have hu : j ≤ 12 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 13) hh) (pow_ge_self (q := 17) (by decide) hb)
      rw [mul_assoc 25] at hn
      omega
    interval_cases j
    · exact v_17_2 hb hn
    · exact v_17_3 hb hn
    · exact v_17_4 hb hn
    · exact v_17_5 hb hn
    · exact v_17_6 hb hn
    · exact v_17_7 hb hn
    · exact v_17_8 hb hn
    · exact v_17_9 hb hn
    · exact v_17_10 hb hn
    · exact v_17_11 hb hn
    · exact v_17_12 hb hn
  · have hlow : 1 ≤ j := by omega
    have hu : j ≤ 12 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 13) hh) (pow_ge_self (q := 19) (by decide) hb)
      rw [mul_assoc 25] at hn
      omega
    interval_cases j
    · exact v_19_1 hb hn
    · exact v_19_2 hb hn
    · exact v_19_3 hb hn
    · exact v_19_4 hb hn
    · exact v_19_5 hb hn
    · exact v_19_6 hb hn
    · exact v_19_7 hb hn
    · exact v_19_8 hb hn
    · exact v_19_9 hb hn
    · exact v_19_10 hb hn
    · exact v_19_11 hb hn
    · exact v_19_12 hb hn
  · have hlow : 1 ≤ j := by omega
    have hu : j ≤ 12 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 13) hh) (pow_ge_self (q := 23) (by decide) hb)
      rw [mul_assoc 25] at hn
      omega
    interval_cases j
    · exact v_23_1 hb hn
    · exact v_23_2 hb hn
    · exact v_23_3 hb hn
    · exact v_23_4 hb hn
    · exact v_23_5 hb hn
    · exact v_23_6 hb hn
    · exact v_23_7 hb hn
    · exact v_23_8 hb hn
    · exact v_23_9 hb hn
    · exact v_23_10 hb hn
    · exact v_23_11 hb hn
    · exact v_23_12 hb hn
  · have hlow : 1 ≤ j := by omega
    have hu : j ≤ 11 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 13) hh) (pow_ge_self (q := 29) (by decide) hb)
      rw [mul_assoc 25] at hn
      omega
    interval_cases j
    · exact v_29_1 hb hn
    · exact v_29_2 hb hn
    · exact v_29_3 hb hn
    · exact v_29_4 hb hn
    · exact v_29_5 hb hn
    · exact v_29_6 hb hn
    · exact v_29_7 hb hn
    · exact v_29_8 hb hn
    · exact v_29_9 hb hn
    · exact v_29_10 hb hn
    · exact v_29_11 hb hn
  · have hlow : 1 ≤ j := by omega
    have hu : j ≤ 11 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 13) hh) (pow_ge_self (q := 31) (by decide) hb)
      rw [mul_assoc 25] at hn
      omega
    interval_cases j
    · exact v_31_1 hb hn
    · exact v_31_2 hb hn
    · exact v_31_3 hb hn
    · exact v_31_4 hb hn
    · exact v_31_5 hb hn
    · exact v_31_6 hb hn
    · exact v_31_7 hb hn
    · exact v_31_8 hb hn
    · exact v_31_9 hb hn
    · exact v_31_10 hb hn
    · exact v_31_11 hb hn
  · have hlow : 1 ≤ j := by omega
    have hu : j ≤ 11 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 13) hh) (pow_ge_self (q := 37) (by decide) hb)
      rw [mul_assoc 25] at hn
      omega
    interval_cases j
    · exact v_37_1 hb hn
    · exact v_37_2 hb hn
    · exact v_37_3 hb hn
    · exact v_37_4 hb hn
    · exact v_37_5 hb hn
    · exact v_37_6 hb hn
    · exact v_37_7 hb hn
    · exact v_37_8 hb hn
    · exact v_37_9 hb hn
    · exact v_37_10 hb hn
    · exact v_37_11 hb hn

private lemma core_gen {j p b u0 S0 q1 e1 q2 e2 q3 e3 : ℕ}
    (hu0 : 5525 ≤ u0) (hS0 : ∑ d ∈ (3 * u0).divisors, d = S0)
    (hd975 : 975 ∣ 3 * u0) (hj : 1 ≤ j) (hp : p.Prime) (hp0 : 17 ≤ p) (hb : 1 ≤ b)
    (hpass : j = 1 → p ≠ 17) (hnp : ¬ p ∣ 75*13^j) (hnd : ¬ p ∣ 975)
    (heu : u0 = 25*13^j*p^b) (hes : S0 = 124 * sigmaPE 13 j * sigmaPE p b)
    (nd0 : ∀ q, q.Prime → p+2 ≤ q → ¬ q ∣ 3 * u0)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hlo : p+2 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hn : 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) < NB)
    (hW : (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).Weird)
    (hdef : ∀ d ∈ (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have nd2 : ¬ q2 ∣ 3 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 3 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hb1 : 5525 * 19 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans (by omega) g1)
  have hb2 : 5525 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 5525 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hdvd1 : 3 * u0 ∣ 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3, by ring⟩
  have m0 : 3 * u0 ∈ (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors := by
    rw [show 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
      3 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 3 * (u0 * q1 ^ e1) ∈
      (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors := by
    rw [show 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
      3 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 3 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors := by
    rw [show 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
      3 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3) by ring]
    exact mem_prop_mul (by omega) hp3
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  have hP0 := propsum (N := 3 * u0) (by omega)
  have hP1 := propsum (N := 3 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 3 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by omega
  have finish : ∀ T ⊆ (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 -
        2 * (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) → False := by
    intro T hT hs
    exact hW.2 (pseudoperfect_of_complement (by omega) (by rw [hS3]; exact hAb) hT (by rw [hS3]; exact hs))
  have hq1N : q1 < NB := by
    have : q1 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
      calc q1 ≤ u0 * q1 ^ e1 := le_trans g1 (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have bds : p ∈ Ps ∧ q1 ≤ 64 ∧ 4*(4*q2+104) ≤ 3*(3*(u0*q1^e1)) ∧
      4*(4*q3+104) ≤ 3*(3*(u0*q1^e1*q2^e2)) := by
    subst u0 S0
    rw [← mul_assoc 3, ← mul_assoc 3] at nd3 hd2
    rw [← mul_assoc 3] at nd2 hd1
    have ha := hW.1
    rw [← mul_assoc 3, ← mul_assoc 3, ← mul_assoc 3] at hn ha
    rw [← mul_assoc 3 (25*13^j*p^b) (q1^e1), ← mul_assoc 3 (25*13^j*p^b*q1^e1) (q2^e2),
      ← mul_assoc 3 (25*13^j*p^b) (q1^e1)]
    have heq : 3 * (25 * 13 ^ j * p ^ b) = 75 * 13 ^ j * p ^ b := by ring
    rw [heq] at nd2 nd3 hn hd1 hd2 ha ⊢
    exact bounds hj hp hq1 hq2 hq3 hp0 hlo h12 h23 hb he1 he2 he3 hnp
      (by rw [← heq];exact nd0 q1 hq1 hlo) nd2 nd3 hn hd1 hd2 ha
  obtain ⟨hpP,h1,h2,h3⟩ := bds
  have hroot : Good 3 u0 S0 (p+2) NB := by
    subst u0 S0
    apply verified hj hb hpP hpass
    have hw := Nat.mul_le_mul_left (3*(25*13^j*p^b)) (Nat.mul_le_mul (Nat.mul_le_mul
      (le_trans hlo g1) (le_trans (by omega : p+4 ≤ q2) g2)) (le_trans (by omega : p+6 ≤ q3) g3))
    exact lt_of_le_of_lt hw (by simpa only [mul_assoc, NB] using hn)
  by_cases hDs : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 -
      2 * (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 -
      2 * (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) < 52
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans hd975 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hL1 := hd975
  have hL2 : 975 ∣ 3 * (u0*q1^e1) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hL1 _
  have hL3 : 975 ∣ 3 * (u0*q1^e1*q2^e2) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hL2 _
  have hcov0 : Cov (3*u0) := by
    have hp₁ : p ≤ 37 := by simp only [Ps,List.mem_cons,List.not_mem_nil,or_false] at hpP; omega
    rw [heu,show 3 * (25*13^j*p^b) = 75*p^b*13^j by ring]
    exact repeat_thirteen hp hp0 hp₁ hnd hpP hb j hj
  have lift {M q : ℕ} (hc : Cov M) (hd : 975 ∣ M) (hm : 975 ≤ M) (hq : Nat.Prime q)
      (hg : 9 ≤ q) (hnd : ¬ q ∣ M) (hu : 4 * (4*q+104) ≤ 3*M) (e : ℕ) : Cov (M*q^e) := by
    have := large_prop hd (by omega)
    exact cov_qlift hq hg hnd hd (by omega) hc hm (by omega) e
  have cov1 := lift hcov0 hL1 (by omega) hq1 (by omega) (nd0 q1 hq1 hlo) (by omega) e1
  rw [mul_assoc] at cov1
  have cov2 := lift cov1 hL2 (by omega) hq2 (by omega) nd2 h2 e2
  rw [mul_assoc] at cov2
  have cov3 := lift cov2 hL3 (by omega) hq3 (by omega) nd3 h3 e3
  rw [mul_assoc] at cov3
  obtain ⟨T, hT, hs⟩ := cov3 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 -
    2 * (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3))) (by omega) (by omega)
  exact finish T hT hs


private lemma nd_prefix {p : ℕ} (hp : p.Prime) (hp0 : 17 ≤ p) (j : ℕ) : ¬ p ∣ 75*13^j := by
  have hd : ¬ p ∣ 75 := by
    rw [show (75 : ℕ) = 3^1*5^2 by decide]
    exact no_prod hp (not_dvd_pow hp (by decide) (by omega)) (not_dvd_pow hp (by decide) (by omega))
  exact no_prod hp hd (not_dvd_pow hp (by decide) (by omega))

private lemma seed_sum {j p b : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ 75*13^j) :
    ∑ d ∈ (3 * (25*13^j*p^b)).divisors, d = 124 * sigmaPE 13 j * sigmaPE p b := by
  rw [show 3 * (25*13^j*p^b) = 75*13^j*p^b by ring,
    sig_mul_pow hp hnd, sig_mul_pow (by decide) (by decide), show 75 = 3^1*5^2 by decide,
    sig_mul_pow (by decide) (by decide),sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

end Eleven

open Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro hclose xs ys ⟨hxs,hys,hlen⟩ hsupp
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', ex⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', a⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', j⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he⟩
  rcases h5 with ⟨_, rfl, _, ha⟩
  rcases h13 with ⟨_, rfl, hj, _⟩
  have ex' : ex = 1 := (he rfl).symm
  have a' : a = 2 := (ha rfl).symm
  subst ex a
  change 1 ≤ j at hj
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p,b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp15, _, hp, _, hb, hlo, u1, hq1, o1, he1, h12, u2, hq2, o2, he2,
    h23, u3, hq3, o3, he3, _⟩
  have hp0 : 17 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num at hp
  have hpass : j = 1 → p ≠ 17 := by
    intro heq hp17
    subst j p
    apply hclose [(3,1),(5,2),(13,1),(17,b)] [(q1,e1),(q2,e2),(q3,e3)] _ hsupp hn hW hdef
    exact ⟨.cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
      (.cons ⟨(by decide : Nat.Prime 5),rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 13),rfl,le_rfl,fun _ => rfl⟩
          (.cons ⟨hp,rfl,hb,by simp⟩ .nil))),
      ⟨hlo,u1,hq1,o1,he1,h12,u2,hq2,o2,he2,h23,u3,hq3,o3,he3,trivial⟩,rfl⟩
  have hn_eq : n = 3 * (25*13^j*p^b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  have hl : 25*13*17 ≤ 25*13^j*p^b := Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (pow_ge_self (q := 13) (by decide) hj)) (hp0.trans (pow_ge_self hp.one_lt.le hb))
  have hd : 975 ∣ 3*(25*13^j*p^b) := by
    rw [← mul_assoc 3,← mul_assoc 3]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 75 (pow_dvd_pow 13 hj)) _
  have nd0 : ∀ q : ℕ, q.Prime → p+2 ≤ q → ¬ q ∣ 3*(25*13^j*p^b) := by
    intro q hq hbq
    rw [show 3*(25*13^j*p^b) = 75*13^j*p^b by ring]
    exact no_prod hq (nd_prefix hq (by omega) j) (not_dvd_pow hq hp (by omega))
  exact core_gen hl (seed_sum hp (nd_prefix hp hp0 j)) hd hj hp hp0 hb hpass (nd_prefix hp hp0 j)
    (nd_prefix hp hp0 1) rfl rfl nd0 hq1 hq2 hq3 hlo h12 h23 he1 he2 he3 hn hW hdef
