import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3

/-
Use both closures in the hypothesis. For the other cases the third
prime is 11, 13 or 17. Lift the central interval from 405p, first
bounding the fourth and fifth primes by deficiency and abundancy.
The one-five case has excess divisible by six. Otherwise p=17 and
we need only exclude the excess 2 by checking deficient prefixes.

Uses the interval and near-perfect search of S105 by @adammcarter, PR #242664.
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

private lemma repeat_prime {m p n : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) (hhi : p ≤ 18)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hd : n ∣ m) (hres : Res p n)
    (h3 : 3 ∣ m) (h6 : 13365 ≤ m * p) (hc : Cov (m * p)) :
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

private lemma small_six {n t : ℕ} (hd : 405 ∣ n) (hb : 405 < n) (ht : t < 108) (h6 : 6 ∣ t) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  have chk : (List.range 18).all (fun j => hit (subsetSumIvs baseL) (6*j)) = true := by decide +kernel
  obtain ⟨j,rfl⟩ := h6
  obtain ⟨T,hT,h⟩ := hit_ok (l := baseL) (by decide) (List.all_eq_true.mp chk j (List.mem_range.mpr (by omega)))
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
    (hM : 0 < M) (hcov : Cov M) (hbig : 2*q + 216 ≤ ∑ d ∈ M.properDivisors, d)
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
    (hM : 0 < M) (hcov : Cov M) (hlarge : 10000 ≤ M) (hbig : 2 * q + 216 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hd hM hcov hlarge hbig k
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
      have aux := Nat.mul_le_mul_right ((∑ d ∈ M.properDivisors, d) - 216) hq9
      rw [Nat.mul_sub, Nat.mul_sub] at aux
      have hx := Nat.mul_le_mul_left q (show 216 ≤ ∑ d ∈ M.properDivisors, d by omega)
      have hy := Nat.mul_le_mul_left q h1
      omega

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

private lemma root_cases {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) (h15 : p < 19) :
    Cov (5 * p * 3 ^ 4) ∧ Res p 405 := by
  have wh : ∀ i ∈ Finset.Ico 11 19, Nat.Prime i → i = 11 ∨ i = 13 ∨ i = 17 := by decide
  have h7 : 7 ≤ p := by omega
  have h79 : p ≤ 18 := by omega
  rcases wh p (Finset.mem_Ico.mpr ⟨h11,h15⟩) hp with rfl|rfl|rfl
  · exact root_test hp h7 (by omega) [1485, 891, 495, 405, 297, 165, 135, 99, 81, 55, 45, 33, 27, 15, 11, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 (by omega) [1755, 1053, 585, 405, 351, 195, 135, 117, 81, 65, 45, 39, 27, 15, 13, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 (by omega) [2295, 1377, 765, 459, 405, 255, 153, 135, 85, 81, 51, 45, 27, 17, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
private lemma initial {e a p b : ℕ} (hp : p.Prime) (h7 : 11 ≤ p) (h15 : p < 19)
    (he : 5 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Cov (3 ^ e * 5 ^ a * p ^ b) ∧ 13365 ≤ 3 ^ e * 5 ^ a * p ^ b ∧ 405 ∣ 3 ^ e * 5 ^ a * p ^ b := by
  have h79 : p ≤ 18 := by omega
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have n3p : ¬ 3 ∣ p := fun h => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq h3 hp).mp h)
  have n5p : ¬ 5 ∣ p := fun h => (by omega : 5 ≠ p) ((Nat.prime_dvd_prime_iff_eq h5 hp).mp h)
  have hp0 := hp.pos
  have he0 : 243 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide : 0 < 3) he
  have ha0 := pow_ge_self (q := 5) (by decide) ha
  have hb0 := pow_ge_self hp.pos hb
  have h81 : 81 ∣ 3 ^ e := pow_dvd_pow 3 (by omega : 4 ≤ e)
  have h405 : 405 ∣ 3 ^ e * 5 ^ a := Nat.mul_dvd_mul h81 (dvd_pow_self 5 (by omega : a ≠ 0))
  obtain ⟨hraw,hres⟩ := root_cases hp h7 h15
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

private lemma advance {M q a : ℕ} (hM : Cov M) (hm : 10000 ≤ M) (hd : 405 ∣ M)
    (hq : q.Prime) (h9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hbound : 18 * q + 1944 ≤ 7 * M) : Cov (M * q ^ a) := by
  have pos : 0 < M := by omega
  have hs := large_prop ((by decide : 135 ∣ 405).trans hd) pos
  exact cov_qlift hq h9 hnd hd pos hM hm (by omega) a

private lemma last_prime {M q a : ℕ} (hm : 10000 ≤ M) (hd : 405 ∣ M) (hq : q.Prime)
    (hnd : ¬ q ∣ M) (hq9 : 9 ≤ q) (h6 : 6 ∣ ∑ d ∈ M.divisors, d) (hdef : M.Deficient)
    (hab : (M * q ^ a).Abundant) : 2 * q + 216 ≤ ∑ d ∈ M.properDivisors, d := by
  let S := ∑ d ∈ M.divisors, d
  have hsum := propsum (by omega : 0 < M)
  unfold Nat.Deficient at hdef
  have hgap : S + 6 ≤ 2 * M := by
    have h3 : 3 ∣ M := (by decide : 3 ∣ 405).trans hd
    have h6' : 6 ∣ 2 * M := Nat.mul_dvd_mul_left 2 h3
    unfold S
    omega
  have pos : 0 < q ^ a := pow_pos hq.pos _
  have hsum' := propsum (Nat.mul_pos (by omega : 0 < M) pos)
  rw [sig_mul_pow hq hnd] at hsum'
  unfold Nat.Abundant at hab
  have hab' : 2 * M * q ^ a < S * sigmaPE q a := by
    unfold S
    rw [mul_assoc]
    omega
  have hs : 2 * M * (q - 1) < S * q := by
    exact Nat.lt_of_mul_lt_mul_right (calc 2 * M * (q - 1) * q ^ a = 2 * M * q ^ a * (q - 1) := by ring
      _ < S * sigmaPE q a * (q - 1) := Nat.mul_lt_mul_of_pos_right hab' (by have := hq.two_le; omega)
      _ = S * (sigmaPE q a * (q - 1)) := by ring
      _ ≤ S * (q * q ^ a) := Nat.mul_le_mul_left _ (sigmaPE_mul_sub_lt hq.pos a).le
      _ = S * q * q ^ a := by ring)
  have hu := Nat.mul_le_mul_right q hgap
  rw [Nat.add_mul] at hu
  rw [Nat.mul_sub, Nat.mul_one] at hs
  have hu' : 7 * M < 4 * S := by
    by_contra! hsmall
    have ha' := Nat.mul_le_mul_right q hsmall
    have hq' := Nat.mul_le_mul_left M hq9
    rw [Nat.mul_assoc, Nat.mul_assoc] at ha'
    rw [Nat.mul_assoc] at hs
    omega
  change (∑ d ∈ M.properDivisors, d) + M = S at hsum
  omega

private lemma five_once {n p : ℕ} (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hbig : 80000 < n) (h3 : 3 ^ 5 ∣ n) (hp : p.Prime) (hpd : p ∣ n)
    (h11 : 11 ≤ p) (h14 : p < 15) (h25 : 25 ∣ n) : False := by
  have hall : ∀ i ∈ Finset.Ico 11 15, Nat.Prime i → i = 11 ∨ i = 13 := by decide
  have h := hall p (Finset.mem_Ico.mpr ⟨h11,h14⟩) hp
  have hc : Nat.Coprime (3 ^ 5 * 5 ^ 2) p := by rcases h with rfl|rfl <;> decide
  have hd : 3 ^ 5 * 5 ^ 2 * p ∣ n := hc.mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime (3 ^ 5) (5 ^ 2)).mul_dvd_of_dvd_of_dvd h3 h25) hpd
  have hs := hdef _ (Nat.mem_properDivisors.mpr ⟨hd,by omega⟩)
  have ht := propsum (by omega : 0 < 3 ^ 5 * 5 ^ 2 * p)
  rw [show 3 ^ 5 * 5 ^ 2 * p = 3 ^ 5 * 5 ^ 2 * p ^ 1 by ring,
    sig_mul_pow hp (by rcases h with rfl|rfl <;> decide), sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide), pow_one] at ht
  change (∑ d ∈ (3 ^ 5 * 5 ^ 2 * p).properDivisors, d) + 3 ^ 5 * 5 ^ 2 * p =
    364 * 31 * (1 + p ^ 1) at ht
  rw [pow_one] at ht
  unfold Nat.Deficient at hs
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

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma small_even {p n t : ℕ} (hp : p = 17)
    (hd : 2025 * p ∣ n) (hb : 2025 * p < n) (ht : t < 108) (h2 : 2 ∣ t) (ht2 : t ≠ 2) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  let L := [81,75,45,27,25,15,9,5,3,1,p]
  subst p
  have hdiv : ∀ d ∈ L, d ∣ 2025 * 17 := by unfold L; decide
  have nd : nodupBool L = true := by unfold L; decide
  have chk : ∀ j ∈ Finset.range 54, 2*j ≠ 2 → hit (subsetSumIvs L) (2*j) = true := by
    unfold L; decide +kernel
  obtain ⟨j,rfl⟩ := h2
  obtain ⟨T,hT,h'⟩ := hit_ok (l := L) nd (chk j (Finset.mem_range.mpr (by omega)) ht2)
  refine ⟨T, ?_, h'⟩
  intro d h''
  have hd' := hdiv d (List.mem_toFinset.mp (hT h''))
  exact Nat.mem_properDivisors.mpr ⟨hd'.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd') hb⟩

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

private def Ds : List ℕ := [2]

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
  omega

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
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0)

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

-- If the remaining exponents are all one, reduction mod 3 forces
-- every remaining prime to be 1 mod 3, since the target excess is two.
private lemma sol_extra (q : ℕ) (hq : 11 ≤ q) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), q ≤ lo →
    Sol 2 u s lo ys → (s * 2 ^ ys.length) % 3 = 2 ∨ 243 * u * q ^ (ys.length + 1) < NB
  | [], _, _, _, _, h => by
    left
    rw [List.length_nil, pow_zero, mul_one, h.1]
    omega
  | (p,e) :: ys, u, s, lo, hqlo, h => by
    obtain ⟨hlo,hp,he,_,ht⟩ := h
    have hqp : q ≤ p := le_trans hqlo hlo
    rw [List.length_cons]
    by_cases he1 : e = 1
    · subst e
      rcases sol_extra q hq ys _ _ _ (by omega) ht with heq|hlt
      · left
        rw [show sigmaPE p 1 = 1 + p by simp [sigmaPE],mul_right_comm] at heq
        have hne : p % 3 ≠ 0 := by
          intro h0
          exact (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0))
        have hr : p % 3 = 1 := by
          by_contra! h1
          have hb : (1 + p) % 3 = 0 := by omega
          rw [Nat.mul_mod, hb, mul_zero] at heq
          contradiction
        rw [pow_succ, ← mul_assoc, Nat.mul_mod]
        rw [Nat.mul_mod, show (1+p) % 3 = 2 by omega] at heq
        exact heq
      · right
        rw [pow_one] at hlt
        calc 243 * u * q ^ (ys.length + 1 + 1) = 243 * (u * q) * q ^ (ys.length + 1) := by ring
          _ ≤ 243 * (u * p) * q ^ (ys.length + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqp))
          _ < NB := hlt
    · right
      obtain ⟨W,T,_,hsz,hpow,_,_,_⟩ := sol_total 2 ys _ _ _ ht
      have hp2 : q ^ 2 ≤ p ^ e := (Nat.pow_le_pow_left hqp 2).trans (Nat.pow_le_pow_right hp.pos (by omega))
      have hT : q ^ ys.length ≤ T := (Nat.pow_le_pow_left (by omega : q ≤ p + 2) _).trans hpow
      calc 243 * u * q ^ (ys.length + 1 + 1) = 243 * (u * q ^ 2 * q ^ ys.length) := by ring
        _ ≤ 243 * (u * p ^ e * T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2) hT)
        _ < NB := hsz

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (243 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (243 * u * q ^ k) NB &&
    (Nat.beq ((s * 2 ^ k) % 3) 2 || Nat.blt (243 * u * q ^ (k+1)) NB)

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
      have hD2 : D = 2 := by simpa [Ds] using hD
      subst D
      have hx := sol_extra q h11 _ _ _ _ le_rfl hsol
      rw [hlen] at hx
      simp only [condB, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq]
      exact ⟨hqh, ⟨c1, c2⟩, hx⟩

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

private theorem near0 : Good 2 36184989175 17585409968672 729 NB :=
  (good_split (chkN_sound [] sk_nil 2 36184989175 17585409968672 729 2729 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 36184989175 17585409968672 2729 4729 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 36184989175 17585409968672 4729 6729 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 36184989175 17585409968672 6729 8729 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36184989175 17585409968672 8729 NB (by decide +kernel) rfl (by decide))))))

private theorem near1 : Good 2 36483627325 17730344666216 735 NB :=
  (good_split (chkN_sound [] sk_nil 2 36483627325 17730344666216 735 2735 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 36483627325 17730344666216 2735 4735 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 36483627325 17730344666216 4735 6735 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 36483627325 17730344666216 6735 8735 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36483627325 17730344666216 8735 NB (by decide +kernel) rfl (by decide))))))

private theorem near2 : Good 2 37379541775 18165148758848 753 NB :=
  (good_split (chkN_sound [] sk_nil 2 37379541775 18165148758848 753 2753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 37379541775 18165148758848 2753 4753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 37379541775 18165148758848 4753 6753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 37379541775 18165148758848 6753 8753 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 37379541775 18165148758848 8753 NB (by decide +kernel) rfl (by decide))))))

private theorem near3 : Good 2 37678179925 18310083456392 759 NB :=
  (good_split (chkN_sound [] sk_nil 2 37678179925 18310083456392 759 2759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 37678179925 18310083456392 2759 4759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 37678179925 18310083456392 4759 6759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 37678179925 18310083456392 6759 8759 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 37678179925 18310083456392 8759 NB (by decide +kernel) rfl (by decide))))))

private theorem near4 : Good 2 39171370675 19034756944112 789 NB :=
  (good_split (chkN_sound [] sk_nil 2 39171370675 19034756944112 789 2789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39171370675 19034756944112 2789 4789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39171370675 19034756944112 4789 6789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39171370675 19034756944112 6789 8225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39171370675 19034756944112 8225 9313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39171370675 19034756944112 9313 NB (by decide +kernel) rfl (by decide)))))))

private theorem near5 : Good 2 40365923275 19614495734288 813 NB :=
  (good_split (chkN_sound [] sk_nil 2 40365923275 19614495734288 813 2813 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40365923275 19614495734288 2813 4813 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40365923275 19614495734288 4813 6381 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40365923275 19614495734288 6381 7539 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40365923275 19614495734288 7539 8651 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40365923275 19614495734288 8651 9751 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40365923275 19614495734288 9751 NB (by decide +kernel) rfl (by decide))))))))

private theorem near6 : Good 2 40963199575 19904365129376 825 NB :=
  (good_split (chkN_sound [] sk_nil 2 40963199575 19904365129376 825 2825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40963199575 19904365129376 2825 4825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40963199575 19904365129376 4825 6153 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40963199575 19904365129376 6153 7277 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40963199575 19904365129376 7277 8385 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40963199575 19904365129376 8385 9489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40963199575 19904365129376 9489 NB (by decide +kernel) rfl (by decide))))))))

private theorem near7 : Good 2 41859114025 20339169222008 843 NB :=
  (good_split (chkN_sound [] sk_nil 2 41859114025 20339169222008 843 2843 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41859114025 20339169222008 2843 4779 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41859114025 20339169222008 4779 5915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41859114025 20339169222008 5915 7027 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41859114025 20339169222008 7027 8151 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41859114025 20339169222008 8151 9273 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41859114025 20339169222008 9273 NB (by decide +kernel) rfl (by decide))))))))

private theorem near8 : Good 2 42456390325 20629038617096 855 NB :=
  (good_split (chkN_sound [] sk_nil 2 42456390325 20629038617096 855 2855 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42456390325 20629038617096 2855 4615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42456390325 20629038617096 4615 5733 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42456390325 20629038617096 5733 6845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42456390325 20629038617096 6845 7995 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 42456390325 20629038617096 7995 NB (by decide +kernel) rfl (by decide)))))))

private theorem near9 : Good 2 43650942925 21208777407272 879 NB :=
  (good_split (chkN_sound [] sk_nil 2 43650942925 21208777407272 879 2879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 43650942925 21208777407272 2879 4389 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 43650942925 21208777407272 4389 5505 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 43650942925 21208777407272 5505 6593 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 43650942925 21208777407272 6593 NB (by decide +kernel) rfl (by decide))))))

private theorem near10 : Good 2 44845495525 21788516197448 903 NB :=
  (good_split (chkN_sound [] sk_nil 2 44845495525 21788516197448 903 2903 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 44845495525 21788516197448 2903 4275 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 44845495525 21788516197448 4275 5483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 44845495525 21788516197448 5483 6619 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 44845495525 21788516197448 6619 NB (by decide +kernel) rfl (by decide))))))

private theorem near11 : Good 2 45144133675 21933450894992 909 NB :=
  (good_split (chkN_sound [] sk_nil 2 45144133675 21933450894992 909 2909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 45144133675 21933450894992 2909 4201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 45144133675 21933450894992 4201 5313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 45144133675 21933450894992 5313 6413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 45144133675 21933450894992 6413 NB (by decide +kernel) rfl (by decide))))))

private theorem near12 : Good 2 45442771825 22078385592536 915 NB :=
  (good_split (chkN_sound [] sk_nil 2 45442771825 22078385592536 915 2915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 45442771825 22078385592536 2915 4195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 45442771825 22078385592536 4195 5355 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 45442771825 22078385592536 5355 NB (by decide +kernel) rfl (by decide)))))

private theorem near13 : Good 2 46637324425 22658124382712 939 NB :=
  (good_split (chkN_sound [] sk_nil 2 46637324425 22658124382712 939 2939 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46637324425 22658124382712 2939 4075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46637324425 22658124382712 4075 5199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 46637324425 22658124382712 5199 NB (by decide +kernel) rfl (by decide)))))

private theorem near14 : Good 2 46935962575 22803059080256 945 NB :=
  (good_split (chkN_sound [] sk_nil 2 46935962575 22803059080256 945 2933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46935962575 22803059080256 2933 4093 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46935962575 22803059080256 4093 5235 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 46935962575 22803059080256 5235 NB (by decide +kernel) rfl (by decide)))))

private theorem near15 : Good 2 48130515175 23382797870432 969 NB :=
  (good_split (chkN_sound [] sk_nil 2 48130515175 23382797870432 969 2859 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 48130515175 23382797870432 2859 4029 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 48130515175 23382797870432 4029 5177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 48130515175 23382797870432 5177 NB (by decide +kernel) rfl (by decide)))))

private theorem near16 : Good 2 49325067775 23962536660608 993 NB :=
  (good_split (chkN_sound [] sk_nil 2 49325067775 23962536660608 993 2789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 49325067775 23962536660608 2789 3901 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 49325067775 23962536660608 3901 4995 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49325067775 23962536660608 4995 NB (by decide +kernel) rfl (by decide)))))

private theorem near17 : Good 2 49623705925 24107471358152 999 NB :=
  (good_split (chkN_sound [] sk_nil 2 49623705925 24107471358152 999 2771 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 49623705925 24107471358152 2771 3883 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 49623705925 24107471358152 3883 4983 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49623705925 24107471358152 4983 NB (by decide +kernel) rfl (by decide)))))

private theorem near18 : Good 2 49922344075 24252406055696 1005 NB :=
  (good_split (chkN_sound [] sk_nil 2 49922344075 24252406055696 1005 2765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 49922344075 24252406055696 2765 3885 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49922344075 24252406055696 3885 NB (by decide +kernel) rfl (by decide))))

private theorem near19 : Good 2 50818258525 24687210148328 1023 NB :=
  (good_split (chkN_sound [] sk_nil 2 50818258525 24687210148328 1023 2723 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 50818258525 24687210148328 2723 3835 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 50818258525 24687210148328 3835 NB (by decide +kernel) rfl (by decide))))

private theorem near20 : Good 2 51415534825 24977079543416 1035 NB :=
  (good_split (chkN_sound [] sk_nil 2 51415534825 24977079543416 1035 2733 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 51415534825 24977079543416 2733 3917 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 51415534825 24977079543416 3917 NB (by decide +kernel) rfl (by decide))))

private theorem near21 : Good 2 52311449275 25411883636048 1053 NB :=
  (good_split (chkN_sound [] sk_nil 2 52311449275 25411883636048 1053 2681 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 52311449275 25411883636048 2681 3793 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 52311449275 25411883636048 3793 NB (by decide +kernel) rfl (by decide))))

private theorem near22 : Good 2 52908725575 25701753031136 1065 NB :=
  (good_split (chkN_sound [] sk_nil 2 52908725575 25701753031136 1065 2673 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 52908725575 25701753031136 2673 3765 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 52908725575 25701753031136 3765 NB (by decide +kernel) rfl (by decide))))

private theorem near23 : Good 2 53804640025 26136557123768 1083 NB :=
  (good_split (chkN_sound [] sk_nil 2 53804640025 26136557123768 1083 2651 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 53804640025 26136557123768 2651 3787 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 53804640025 26136557123768 3787 NB (by decide +kernel) rfl (by decide))))

private theorem near24 : Good 2 54401916325 26426426518856 1095 NB :=
  (good_split (chkN_sound [] sk_nil 2 54401916325 26426426518856 1095 2627 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54401916325 26426426518856 2627 3727 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 54401916325 26426426518856 3727 NB (by decide +kernel) rfl (by decide))))

private theorem near25 : Good 2 55297830775 26861230611488 1113 NB :=
  (good_split (chkN_sound [] sk_nil 2 55297830775 26861230611488 1113 2633 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 55297830775 26861230611488 2633 3795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 55297830775 26861230611488 3795 NB (by decide +kernel) rfl (by decide))))

private theorem near26 : Good 2 55596468925 27006165309032 1119 NB :=
  (good_split (chkN_sound [] sk_nil 2 55596468925 27006165309032 1119 2603 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 55596468925 27006165309032 2603 3727 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 55596468925 27006165309032 3727 NB (by decide +kernel) rfl (by decide))))

private theorem near27 : Good 2 55895107075 27151100006576 1125 NB :=
  (good_split (chkN_sound [] sk_nil 2 55895107075 27151100006576 1125 2597 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 55895107075 27151100006576 2597 3709 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 55895107075 27151100006576 3709 NB (by decide +kernel) rfl (by decide))))

private theorem near28 : Good 2 57388297825 27875773494296 1155 NB :=
  (good_split (chkN_sound [] sk_nil 2 57388297825 27875773494296 1155 2583 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 57388297825 27875773494296 2583 3693 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 57388297825 27875773494296 3693 NB (by decide +kernel) rfl (by decide))))

private theorem near29 : Good 2 58284212275 28310577586928 1173 NB :=
  (good_split (chkN_sound [] sk_nil 2 58284212275 28310577586928 1173 2583 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 58284212275 28310577586928 2583 NB (by decide +kernel) rfl (by decide)))

private theorem near30 : Good 2 58582850425 28455512284472 1179 NB :=
  (good_split (chkN_sound [] sk_nil 2 58582850425 28455512284472 1179 2595 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 58582850425 28455512284472 2595 NB (by decide +kernel) rfl (by decide)))

private theorem near31 : Good 2 59777403025 29035251074648 1203 NB :=
  (good_split (chkN_sound [] sk_nil 2 59777403025 29035251074648 1203 2567 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 59777403025 29035251074648 2567 NB (by decide +kernel) rfl (by decide)))

private theorem near32 : Good 2 60076041175 29180185772192 1209 NB :=
  (good_split (chkN_sound [] sk_nil 2 60076041175 29180185772192 1209 2565 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 60076041175 29180185772192 2565 NB (by decide +kernel) rfl (by decide)))

private theorem near33 : Good 2 60374679325 29325120469736 1215 NB :=
  (good_split (chkN_sound [] sk_nil 2 60374679325 29325120469736 1215 2565 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 60374679325 29325120469736 2565 NB (by decide +kernel) rfl (by decide)))

private theorem near34 : Good 2 61270593775 29759924562368 1233 NB :=
  (good_split (chkN_sound [] sk_nil 2 61270593775 29759924562368 1233 2585 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 61270593775 29759924562368 2585 NB (by decide +kernel) rfl (by decide)))

private theorem near35 : Good 2 61569231925 29904859259912 1239 NB :=
  (good_split (chkN_sound [] sk_nil 2 61569231925 29904859259912 1239 2559 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 61569231925 29904859259912 2559 NB (by decide +kernel) rfl (by decide)))

private theorem near36 : Good 2 61867870075 30049793957456 1245 NB :=
  (good_split (chkN_sound [] sk_nil 2 61867870075 30049793957456 1245 2573 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 61867870075 30049793957456 2573 NB (by decide +kernel) rfl (by decide)))

private theorem near37 : Good 2 64555613425 31354206235352 1299 NB :=
  (good_split (chkN_sound [] sk_nil 2 64555613425 31354206235352 1299 2579 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 64555613425 31354206235352 2579 NB (by decide +kernel) rfl (by decide)))

private theorem near38 : Good 2 64854251575 31499140932896 1305 NB :=
  (good_split (chkN_sound [] sk_nil 2 64854251575 31499140932896 1305 2549 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 64854251575 31499140932896 2549 NB (by decide +kernel) rfl (by decide)))

private theorem near39 : Good 2 65750166025 31933945025528 1323 NB :=
  (good_split (chkN_sound [] sk_nil 2 65750166025 31933945025528 1323 2553 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 65750166025 31933945025528 2553 NB (by decide +kernel) rfl (by decide)))

private theorem near40 : Good 2 67541994925 32803553210792 1359 NB :=
  (good_split (chkN_sound [] sk_nil 2 67541994925 32803553210792 1359 2555 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 67541994925 32803553210792 2555 NB (by decide +kernel) rfl (by decide)))

private theorem near41 : Good 2 67840633075 32948487908336 1365 NB :=
  (good_split (chkN_sound [] sk_nil 2 67840633075 32948487908336 1365 2609 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 67840633075 32948487908336 2609 NB (by decide +kernel) rfl (by decide)))

private theorem near42 : Good 2 68736547525 33383292000968 1383 NB :=
  (good_split (chkN_sound [] sk_nil 2 68736547525 33383292000968 1383 2543 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 68736547525 33383292000968 2543 NB (by decide +kernel) rfl (by decide)))

private theorem near43 : Good 2 70229738275 34107965488688 1413 NB :=
  (good_split (chkN_sound [] sk_nil 2 70229738275 34107965488688 1413 2535 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 70229738275 34107965488688 2535 NB (by decide +kernel) rfl (by decide)))

private theorem near44 : Good 2 70827014575 34397834883776 1425 NB :=
  (good_split (chkN_sound [] sk_nil 2 70827014575 34397834883776 1425 2553 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 70827014575 34397834883776 2553 NB (by decide +kernel) rfl (by decide)))

private theorem near45 : Good 2 71722929025 34832638976408 1443 NB :=
  (good_split (chkN_sound [] sk_nil 2 71722929025 34832638976408 1443 2583 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 71722929025 34832638976408 2583 NB (by decide +kernel) rfl (by decide)))

private theorem near46 : Good 2 72021567175 34977573673952 1449 NB :=
  (good_split (chkN_sound [] sk_nil 2 72021567175 34977573673952 1449 2561 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 72021567175 34977573673952 2561 NB (by decide +kernel) rfl (by decide)))

private theorem near47 : Good 2 72320205325 35122508371496 1455 NB :=
  (good_split (chkN_sound [] sk_nil 2 72320205325 35122508371496 1455 2567 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 72320205325 35122508371496 2567 NB (by decide +kernel) rfl (by decide)))

private theorem near48 : Good 2 73216119775 35557312464128 1473 NB :=
  (good_split (chkN_sound [] sk_nil 2 73216119775 35557312464128 1473 2609 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 73216119775 35557312464128 2609 NB (by decide +kernel) rfl (by decide)))

private theorem near49 : Good 2 73813396075 35847181859216 1485 NB :=
  (good_split (chkN_sound [] sk_nil 2 73813396075 35847181859216 1485 2625 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 73813396075 35847181859216 2625 NB (by decide +kernel) rfl (by decide)))

private theorem near50 : Good 2 75007948675 36426920649392 1509 NB :=
  (good_split (chkN_sound [] sk_nil 2 75007948675 36426920649392 1509 2693 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 75007948675 36426920649392 2693 NB (by decide +kernel) rfl (by decide)))

private theorem near51 : Good 2 75306586825 36571855346936 1515 NB :=
  (good_split (chkN_sound [] sk_nil 2 75306586825 36571855346936 1515 2649 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 75306586825 36571855346936 2649 NB (by decide +kernel) rfl (by decide)))

private theorem near52 : Good 2 76202501275 37006659439568 1533 NB :=
  (good_split (chkN_sound [] sk_nil 2 76202501275 37006659439568 1533 2657 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 76202501275 37006659439568 2657 NB (by decide +kernel) rfl (by decide)))

private theorem near53 : Good 2 76501139425 37151594137112 1539 NB :=
  (chkN_sound [] sk_nil 2 76501139425 37151594137112 1539 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 76799777575 37296528834656 1545 NB :=
  (chkN_sound [] sk_nil 2 76799777575 37296528834656 1545 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 77994330175 37876267624832 1569 NB :=
  (chkN_sound [] sk_nil 2 77994330175 37876267624832 1569 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 79188882775 38456006415008 1593 NB :=
  (chkN_sound [] sk_nil 2 79188882775 38456006415008 1593 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 80682073525 39180679902728 1623 NB :=
  (chkN_sound [] sk_nil 2 80682073525 39180679902728 1623 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 80980711675 39325614600272 1629 NB :=
  (chkN_sound [] sk_nil 2 80980711675 39325614600272 1629 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 81279349825 39470549297816 1635 NB :=
  (chkN_sound [] sk_nil 2 81279349825 39470549297816 1635 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 82473902425 40050288087992 1659 NB :=
  (chkN_sound [] sk_nil 2 82473902425 40050288087992 1659 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 82772540575 40195222785536 1665 NB :=
  (chkN_sound [] sk_nil 2 82772540575 40195222785536 1665 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 83668455025 40630026878168 1683 NB :=
  (chkN_sound [] sk_nil 2 83668455025 40630026878168 1683 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 84265731325 40919896273256 1695 NB :=
  (chkN_sound [] sk_nil 2 84265731325 40919896273256 1695 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 85161645775 41354700365888 1713 NB :=
  (chkN_sound [] sk_nil 2 85161645775 41354700365888 1713 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 85460283925 41499635063432 1719 NB :=
  (chkN_sound [] sk_nil 2 85460283925 41499635063432 1719 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 85758922075 41644569760976 1725 NB :=
  (chkN_sound [] sk_nil 2 85758922075 41644569760976 1725 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 86654836525 42079373853608 1743 NB :=
  (chkN_sound [] sk_nil 2 86654836525 42079373853608 1743 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 86953474675 42224308551152 1749 NB :=
  (chkN_sound [] sk_nil 2 86953474675 42224308551152 1749 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 87252112825 42369243248696 1755 NB :=
  (chkN_sound [] sk_nil 2 87252112825 42369243248696 1755 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 88446665425 42948982038872 1779 NB :=
  (chkN_sound [] sk_nil 2 88446665425 42948982038872 1779 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 88745303575 43093916736416 1785 NB :=
  (chkN_sound [] sk_nil 2 88745303575 43093916736416 1785 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 92627599525 44978067804488 1863 NB :=
  (chkN_sound [] sk_nil 2 92627599525 44978067804488 1863 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 92926237675 45123002502032 1869 NB :=
  (chkN_sound [] sk_nil 2 92926237675 45123002502032 1869 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 93224875825 45267937199576 1875 NB :=
  (chkN_sound [] sk_nil 2 93224875825 45267937199576 1875 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 95613981025 46427414779928 1923 NB :=
  (chkN_sound [] sk_nil 2 95613981025 46427414779928 1923 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 95912619175 46572349477472 1929 NB :=
  (chkN_sound [] sk_nil 2 95912619175 46572349477472 1929 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 96211257325 46717284175016 1935 NB :=
  (chkN_sound [] sk_nil 2 96211257325 46717284175016 1935 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 97107171775 47152088267648 1953 NB :=
  (chkN_sound [] sk_nil 2 97107171775 47152088267648 1953 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 98899000675 48021696452912 1989 NB :=
  (chkN_sound [] sk_nil 2 98899000675 48021696452912 1989 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 105170401825 51065325101336 2115 NB :=
  (chkN_sound [] sk_nil 2 105170401825 51065325101336 2115 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 106066316275 51500129193968 2133 NB :=
  (chkN_sound [] sk_nil 2 106066316275 51500129193968 2133 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 3 49773025 24155782924 85 NB :=
  (good_split (chkN_sound [(2, 36184989175, 17585409968672, 729), (2, 36483627325, 17730344666216, 735), (2, 37379541775, 18165148758848, 753), (2, 37678179925, 18310083456392, 759), (2, 39171370675, 19034756944112, 789), (2, 40365923275, 19614495734288, 813), (2, 40963199575, 19904365129376, 825), (2, 41859114025, 20339169222008, 843), (2, 42456390325, 20629038617096, 855), (2, 43650942925, 21208777407272, 879)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 49773025 24155782924 85 879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 44845495525, 21788516197448, 903), (2, 45144133675, 21933450894992, 909), (2, 45442771825, 22078385592536, 915), (2, 46637324425, 22658124382712, 939), (2, 46935962575, 22803059080256, 945), (2, 48130515175, 23382797870432, 969), (2, 49325067775, 23962536660608, 993), (2, 49623705925, 24107471358152, 999), (2, 49922344075, 24252406055696, 1005), (2, 50818258525, 24687210148328, 1023)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 sk_nil)))))))))) 3 49773025 24155782924 879 1023 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 51415534825, 24977079543416, 1035), (2, 52311449275, 25411883636048, 1053), (2, 52908725575, 25701753031136, 1065), (2, 53804640025, 26136557123768, 1083), (2, 54401916325, 26426426518856, 1095), (2, 55297830775, 26861230611488, 1113), (2, 55596468925, 27006165309032, 1119), (2, 55895107075, 27151100006576, 1125), (2, 57388297825, 27875773494296, 1155), (2, 58284212275, 28310577586928, 1173)] (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 sk_nil)))))))))) 3 49773025 24155782924 1023 1173 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 58582850425, 28455512284472, 1179), (2, 59777403025, 29035251074648, 1203), (2, 60076041175, 29180185772192, 1209), (2, 60374679325, 29325120469736, 1215), (2, 61270593775, 29759924562368, 1233), (2, 61569231925, 29904859259912, 1239), (2, 61867870075, 30049793957456, 1245), (2, 64555613425, 31354206235352, 1299), (2, 64854251575, 31499140932896, 1305), (2, 65750166025, 31933945025528, 1323)] (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 sk_nil)))))))))) 3 49773025 24155782924 1173 1323 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 67541994925, 32803553210792, 1359), (2, 67840633075, 32948487908336, 1365), (2, 68736547525, 33383292000968, 1383), (2, 70229738275, 34107965488688, 1413), (2, 70827014575, 34397834883776, 1425), (2, 71722929025, 34832638976408, 1443), (2, 72021567175, 34977573673952, 1449), (2, 72320205325, 35122508371496, 1455), (2, 73216119775, 35557312464128, 1473), (2, 73813396075, 35847181859216, 1485)] (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 sk_nil)))))))))) 3 49773025 24155782924 1323 1485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 75007948675, 36426920649392, 1509), (2, 75306586825, 36571855346936, 1515), (2, 76202501275, 37006659439568, 1533), (2, 76501139425, 37151594137112, 1539), (2, 76799777575, 37296528834656, 1545), (2, 77994330175, 37876267624832, 1569), (2, 79188882775, 38456006415008, 1593), (2, 80682073525, 39180679902728, 1623), (2, 80980711675, 39325614600272, 1629), (2, 81279349825, 39470549297816, 1635)] (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 sk_nil)))))))))) 3 49773025 24155782924 1485 1635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 82473902425, 40050288087992, 1659), (2, 82772540575, 40195222785536, 1665), (2, 83668455025, 40630026878168, 1683), (2, 84265731325, 40919896273256, 1695), (2, 85161645775, 41354700365888, 1713), (2, 85460283925, 41499635063432, 1719), (2, 85758922075, 41644569760976, 1725), (2, 86654836525, 42079373853608, 1743), (2, 86953474675, 42224308551152, 1749), (2, 87252112825, 42369243248696, 1755)] (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 sk_nil)))))))))) 3 49773025 24155782924 1635 1755 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 88446665425, 42948982038872, 1779), (2, 88745303575, 43093916736416, 1785), (2, 92627599525, 44978067804488, 1863), (2, 92926237675, 45123002502032, 1869), (2, 93224875825, 45267937199576, 1875), (2, 95613981025, 46427414779928, 1923), (2, 95912619175, 46572349477472, 1929), (2, 96211257325, 46717284175016, 1935), (2, 97107171775, 47152088267648, 1953), (2, 98899000675, 48021696452912, 1989)] (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 sk_nil)))))))))) 3 49773025 24155782924 1755 1989 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 105170401825, 51065325101336, 2115), (2, 106066316275, 51500129193968, 2133)] (sk_cons near80 (sk_cons near81 sk_nil)) 3 49773025 24155782924 1989 NB (by decide +kernel) rfl (by decide))))))))))

private theorem near83 : Good 2 25810380475 12543727750736 453 NB :=
  (good_split (chkN_sound [] sk_nil 2 25810380475 12543727750736 453 2453 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25810380475 12543727750736 2453 4453 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25810380475 12543727750736 4453 6453 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25810380475 12543727750736 6453 8453 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25810380475 12543727750736 8453 10453 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25810380475 12543727750736 10453 12453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25810380475 12543727750736 12453 NB (by decide +kernel) rfl (by decide))))))))

private theorem near84 : Good 2 26153755825 12710237411144 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 26153755825 12710237411144 459 2459 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26153755825 12710237411144 2459 4459 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26153755825 12710237411144 4459 6459 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26153755825 12710237411144 6459 8459 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26153755825 12710237411144 8459 10459 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26153755825 12710237411144 10459 12459 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 26153755825 12710237411144 12459 NB (by decide +kernel) rfl (by decide))))))))

private theorem near85 : Good 2 26497131175 12876747071552 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 26497131175 12876747071552 465 2465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26497131175 12876747071552 2465 4465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26497131175 12876747071552 4465 6465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26497131175 12876747071552 6465 8465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26497131175 12876747071552 8465 10465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 26497131175 12876747071552 10465 NB (by decide +kernel) rfl (by decide)))))))

private theorem near86 : Good 2 27870632575 13542785713184 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 27870632575 13542785713184 489 2489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27870632575 13542785713184 2489 4489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27870632575 13542785713184 4489 6165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27870632575 13542785713184 6165 7265 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27870632575 13542785713184 7265 8377 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27870632575 13542785713184 8377 9453 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27870632575 13542785713184 9453 10565 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27870632575 13542785713184 10565 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near87 : Good 2 28214007925 13709295373592 495 NB :=
  (good_split (chkN_sound [] sk_nil 2 28214007925 13709295373592 495 2495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28214007925 13709295373592 2495 4495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28214007925 13709295373592 4495 5853 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28214007925 13709295373592 5853 6977 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28214007925 13709295373592 6977 8125 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28214007925 13709295373592 8125 9225 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28214007925 13709295373592 9225 NB (by decide +kernel) rfl (by decide))))))))

private theorem near88 : Good 2 29587509325 14375334015224 519 NB :=
  (good_split (chkN_sound [] sk_nil 2 29587509325 14375334015224 519 2519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29587509325 14375334015224 2519 4065 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29587509325 14375334015224 4065 5225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29587509325 14375334015224 5225 6361 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29587509325 14375334015224 6361 NB (by decide +kernel) rfl (by decide))))))

private theorem near89 : Good 2 29930884675 14541843675632 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 29930884675 14541843675632 525 2525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29930884675 14541843675632 2525 3903 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29930884675 14541843675632 3903 4995 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29930884675 14541843675632 4995 6071 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29930884675 14541843675632 6071 NB (by decide +kernel) rfl (by decide))))))

private theorem near90 : Good 2 30961010725 15041372656856 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 30961010725 15041372656856 543 2543 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30961010725 15041372656856 2543 3667 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30961010725 15041372656856 3667 4749 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30961010725 15041372656856 4749 NB (by decide +kernel) rfl (by decide)))))

private theorem near91 : Good 2 31304386075 15207882317264 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 31304386075 15207882317264 549 2535 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 31304386075 15207882317264 2535 3611 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 31304386075 15207882317264 3611 4699 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 31304386075 15207882317264 4699 NB (by decide +kernel) rfl (by decide)))))

private theorem near92 : Good 2 32677887475 15873920958896 573 NB :=
  (good_split (chkN_sound [] sk_nil 2 32677887475 15873920958896 573 2369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32677887475 15873920958896 2369 3493 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 32677887475 15873920958896 3493 NB (by decide +kernel) rfl (by decide))))

private theorem near93 : Good 2 33364638175 16206940279712 585 NB :=
  (good_split (chkN_sound [] sk_nil 2 33364638175 16206940279712 585 2321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33364638175 16206940279712 2321 3457 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33364638175 16206940279712 3457 NB (by decide +kernel) rfl (by decide))))

private theorem near94 : Good 2 34394764225 16706469260936 603 NB :=
  (good_split (chkN_sound [] sk_nil 2 34394764225 16706469260936 603 2243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 34394764225 16706469260936 2243 3339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 34394764225 16706469260936 3339 NB (by decide +kernel) rfl (by decide))))

private theorem near95 : Good 2 34738139575 16872978921344 609 NB :=
  (good_split (chkN_sound [] sk_nil 2 34738139575 16872978921344 609 2229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 34738139575 16872978921344 2229 3339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 34738139575 16872978921344 3339 NB (by decide +kernel) rfl (by decide))))

private theorem near96 : Good 2 35081514925 17039488581752 615 NB :=
  (good_split (chkN_sound [] sk_nil 2 35081514925 17039488581752 615 2195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35081514925 17039488581752 2195 3279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35081514925 17039488581752 3279 NB (by decide +kernel) rfl (by decide))))

private theorem near97 : Good 2 36111640975 17539017562976 633 NB :=
  (good_split (chkN_sound [] sk_nil 2 36111640975 17539017562976 633 2153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36111640975 17539017562976 2153 NB (by decide +kernel) rfl (by decide)))

private theorem near98 : Good 2 36798391675 17872036883792 645 NB :=
  (good_split (chkN_sound [] sk_nil 2 36798391675 17872036883792 645 2139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36798391675 17872036883792 2139 NB (by decide +kernel) rfl (by decide)))

private theorem near99 : Good 2 37828517725 18371565865016 663 NB :=
  (good_split (chkN_sound [] sk_nil 2 37828517725 18371565865016 663 2099 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 37828517725 18371565865016 2099 NB (by decide +kernel) rfl (by decide)))

private theorem near100 : Good 2 38171893075 18538075525424 669 NB :=
  (good_split (chkN_sound [] sk_nil 2 38171893075 18538075525424 669 2117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 38171893075 18538075525424 2117 NB (by decide +kernel) rfl (by decide)))

private theorem near101 : Good 2 38515268425 18704585185832 675 NB :=
  (good_split (chkN_sound [] sk_nil 2 38515268425 18704585185832 675 2075 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 38515268425 18704585185832 2075 NB (by decide +kernel) rfl (by decide)))

private theorem near102 : Good 2 39545394475 19204114167056 693 NB :=
  (good_split (chkN_sound [] sk_nil 2 39545394475 19204114167056 693 2069 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39545394475 19204114167056 2069 NB (by decide +kernel) rfl (by decide)))

private theorem near103 : Good 2 39888769825 19370623827464 699 NB :=
  (good_split (chkN_sound [] sk_nil 2 39888769825 19370623827464 699 2055 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39888769825 19370623827464 2055 NB (by decide +kernel) rfl (by decide)))

private theorem near104 : Good 2 40232145175 19537133487872 705 NB :=
  (good_split (chkN_sound [] sk_nil 2 40232145175 19537133487872 705 2117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40232145175 19537133487872 2117 NB (by decide +kernel) rfl (by decide)))

private theorem near105 : Good 2 41605646575 20203172129504 729 NB :=
  (good_split (chkN_sound [] sk_nil 2 41605646575 20203172129504 729 2033 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41605646575 20203172129504 2033 NB (by decide +kernel) rfl (by decide)))

private theorem near106 : Good 2 41949021925 20369681789912 735 NB :=
  (good_split (chkN_sound [] sk_nil 2 41949021925 20369681789912 735 2019 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41949021925 20369681789912 2019 NB (by decide +kernel) rfl (by decide)))

private theorem near107 : Good 2 42979147975 20869210771136 753 NB :=
  (good_split (chkN_sound [] sk_nil 2 42979147975 20869210771136 753 2045 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 42979147975 20869210771136 2045 NB (by decide +kernel) rfl (by decide)))

private theorem near108 : Good 2 43322523325 21035720431544 759 NB :=
  (good_split (chkN_sound [] sk_nil 2 43322523325 21035720431544 759 2015 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 43322523325 21035720431544 2015 NB (by decide +kernel) rfl (by decide)))

private theorem near109 : Good 2 45039400075 21868268733584 789 NB :=
  (good_split (chkN_sound [] sk_nil 2 45039400075 21868268733584 789 1997 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 45039400075 21868268733584 1997 NB (by decide +kernel) rfl (by decide)))

private theorem near110 : Good 2 46412901475 22534307375216 813 NB :=
  (chkN_sound [] sk_nil 2 46412901475 22534307375216 813 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 46756276825 22700817035624 819 NB :=
  (chkN_sound [] sk_nil 2 46756276825 22700817035624 819 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 47099652175 22867326696032 825 NB :=
  (chkN_sound [] sk_nil 2 47099652175 22867326696032 825 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 48129778225 23366855677256 843 NB :=
  (chkN_sound [] sk_nil 2 48129778225 23366855677256 843 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 48816528925 23699874998072 855 NB :=
  (chkN_sound [] sk_nil 2 48816528925 23699874998072 855 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 50190030325 24365913639704 879 NB :=
  (chkN_sound [] sk_nil 2 50190030325 24365913639704 879 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 51563531725 25031952281336 903 NB :=
  (chkN_sound [] sk_nil 2 51563531725 25031952281336 903 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 51906907075 25198461941744 909 NB :=
  (chkN_sound [] sk_nil 2 51906907075 25198461941744 909 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 52250282425 25364971602152 915 NB :=
  (chkN_sound [] sk_nil 2 52250282425 25364971602152 915 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 53623783825 26031010243784 939 NB :=
  (chkN_sound [] sk_nil 2 53623783825 26031010243784 939 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 53967159175 26197519904192 945 NB :=
  (chkN_sound [] sk_nil 2 53967159175 26197519904192 945 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 55340660575 26863558545824 969 NB :=
  (chkN_sound [] sk_nil 2 55340660575 26863558545824 969 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 56714161975 27529597187456 993 NB :=
  (chkN_sound [] sk_nil 2 56714161975 27529597187456 993 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 57057537325 27696106847864 999 NB :=
  (chkN_sound [] sk_nil 2 57057537325 27696106847864 999 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 57400912675 27862616508272 1005 NB :=
  (chkN_sound [] sk_nil 2 57400912675 27862616508272 1005 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 58431038725 28362145489496 1023 NB :=
  (chkN_sound [] sk_nil 2 58431038725 28362145489496 1023 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 60834666175 29527713112352 1065 NB :=
  (chkN_sound [] sk_nil 2 60834666175 29527713112352 1065 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 61864792225 30027242093576 1083 NB :=
  (chkN_sound [] sk_nil 2 61864792225 30027242093576 1083 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 63925044325 31026300056024 1119 NB :=
  (chkN_sound [] sk_nil 2 63925044325 31026300056024 1119 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 64268419675 31192809716432 1125 NB :=
  (chkN_sound [] sk_nil 2 64268419675 31192809716432 1125 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 65985296425 32025358018472 1155 NB :=
  (chkN_sound [] sk_nil 2 65985296425 32025358018472 1155 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 67015422475 32524886999696 1173 NB :=
  (chkN_sound [] sk_nil 2 67015422475 32524886999696 1173 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 67358797825 32691396660104 1179 NB :=
  (chkN_sound [] sk_nil 2 67358797825 32691396660104 1179 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 68732299225 33357435301736 1203 NB :=
  (chkN_sound [] sk_nil 2 68732299225 33357435301736 1203 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 69075674575 33523944962144 1209 NB :=
  (chkN_sound [] sk_nil 2 69075674575 33523944962144 1209 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 3 57229225 27751610068 91 NB :=
  (good_split (chkN_sound [(2, 25810380475, 12543727750736, 453), (2, 26153755825, 12710237411144, 459), (2, 26497131175, 12876747071552, 465), (2, 27870632575, 13542785713184, 489), (2, 28214007925, 13709295373592, 495), (2, 29587509325, 14375334015224, 519), (2, 29930884675, 14541843675632, 525), (2, 30961010725, 15041372656856, 543), (2, 31304386075, 15207882317264, 549), (2, 32677887475, 15873920958896, 573)] (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 sk_nil)))))))))) 3 57229225 27751610068 91 573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 33364638175, 16206940279712, 585), (2, 34394764225, 16706469260936, 603), (2, 34738139575, 16872978921344, 609), (2, 35081514925, 17039488581752, 615), (2, 36111640975, 17539017562976, 633), (2, 36798391675, 17872036883792, 645), (2, 37828517725, 18371565865016, 663), (2, 38171893075, 18538075525424, 669), (2, 38515268425, 18704585185832, 675), (2, 39545394475, 19204114167056, 693)] (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 sk_nil)))))))))) 3 57229225 27751610068 573 693 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 39888769825, 19370623827464, 699), (2, 40232145175, 19537133487872, 705), (2, 41605646575, 20203172129504, 729), (2, 41949021925, 20369681789912, 735), (2, 42979147975, 20869210771136, 753), (2, 43322523325, 21035720431544, 759), (2, 45039400075, 21868268733584, 789), (2, 46412901475, 22534307375216, 813), (2, 46756276825, 22700817035624, 819), (2, 47099652175, 22867326696032, 825)] (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 sk_nil)))))))))) 3 57229225 27751610068 693 825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 48129778225, 23366855677256, 843), (2, 48816528925, 23699874998072, 855), (2, 50190030325, 24365913639704, 879), (2, 51563531725, 25031952281336, 903), (2, 51906907075, 25198461941744, 909), (2, 52250282425, 25364971602152, 915), (2, 53623783825, 26031010243784, 939), (2, 53967159175, 26197519904192, 945), (2, 55340660575, 26863558545824, 969), (2, 56714161975, 27529597187456, 993)] (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 sk_nil)))))))))) 3 57229225 27751610068 825 993 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 57057537325, 27696106847864, 999), (2, 57400912675, 27862616508272, 1005), (2, 58431038725, 28362145489496, 1023), (2, 60834666175, 29527713112352, 1065), (2, 61864792225, 30027242093576, 1083)] (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 sk_nil))))) 3 57229225 27751610068 993 1087 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 63925044325, 31026300056024, 1119), (2, 64268419675, 31192809716432, 1125), (2, 65985296425, 32025358018472, 1155), (2, 67015422475, 32524886999696, 1173), (2, 67358797825, 32691396660104, 1179), (2, 68732299225, 33357435301736, 1203), (2, 69075674575, 33523944962144, 1209)] (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 sk_nil))))))) 3 57229225 27751610068 1087 1225 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 57229225 27751610068 1225 NB (by decide +kernel) rfl (by decide))))))))

private theorem near136 : Good 2 67784494825 32941774311992 313 NB :=
  (good_split (chkN_sound [] sk_nil 2 67784494825 32941774311992 313 2313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 67784494825 32941774311992 2313 4313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 67784494825 32941774311992 4313 6313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 67784494825 32941774311992 6313 NB (by decide +kernel) rfl (by decide)))))

private theorem near137 : Good 2 219358225 106599993136 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 219358225 106599993136 315 2315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 219358225 106599993136 2315 NB (by decide +kernel) rfl (by decide)))

private theorem near138 : Good 2 70425203425 34223011172168 319 NB :=
  (good_split (chkN_sound [] sk_nil 2 70425203425 34223011172168 319 2319 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 70425203425 34223011172168 2319 4319 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 70425203425 34223011172168 4319 6319 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 70425203425 34223011172168 6319 NB (by decide +kernel) rfl (by decide)))))

private theorem near139 : Good 2 73116371425 35528691342872 325 NB :=
  (good_split (chkN_sound [] sk_nil 2 73116371425 35528691342872 325 2325 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73116371425 35528691342872 2325 4325 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73116371425 35528691342872 4325 6193 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73116371425 35528691342872 6193 7299 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 73116371425 35528691342872 7299 NB (by decide +kernel) rfl (by decide))))))

private theorem near140 : Good 2 231973075 112710820768 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 231973075 112710820768 333 2333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 231973075 112710820768 2333 NB (by decide +kernel) rfl (by decide)))

private theorem near141 : Good 2 236178025 114747763312 339 NB :=
  (good_split (chkN_sound [] sk_nil 2 236178025 114747763312 339 2339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 236178025 114747763312 2339 NB (by decide +kernel) rfl (by decide)))

private theorem near142 : Good 2 84385637425 40995845130968 349 NB :=
  (good_split (chkN_sound [] sk_nil 2 84385637425 40995845130968 349 2349 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 84385637425 40995845130968 2349 3549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 84385637425 40995845130968 3549 4625 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 84385637425 40995845130968 4625 NB (by decide +kernel) rfl (by decide)))))

private theorem near143 : Good 2 87329102425 42423741854312 355 NB :=
  (good_split (chkN_sound [] sk_nil 2 87329102425 42423741854312 355 2343 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 87329102425 42423741854312 2343 3443 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 87329102425 42423741854312 3443 4555 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 87329102425 42423741854312 4555 NB (by decide +kernel) rfl (by decide)))))

private theorem near144 : Good 2 90323026825 43876081888184 361 NB :=
  (good_split (chkN_sound [] sk_nil 2 90323026825 43876081888184 361 2229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 90323026825 43876081888184 2229 3339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 90323026825 43876081888184 3339 NB (by decide +kernel) rfl (by decide))))

private theorem near145 : Good 2 252997825 122895533488 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 252997825 122895533488 363 2125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 252997825 122895533488 2125 NB (by decide +kernel) rfl (by decide)))

private theorem near146 : Good 2 257202775 124932476032 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 257202775 124932476032 369 2009 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 257202775 124932476032 2009 NB (by decide +kernel) rfl (by decide)))

private theorem near147 : Good 2 102803318425 49929875128952 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 102803318425 49929875128952 385 2001 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 102803318425 49929875128952 2001 NB (by decide +kernel) rfl (by decide)))

private theorem near148 : Good 2 106049539825 51504431715464 391 NB :=
  (good_split (chkN_sound [] sk_nil 2 106049539825 51504431715464 391 1953 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 106049539825 51504431715464 1953 NB (by decide +kernel) rfl (by decide)))

private theorem near149 : Good 2 274022575 133080246208 393 NB :=
  (good_split (chkN_sound [] sk_nil 2 274022575 133080246208 393 1729 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 274022575 133080246208 1729 2397 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 274022575 133080246208 2397 NB (by decide +kernel) rfl (by decide))))

private theorem near150 : Good 2 278227525 135117188752 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 278227525 135117188752 399 1695 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 278227525 135117188752 1695 2353 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 278227525 135117188752 2353 NB (by decide +kernel) rfl (by decide))))

private theorem near151 : Good 2 112693360825 54726874820072 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 112693360825 54726874820072 403 1899 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 112693360825 54726874820072 1899 NB (by decide +kernel) rfl (by decide)))

private theorem near152 : Good 2 116090960425 56374761338168 409 NB :=
  (good_split (chkN_sound [] sk_nil 2 116090960425 56374761338168 409 1917 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 116090960425 56374761338168 1917 NB (by decide +kernel) rfl (by decide)))

private theorem near153 : Good 2 123037537825 59743864305944 421 NB :=
  (good_split (chkN_sound [] sk_nil 2 123037537825 59743864305944 421 1839 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 123037537825 59743864305944 1839 NB (by decide +kernel) rfl (by decide)))

private theorem near154 : Good 2 295047325 143264958928 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 295047325 143264958928 423 1555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 295047325 143264958928 1555 2215 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 295047325 143264958928 2215 NB (by decide +kernel) rfl (by decide))))

private theorem near155 : Good 2 130185952825 63210740515832 433 NB :=
  (good_split (chkN_sound [] sk_nil 2 130185952825 63210740515832 433 1821 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 130185952825 63210740515832 1821 NB (by decide +kernel) rfl (by decide)))

private theorem near156 : Good 2 303457225 147338844016 435 NB :=
  (good_split (chkN_sound [] sk_nil 2 303457225 147338844016 435 1509 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 303457225 147338844016 1509 NB (by decide +kernel) rfl (by decide)))

private theorem near157 : Good 2 133835849425 64980843586568 439 NB :=
  (good_split (chkN_sound [] sk_nil 2 133835849425 64980843586568 439 1833 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 133835849425 64980843586568 1833 NB (by decide +kernel) rfl (by decide)))

private theorem near158 : Good 2 137536205425 66775389967832 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 137536205425 66775389967832 445 1773 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 137536205425 66775389967832 1773 NB (by decide +kernel) rfl (by decide)))

private theorem near159 : Good 2 316072075 153449671648 453 NB :=
  (good_split (chkN_sound [] sk_nil 2 316072075 153449671648 453 1483 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 316072075 153449671648 1483 NB (by decide +kernel) rfl (by decide)))

private theorem near160 : Good 2 320277025 155486614192 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 320277025 155486614192 459 1439 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 320277025 155486614192 1439 NB (by decide +kernel) rfl (by decide)))

private theorem near161 : Good 2 148940029825 72305688974792 463 NB :=
  (good_split (chkN_sound [] sk_nil 2 148940029825 72305688974792 463 1755 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 148940029825 72305688974792 1755 NB (by decide +kernel) rfl (by decide)))

private theorem near162 : Good 2 324481975 157523556736 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 324481975 157523556736 465 1445 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 324481975 157523556736 1445 NB (by decide +kernel) rfl (by decide)))

private theorem near163 : Good 2 152842223425 74198008598168 469 NB :=
  (good_split (chkN_sound [] sk_nil 2 152842223425 74198008598168 469 1755 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 152842223425 74198008598168 1755 NB (by decide +kernel) rfl (by decide)))

private theorem near164 : Good 2 156794876425 76114771532072 475 NB :=
  (chkN_sound [] sk_nil 2 156794876425 76114771532072 475 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 160797988825 78055977776504 481 NB :=
  (chkN_sound [] sk_nil 2 160797988825 78055977776504 481 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 341301775 165671326912 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 341301775 165671326912 489 1383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 341301775 165671326912 1383 NB (by decide +kernel) rfl (by decide)))

private theorem near167 : Good 2 168955591825 82011720196952 493 NB :=
  (chkN_sound [] sk_nil 2 168955591825 82011720196952 493 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 345506725 167708269456 495 NB :=
  (good_split (chkN_sound [] sk_nil 2 345506725 167708269456 495 1399 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 345506725 167708269456 1399 NB (by decide +kernel) rfl (by decide)))

private theorem near169 : Good 2 177315032425 86065235859512 505 NB :=
  (chkN_sound [] sk_nil 2 177315032425 86065235859512 505 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 181570441825 88128658656584 511 NB :=
  (chkN_sound [] sk_nil 2 181570441825 88128658656584 511 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 362326525 175856039632 519 NB :=
  (good_split (chkN_sound [] sk_nil 2 362326525 175856039632 519 1375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 362326525 175856039632 1375 NB (by decide +kernel) rfl (by decide)))

private theorem near172 : Good 2 190232638825 92328834182312 523 NB :=
  (chkN_sound [] sk_nil 2 190232638825 92328834182312 523 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 366531475 177892982176 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 366531475 177892982176 525 1333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 366531475 177892982176 1333 NB (by decide +kernel) rfl (by decide)))

private theorem near174 : Good 2 379146325 184003809808 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 379146325 184003809808 543 1323 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 379146325 184003809808 1323 NB (by decide +kernel) rfl (by decide)))

private theorem near175 : Good 2 383351275 186040752352 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 383351275 186040752352 549 1313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 383351275 186040752352 1313 NB (by decide +kernel) rfl (by decide)))

private theorem near176 : Good 2 212771170825 103257030930872 553 NB :=
  (chkN_sound [] sk_nil 2 212771170825 103257030930872 553 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 217430255425 105516000212168 559 NB :=
  (chkN_sound [] sk_nil 2 217430255425 105516000212168 559 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 222139799425 107799412803992 565 NB :=
  (chkN_sound [] sk_nil 2 222139799425 107799412803992 565 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 226899802825 110107268706344 571 NB :=
  (chkN_sound [] sk_nil 2 226899802825 110107268706344 571 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 400171075 194188522528 573 NB :=
  (chkN_sound [] sk_nil 2 400171075 194188522528 573 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 408580975 198262407616 585 NB :=
  (chkN_sound [] sk_nil 2 408580975 198262407616 585 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 241482569425 117177496276568 589 NB :=
  (chkN_sound [] sk_nil 2 241482569425 117177496276568 589 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 246444410425 119583125421032 595 NB :=
  (chkN_sound [] sk_nil 2 246444410425 119583125421032 595 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 251456710825 122013197876024 601 NB :=
  (chkN_sound [] sk_nil 2 251456710825 122013197876024 601 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 421195825 204373235248 603 NB :=
  (chkN_sound [] sk_nil 2 421195825 204373235248 603 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 425400775 206410177792 609 NB :=
  (chkN_sound [] sk_nil 2 425400775 206410177792 609 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 429605725 208447120336 615 NB :=
  (chkN_sound [] sk_nil 2 429605725 208447120336 615 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 277275103825 134530209808904 631 NB :=
  (chkN_sound [] sk_nil 2 277275103825 134530209808904 631 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 442220575 214557947968 633 NB :=
  (chkN_sound [] sk_nil 2 442220575 214557947968 633 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 450630475 218631833056 645 NB :=
  (chkN_sound [] sk_nil 2 450630475 218631833056 645 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 298838087425 144983798944712 655 NB :=
  (chkN_sound [] sk_nil 2 298838087425 144983798944712 655 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 304354981825 147658304504984 661 NB :=
  (chkN_sound [] sk_nil 2 304354981825 147658304504984 661 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 463245325 224742660688 663 NB :=
  (chkN_sound [] sk_nil 2 463245325 224742660688 663 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 467450275 226779603232 669 NB :=
  (chkN_sound [] sk_nil 2 467450275 226779603232 669 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 471655225 228816545776 675 NB :=
  (chkN_sound [] sk_nil 2 471655225 228816545776 675 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 326927153425 158600759851352 685 NB :=
  (chkN_sound [] sk_nil 2 326927153425 158600759851352 685 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 484270075 234927373408 693 NB :=
  (chkN_sound [] sk_nil 2 484270075 234927373408 693 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 488475025 236964315952 699 NB :=
  (chkN_sound [] sk_nil 2 488475025 236964315952 699 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 344386105825 167064256121672 703 NB :=
  (chkN_sound [] sk_nil 2 344386105825 167064256121672 703 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 492679975 239001258496 705 NB :=
  (chkN_sound [] sk_nil 2 492679975 239001258496 705 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 362299192825 175747742186744 721 NB :=
  (chkN_sound [] sk_nil 2 362299192825 175747742186744 721 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 509499775 247149028672 729 NB :=
  (chkN_sound [] sk_nil 2 509499775 247149028672 729 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 374493547825 181658949449432 733 NB :=
  (chkN_sound [] sk_nil 2 374493547825 181658949449432 733 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 405862474825 196864725540392 763 NB :=
  (chkN_sound [] sk_nil 2 405862474825 196864725540392 763 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 418763261425 203118139150472 775 NB :=
  (chkN_sound [] sk_nil 2 418763261425 203118139150472 775 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 425289343825 206281510921304 781 NB :=
  (chkN_sound [] sk_nil 2 425289343825 206281510921304 781 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 551549275 267518454112 789 NB :=
  (chkN_sound [] sk_nil 2 551549275 267518454112 789 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 445170347425 215918286096968 799 NB :=
  (chkN_sound [] sk_nil 2 445170347425 215918286096968 799 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 451898267425 219179431109912 805 NB :=
  (chkN_sound [] sk_nil 2 451898267425 219179431109912 805 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 458676646825 222465019433384 811 NB :=
  (chkN_sound [] sk_nil 2 458676646825 222465019433384 811 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 568369075 275666224288 813 NB :=
  (chkN_sound [] sk_nil 2 568369075 275666224288 813 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 572574025 277703166832 819 NB :=
  (chkN_sound [] sk_nil 2 572574025 277703166832 819 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 576778975 279740109376 825 NB :=
  (chkN_sound [] sk_nil 2 576778975 279740109376 825 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 614623525 298072592272 879 NB :=
  (chkN_sound [] sk_nil 2 614623525 298072592272 879 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 551387384425 267402008896568 889 NB :=
  (chkN_sound [] sk_nil 2 551387384425 267402008896568 889 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 558872195425 271029803567432 895 NB :=
  (chkN_sound [] sk_nil 2 558872195425 271029803567432 895 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 631443325 306220362448 903 NB :=
  (chkN_sound [] sk_nil 2 631443325 306220362448 903 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 635648275 308257304992 909 NB :=
  (chkN_sound [] sk_nil 2 635648275 308257304992 909 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 581629384825 282059847443192 913 NB :=
  (chkN_sound [] sk_nil 2 581629384825 282059847443192 913 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 3 700825 339490424 99 NB :=
  (good_split (chkN_sound [(2, 67784494825, 32941774311992, 313), (2, 219358225, 106599993136, 315), (2, 70425203425, 34223011172168, 319), (2, 73116371425, 35528691342872, 325), (2, 231973075, 112710820768, 333), (2, 236178025, 114747763312, 339), (2, 84385637425, 40995845130968, 349), (2, 87329102425, 42423741854312, 355), (2, 90323026825, 43876081888184, 361), (2, 252997825, 122895533488, 363)] (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 sk_nil)))))))))) 3 700825 339490424 99 363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 257202775, 124932476032, 369), (2, 102803318425, 49929875128952, 385), (2, 106049539825, 51504431715464, 391), (2, 274022575, 133080246208, 393), (2, 278227525, 135117188752, 399), (2, 112693360825, 54726874820072, 403), (2, 116090960425, 56374761338168, 409), (2, 123037537825, 59743864305944, 421), (2, 295047325, 143264958928, 423), (2, 130185952825, 63210740515832, 433)] (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 sk_nil)))))))))) 3 700825 339490424 363 433 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 303457225, 147338844016, 435), (2, 133835849425, 64980843586568, 439), (2, 137536205425, 66775389967832, 445), (2, 316072075, 153449671648, 453), (2, 320277025, 155486614192, 459), (2, 148940029825, 72305688974792, 463), (2, 324481975, 157523556736, 465), (2, 152842223425, 74198008598168, 469), (2, 156794876425, 76114771532072, 475), (2, 160797988825, 78055977776504, 481)] (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 sk_nil)))))))))) 3 700825 339490424 433 481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 341301775, 165671326912, 489), (2, 168955591825, 82011720196952, 493), (2, 345506725, 167708269456, 495), (2, 177315032425, 86065235859512, 505), (2, 181570441825, 88128658656584, 511), (2, 362326525, 175856039632, 519), (2, 190232638825, 92328834182312, 523), (2, 366531475, 177892982176, 525), (2, 379146325, 184003809808, 543), (2, 383351275, 186040752352, 549)] (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 sk_nil)))))))))) 3 700825 339490424 481 549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 212771170825, 103257030930872, 553), (2, 217430255425, 105516000212168, 559), (2, 222139799425, 107799412803992, 565), (2, 226899802825, 110107268706344, 571), (2, 400171075, 194188522528, 573), (2, 408580975, 198262407616, 585), (2, 241482569425, 117177496276568, 589), (2, 246444410425, 119583125421032, 595), (2, 251456710825, 122013197876024, 601), (2, 421195825, 204373235248, 603)] (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 sk_nil)))))))))) 3 700825 339490424 549 603 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 425400775, 206410177792, 609), (2, 429605725, 208447120336, 615), (2, 277275103825, 134530209808904, 631), (2, 442220575, 214557947968, 633), (2, 450630475, 218631833056, 645), (2, 298838087425, 144983798944712, 655), (2, 304354981825, 147658304504984, 661), (2, 463245325, 224742660688, 663)] (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 sk_nil)))))))) 3 700825 339490424 603 667 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 467450275, 226779603232, 669), (2, 471655225, 228816545776, 675), (2, 326927153425, 158600759851352, 685), (2, 484270075, 234927373408, 693), (2, 488475025, 236964315952, 699), (2, 344386105825, 167064256121672, 703), (2, 492679975, 239001258496, 705), (2, 362299192825, 175747742186744, 721), (2, 509499775, 247149028672, 729), (2, 374493547825, 181658949449432, 733)] (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 sk_nil)))))))))) 3 700825 339490424 667 733 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 700825 339490424 733 751 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 405862474825, 196864725540392, 763), (2, 418763261425, 203118139150472, 775), (2, 425289343825, 206281510921304, 781), (2, 551549275, 267518454112, 789), (2, 445170347425, 215918286096968, 799), (2, 451898267425, 219179431109912, 805), (2, 458676646825, 222465019433384, 811), (2, 568369075, 275666224288, 813), (2, 572574025, 277703166832, 819), (2, 576778975, 279740109376, 825)] (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 sk_nil)))))))))) 3 700825 339490424 751 825 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 614623525, 298072592272, 879), (2, 551387384425, 267402008896568, 889), (2, 558872195425, 271029803567432, 895), (2, 631443325, 306220362448, 903), (2, 635648275, 308257304992, 909), (2, 581629384825, 282059847443192, 913)] (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 sk_nil)))))) 3 700825 339490424 825 NB (by decide +kernel) rfl (by decide)))))))))))

private theorem nearLo2 : Good 4 7225 3464188 19 99 :=
  chkN_sound [(3, 49773025, 24155782924, 85), (3, 57229225, 27751610068, 91), (3, 700825, 339490424, 99)] (sk_cons near82 (sk_cons near135 (sk_cons near220 sk_nil)))
    4 7225 3464188 19 99 (by decide +kernel) rfl (by decide)

private theorem near222 : Good 3 16539246025 8021842439884 91 NB :=
  (chkN_sound [] sk_nil 3 16539246025 8021842439884 91 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 7178080799425 3487127252333816 339 NB :=
  (chkN_sound [] sk_nil 2 7178080799425 3487127252333816 339 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 7689279432025 3734733921138584 363 NB :=
  (chkN_sound [] sk_nil 2 7689279432025 3734733921138584 363 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 7817079090175 3796635588339776 369 NB :=
  (chkN_sound [] sk_nil 2 7817079090175 3796635588339776 369 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 8456077380925 4106143924345736 399 NB :=
  (chkN_sound [] sk_nil 2 8456077380925 4106143924345736 399 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 3 21299943025 10316944533532 103 NB :=
  (good_split (chkN_sound [(2, 7178080799425, 3487127252333816, 339), (2, 7689279432025, 3734733921138584, 363), (2, 7817079090175, 3796635588339776, 369), (2, 8456077380925, 4106143924345736, 399)] (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 sk_nil)))) 3 21299943025 10316944533532 103 403 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 21299943025 10316944533532 403 NB (by decide +kernel) rfl (by decide)))

private theorem near228 : Good 3 215066575 104140758176 105 NB :=
  (chkN_sound [] sk_nil 3 215066575 104140758176 105 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 7482514844425 3633809510224712 315 NB :=
  (chkN_sound [] sk_nil 2 7482514844425 3633809510224712 315 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 7912819212475 3842117061766256 333 NB :=
  (chkN_sound [] sk_nil 2 7912819212475 3842117061766256 333 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 8056254001825 3911552912280104 339 NB :=
  (chkN_sound [] sk_nil 2 8056254001825 3911552912280104 339 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 8629993159225 4189296314335496 363 NB :=
  (chkN_sound [] sk_nil 2 8629993159225 4189296314335496 363 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 8773427948575 4258732164849344 369 NB :=
  (chkN_sound [] sk_nil 2 8773427948575 4258732164849344 369 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 9347167105975 4536475566904736 393 NB :=
  (chkN_sound [] sk_nil 2 9347167105975 4536475566904736 393 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 3 23905798225 11572641752308 109 NB :=
  (good_split (chkN_sound [(2, 7482514844425, 3633809510224712, 315), (2, 7912819212475, 3842117061766256, 333), (2, 8056254001825, 3911552912280104, 339), (2, 8629993159225, 4189296314335496, 363), (2, 8773427948575, 4258732164849344, 369), (2, 9347167105975, 4536475566904736, 393)] (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 sk_nil)))))) 3 23905798225 11572641752308 109 403 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 23905798225 11572641752308 403 NB (by decide +kernel) rfl (by decide)))

private theorem near236 : Good 2 7545343516675 3663723943010768 285 NB :=
  (chkN_sound [] sk_nil 2 7545343516675 3663723943010768 285 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 8185231306075 3973334417068016 309 NB :=
  (chkN_sound [] sk_nil 2 8185231306075 3973334417068016 309 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 8345203253425 4050737035582328 315 NB :=
  (chkN_sound [] sk_nil 2 8345203253425 4050737035582328 315 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 8825119095475 4282944891125264 333 NB :=
  (chkN_sound [] sk_nil 2 8825119095475 4282944891125264 333 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 8985091042825 4360347509639576 339 NB :=
  (chkN_sound [] sk_nil 2 8985091042825 4360347509639576 339 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 9624978832225 4669957983696824 363 NB :=
  (chkN_sound [] sk_nil 2 9624978832225 4669957983696824 363 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 9784950779575 4747360602211136 369 NB :=
  (chkN_sound [] sk_nil 2 9784950779575 4747360602211136 369 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 10424838568975 5056971076268384 393 NB :=
  (chkN_sound [] sk_nil 2 10424838568975 5056971076268384 393 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 10584810516325 5134373694782696 399 NB :=
  (chkN_sound [] sk_nil 2 10584810516325 5134373694782696 399 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 11224698305725 5443984168839944 423 NB :=
  (chkN_sound [] sk_nil 2 11224698305725 5443984168839944 423 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 3 26661991225 12900436419052 115 NB :=
  (good_split (chkN_sound [(2, 7545343516675, 3663723943010768, 285), (2, 8185231306075, 3973334417068016, 309), (2, 8345203253425, 4050737035582328, 315), (2, 8825119095475, 4282944891125264, 333), (2, 8985091042825, 4360347509639576, 339), (2, 9624978832225, 4669957983696824, 363), (2, 9784950779575, 4747360602211136, 369), (2, 10424838568975, 5056971076268384, 393), (2, 10584810516325, 5134373694782696, 399), (2, 11224698305725, 5443984168839944, 423)] (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 sk_nil)))))))))) 3 26661991225 12900436419052 115 423 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 26661991225 12900436419052 423 NB (by decide +kernel) rfl (by decide)))

private theorem near247 : Good 2 13716171496225 6660808846919864 235 NB :=
  (chkN_sound [] sk_nil 2 13716171496225 6660808846919864 235 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 14431679199025 7007513457956648 241 NB :=
  (chkN_sound [] sk_nil 2 14431679199025 7007513457956648 241 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 63920709325 31029940522672 255 NB :=
  (chkN_sound [] sk_nil 2 63920709325 31029940522672 255 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 16687347550225 8100402622979576 259 NB :=
  (chkN_sound [] sk_nil 2 16687347550225 8100402622979576 259 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 17475618748225 8482290788624744 265 NB :=
  (chkN_sound [] sk_nil 2 17475618748225 8482290788624744 265 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 18282080820025 8872974842922008 271 NB :=
  (chkN_sound [] sk_nil 2 18282080820025 8872974842922008 271 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 3 252651025 122165120168 123 NB :=
  (good_split (chkN_sound [(2, 13716171496225, 6660808846919864, 235), (2, 14431679199025, 7007513457956648, 241), (2, 63920709325, 31029940522672, 255), (2, 16687347550225, 8100402622979576, 259), (2, 17475618748225, 8482290788624744, 265), (2, 18282080820025, 8872974842922008, 271)] (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 sk_nil)))))) 3 252651025 122165120168 123 275 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 252651025 122165120168 275 NB (by decide +kernel) rfl (by decide)))

private theorem near254 : Good 2 55952805925 27172727056384 213 NB :=
  (chkN_sound [] sk_nil 2 55952805925 27172727056384 213 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 59134956025 28710805946368 225 NB :=
  (chkN_sound [] sk_nil 2 59134956025 28710805946368 225 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 13664417708575 6633862425741824 229 NB :=
  (chkN_sound [] sk_nil 2 13664417708575 6633862425741824 229 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 14396312231575 6988389609883136 235 NB :=
  (chkN_sound [] sk_nil 2 14396312231575 6988389609883136 235 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 15147299655175 7352145267364352 241 NB :=
  (chkN_sound [] sk_nil 2 15147299655175 7352145267364352 241 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 63908181175 31017924281344 243 NB :=
  (chkN_sound [] sk_nil 2 63908181175 31017924281344 243 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 16706553204175 8107342002346496 253 NB :=
  (chkN_sound [] sk_nil 2 16706553204175 8107342002346496 253 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 17514819329575 8498783079847424 259 NB :=
  (chkN_sound [] sk_nil 2 17514819329575 8498783079847424 259 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 18342178355575 8899452630688256 265 NB :=
  (chkN_sound [] sk_nil 2 18342178355575 8899452630688256 265 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 19188630282175 9309350654868992 271 NB :=
  (chkN_sound [] sk_nil 2 19188630282175 9309350654868992 271 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 3 265179175 128173240832 129 NB :=
  (good_split (chkN_sound [(2, 55952805925, 27172727056384, 213), (2, 59134956025, 28710805946368, 225), (2, 13664417708575, 6633862425741824, 229), (2, 14396312231575, 6988389609883136, 235), (2, 15147299655175, 7352145267364352, 241), (2, 63908181175, 31017924281344, 243), (2, 16706553204175, 8107342002346496, 253), (2, 17514819329575, 8498783079847424, 259), (2, 18342178355575, 8899452630688256, 265), (2, 19188630282175, 9309350654868992, 271)] (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 sk_nil)))))))))) 3 265179175 128173240832 129 271 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 265179175 128173240832 271 NB (by decide +kernel) rfl (by decide)))

private theorem near265 : Good 2 7560677972275 3671077882703504 213 NB :=
  (chkN_sound [] sk_nil 2 7560677972275 3671077882703504 213 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 7990669136575 3878874743988608 225 NB :=
  (chkN_sound [] sk_nil 2 7990669136575 3878874743988608 225 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 8635655883025 4190570035916264 243 NB :=
  (chkN_sound [] sk_nil 2 8635655883025 4190570035916264 243 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 9065647047325 4398366897201368 255 NB :=
  (chkN_sound [] sk_nil 2 9065647047325 4398366897201368 255 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 9925629375925 4813960619771576 279 NB :=
  (chkN_sound [] sk_nil 2 9925629375925 4813960619771576 279 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 10140624958075 4917859050414128 285 NB :=
  (chkN_sound [] sk_nil 2 10140624958075 4917859050414128 285 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 11000607286675 5333452772984336 309 NB :=
  (chkN_sound [] sk_nil 2 11000607286675 5333452772984336 309 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 11215602868825 5437351203626888 315 NB :=
  (chkN_sound [] sk_nil 2 11215602868825 5437351203626888 315 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 11860589615275 5749046495554544 333 NB :=
  (chkN_sound [] sk_nil 2 11860589615275 5749046495554544 333 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 12075585197425 5852944926197096 339 NB :=
  (chkN_sound [] sk_nil 2 12075585197425 5852944926197096 339 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 3 35832597025 17316405107092 133 NB :=
  (good_split (chkN_sound [(2, 7560677972275, 3671077882703504, 213), (2, 7990669136575, 3878874743988608, 225), (2, 8635655883025, 4190570035916264, 243), (2, 9065647047325, 4398366897201368, 255), (2, 9925629375925, 4813960619771576, 279), (2, 10140624958075, 4917859050414128, 285), (2, 11000607286675, 5333452772984336, 309), (2, 11215602868825, 5437351203626888, 315), (2, 11860589615275, 5749046495554544, 333), (2, 12075585197425, 5852944926197096, 339)] (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 sk_nil)))))))))) 3 35832597025 17316405107092 133 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 35832597025 17316405107092 339 NB (by decide +kernel) rfl (by decide)))

private theorem near276 : Good 2 8269119798475 4013708987930096 213 NB :=
  (chkN_sound [] sk_nil 2 8269119798475 4013708987930096 213 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 8739401493175 4240900062718592 225 NB :=
  (chkN_sound [] sk_nil 2 8739401493175 4240900062718592 225 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 9444824035225 4581686674901336 243 NB :=
  (chkN_sound [] sk_nil 2 9444824035225 4581686674901336 243 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 9915105729925 4808877749689832 255 NB :=
  (chkN_sound [] sk_nil 2 9915105729925 4808877749689832 255 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 10855669119325 5263259899266824 279 NB :=
  (chkN_sound [] sk_nil 2 10855669119325 5263259899266824 279 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 11090809966675 5376855436661072 285 NB :=
  (chkN_sound [] sk_nil 2 11090809966675 5376855436661072 285 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 12031373356075 5831237586238064 309 NB :=
  (chkN_sound [] sk_nil 2 12031373356075 5831237586238064 309 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 12266514203425 5944833123632312 315 NB :=
  (chkN_sound [] sk_nil 2 12266514203425 5944833123632312 315 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 12971936745475 6285619735815056 333 NB :=
  (chkN_sound [] sk_nil 2 12971936745475 6285619735815056 333 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 13207077592825 6399215273209304 339 NB :=
  (chkN_sound [] sk_nil 2 13207077592825 6399215273209304 339 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 3 39190141225 18932589565708 139 NB :=
  (good_split (chkN_sound [(2, 8269119798475, 4013708987930096, 213), (2, 8739401493175, 4240900062718592, 225), (2, 9444824035225, 4581686674901336, 243), (2, 9915105729925, 4808877749689832, 255), (2, 10855669119325, 5263259899266824, 279), (2, 11090809966675, 5376855436661072, 285), (2, 12031373356075, 5831237586238064, 309), (2, 12266514203425, 5944833123632312, 315), (2, 12971936745475, 6285619735815056, 333), (2, 13207077592825, 6399215273209304, 339)] (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 sk_nil)))))))))) 3 39190141225 18932589565708 139 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39190141225 18932589565708 339 NB (by decide +kernel) rfl (by decide)))

private theorem near287 : Good 2 8668617445675 4207675155446672 189 NB :=
  (chkN_sound [] sk_nil 2 8668617445675 4207675155446672 189 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 8946754903825 4341962660407736 195 NB :=
  (chkN_sound [] sk_nil 2 8946754903825 4341962660407736 195 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 9781167278275 4744825175290928 213 NB :=
  (chkN_sound [] sk_nil 2 9781167278275 4744825175290928 213 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 10337442194575 5013400185213056 225 NB :=
  (chkN_sound [] sk_nil 2 10337442194575 5013400185213056 225 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 11171854569025 5416262700096248 243 NB :=
  (chkN_sound [] sk_nil 2 11171854569025 5416262700096248 243 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 11728129485325 5684837710018376 255 NB :=
  (chkN_sound [] sk_nil 2 11728129485325 5684837710018376 255 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 12840679317925 6221987729862632 279 NB :=
  (chkN_sound [] sk_nil 2 12840679317925 6221987729862632 279 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 13118816776075 6356275234823696 285 NB :=
  (chkN_sound [] sk_nil 2 13118816776075 6356275234823696 285 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 14231366608675 6893425254667952 309 NB :=
  (chkN_sound [] sk_nil 2 14231366608675 6893425254667952 309 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 14509504066825 7027712759629016 315 NB :=
  (chkN_sound [] sk_nil 2 14509504066825 7027712759629016 315 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 3 46356243025 22381250826844 151 NB :=
  (good_split (chkN_sound [(2, 8668617445675, 4207675155446672, 189), (2, 8946754903825, 4341962660407736, 195), (2, 9781167278275, 4744825175290928, 213), (2, 10337442194575, 5013400185213056, 225), (2, 11171854569025, 5416262700096248, 243), (2, 11728129485325, 5684837710018376, 255), (2, 12840679317925, 6221987729862632, 279), (2, 13118816776075, 6356275234823696, 285), (2, 14231366608675, 6893425254667952, 309), (2, 14509504066825, 7027712759629016, 315)] (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 sk_nil)))))))))) 3 46356243025 22381250826844 151 315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 46356243025 22381250826844 315 NB (by decide +kernel) rfl (by decide)))

private theorem near298 : Good 2 10102263762775 4904220616506848 181 NB :=
  (chkN_sound [] sk_nil 2 10102263762775 4904220616506848 181 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 58959561925 28614676015744 189 NB :=
  (chkN_sound [] sk_nil 2 58959561925 28614676015744 189 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 11502159243775 5581840497475424 193 NB :=
  (chkN_sound [] sk_nil 2 11502159243775 5581840497475424 193 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 60851312575 29527910356672 195 NB :=
  (chkN_sound [] sk_nil 2 60851312575 29527910356672 195 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 12236158495975 5937088656096416 199 NB :=
  (chkN_sound [] sk_nil 2 12236158495975 5937088656096416 199 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 66526564525 32267613379456 213 NB :=
  (chkN_sound [] sk_nil 2 66526564525 32267613379456 213 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 70310065825 34094082061312 225 NB :=
  (chkN_sound [] sk_nil 2 70310065825 34094082061312 225 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 16246669873975 7877711630568416 229 NB :=
  (chkN_sound [] sk_nil 2 16246669873975 7877711630568416 229 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 17116875172975 8298712661736224 235 NB :=
  (chkN_sound [] sk_nil 2 17116875172975 8298712661736224 235 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 18009781479775 8730672504995168 241 NB :=
  (chkN_sound [] sk_nil 2 18009781479775 8730672504995168 241 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 31683355177975 15343402367654816 319 NB :=
  (chkN_sound [] sk_nil 2 31683355177975 15343402367654816 319 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 3 315291775 152205723488 153 NB :=
  (good_split (chkN_sound [(2, 10102263762775, 4904220616506848, 181), (2, 58959561925, 28614676015744, 189), (2, 11502159243775, 5581840497475424, 193), (2, 60851312575, 29527910356672, 195), (2, 12236158495975, 5937088656096416, 199), (2, 66526564525, 32267613379456, 213), (2, 70310065825, 34094082061312, 225), (2, 16246669873975, 7877711630568416, 229), (2, 17116875172975, 8298712661736224, 235), (2, 18009781479775, 8730672504995168, 241)] (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 sk_nil)))))))))) 3 315291775 152205723488 153 241 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 31683355177975, 15343402367654816, 319)] (sk_cons near308 sk_nil) 3 315291775 152205723488 241 319 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 315291775 152205723488 319 NB (by decide +kernel) rfl (by decide))))

private theorem near310 : Good 2 61302325975 29744202700576 189 NB :=
  (chkN_sound [] sk_nil 2 61302325975 29744202700576 189 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 11959198683925 5802176306586296 193 NB :=
  (chkN_sound [] sk_nil 2 11959198683925 5802176306586296 193 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 63269245525 30693485765488 195 NB :=
  (chkN_sound [] sk_nil 2 63269245525 30693485765488 195 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 12722363469325 6171447418837064 199 NB :=
  (chkN_sound [] sk_nil 2 12722363469325 6171447418837064 199 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 14319502143925 6944163833675432 211 NB :=
  (chkN_sound [] sk_nil 2 14319502143925 6944163833675432 211 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 69170004175 33541334960224 213 NB :=
  (chkN_sound [] sk_nil 2 69170004175 33541334960224 213 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 73103843275 35439901090048 225 NB :=
  (chkN_sound [] sk_nil 2 73103843275 35439901090048 225 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 16892232915325 8188673931775064 229 NB :=
  (chkN_sound [] sk_nil 2 16892232915325 8188673931775064 229 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 17797015908325 8626293424699496 235 NB :=
  (chkN_sound [] sk_nil 2 17797015908325 8626293424699496 235 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 18725401935925 9075304314402872 241 NB :=
  (chkN_sound [] sk_nil 2 18725401935925 9075304314402872 241 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 28143012741325 13629015176785736 295 NB :=
  (chkN_sound [] sk_nil 2 28143012741325 13629015176785736 295 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 100640716975 48729863998816 309 NB :=
  (chkN_sound [] sk_nil 2 100640716975 48729863998816 309 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 31707070965925 15351963939601016 313 NB :=
  (chkN_sound [] sk_nil 2 31707070965925 15351963939601016 313 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 32942296443325 15949062987430664 319 NB :=
  (chkN_sound [] sk_nil 2 32942296443325 15949062987430664 319 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 3 327819925 158213844152 159 NB :=
  (good_split (chkN_sound [(2, 61302325975, 29744202700576, 189), (2, 11959198683925, 5802176306586296, 193), (2, 63269245525, 30693485765488, 195), (2, 12722363469325, 6171447418837064, 199), (2, 14319502143925, 6944163833675432, 211), (2, 69170004175, 33541334960224, 213), (2, 73103843275, 35439901090048, 225), (2, 16892232915325, 8188673931775064, 229), (2, 17797015908325, 8626293424699496, 235), (2, 18725401935925, 9075304314402872, 241)] (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 sk_nil)))))))))) 3 327819925 158213844152 159 241 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 28143012741325, 13629015176785736, 295), (2, 100640716975, 48729863998816, 309), (2, 31707070965925, 15351963939601016, 313), (2, 32942296443325, 15949062987430664, 319)] (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 sk_nil)))) 3 327819925 158213844152 241 319 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 327819925 158213844152 319 NB (by decide +kernel) rfl (by decide))))

private theorem near325 : Good 2 12416238124075 6022512115697168 193 NB :=
  (chkN_sound [] sk_nil 2 12416238124075 6022512115697168 193 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 65687178475 31859061174304 195 NB :=
  (chkN_sound [] sk_nil 2 65687178475 31859061174304 195 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 13208568442675 6405806181577712 199 NB :=
  (chkN_sound [] sk_nil 2 13208568442675 6405806181577712 199 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 14866744264075 7207866257739056 211 NB :=
  (chkN_sound [] sk_nil 2 14866744264075 7207866257739056 211 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 71813443825 34815056540992 213 NB :=
  (chkN_sound [] sk_nil 2 71813443825 34815056540992 213 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 75897620725 36785720118784 225 NB :=
  (chkN_sound [] sk_nil 2 75897620725 36785720118784 225 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 17537795956675 8499636232981712 229 NB :=
  (chkN_sound [] sk_nil 2 17537795956675 8499636232981712 229 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 18477156643675 8953874187662768 235 NB :=
  (chkN_sound [] sk_nil 2 18477156643675 8953874187662768 235 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 19441022392075 9419936123810576 241 NB :=
  (chkN_sound [] sk_nil 2 19441022392075 9419936123810576 241 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 82023886075 39741715485472 243 NB :=
  (chkN_sound [] sk_nil 2 82023886075 39741715485472 243 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 29218541890675 14146572715144688 295 NB :=
  (chkN_sound [] sk_nil 2 29218541890675 14146572715144688 295 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 104486859025 50580365163328 309 NB :=
  (chkN_sound [] sk_nil 2 104486859025 50580365163328 309 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 32918806162075 15934949911990928 313 NB :=
  (chkN_sound [] sk_nil 2 32918806162075 15934949911990928 313 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 106528947475 51565696952224 315 NB :=
  (chkN_sound [] sk_nil 2 106528947475 51565696952224 315 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 3 340348075 164221964816 165 NB :=
  (good_split (chkN_sound [(2, 12416238124075, 6022512115697168, 193), (2, 65687178475, 31859061174304, 195), (2, 13208568442675, 6405806181577712, 199), (2, 14866744264075, 7207866257739056, 211), (2, 71813443825, 34815056540992, 213), (2, 75897620725, 36785720118784, 225), (2, 17537795956675, 8499636232981712, 229), (2, 18477156643675, 8953874187662768, 235), (2, 19441022392075, 9419936123810576, 241), (2, 82023886075, 39741715485472, 243)] (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 sk_nil)))))))))) 3 340348075 164221964816 165 243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 29218541890675, 14146572715144688, 295), (2, 104486859025, 50580365163328, 309), (2, 32918806162075, 15934949911990928, 313), (2, 106528947475, 51565696952224, 315)] (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 sk_nil)))) 3 340348075 164221964816 243 321 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 340348075 164221964816 321 NB (by decide +kernel) rfl (by decide))))

private theorem near340 : Good 2 12287148066475 5956134398601296 213 NB :=
  (chkN_sound [] sk_nil 2 12287148066475 5956134398601296 213 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 12985943217175 6293274081540992 225 NB :=
  (chkN_sound [] sk_nil 2 12985943217175 6293274081540992 225 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 14034135943225 6798983605950536 243 NB :=
  (chkN_sound [] sk_nil 2 14034135943225 6798983605950536 243 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 14732931093925 7136123288890232 255 NB :=
  (chkN_sound [] sk_nil 2 14732931093925 7136123288890232 255 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 16130521395325 7810402654769624 279 NB :=
  (chkN_sound [] sk_nil 2 16130521395325 7810402654769624 279 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 16479918970675 7978972496239472 285 NB :=
  (chkN_sound [] sk_nil 2 16479918970675 7978972496239472 285 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 18226906847425 8821821703588712 315 NB :=
  (chkN_sound [] sk_nil 2 18226906847425 8821821703588712 315 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 19275099573475 9327531227998256 333 NB :=
  (chkN_sound [] sk_nil 2 19275099573475 9327531227998256 333 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 3 58232929225 28094973578308 169 NB :=
  (good_split (chkN_sound [(2, 12287148066475, 5956134398601296, 213), (2, 12985943217175, 6293274081540992, 225), (2, 14034135943225, 6798983605950536, 243), (2, 14732931093925, 7136123288890232, 255), (2, 16130521395325, 7810402654769624, 279), (2, 16479918970675, 7978972496239472, 285), (2, 18226906847425, 8821821703588712, 315), (2, 19275099573475, 9327531227998256, 333)] (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 sk_nil)))))))) 3 58232929225 28094973578308 169 333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 58232929225 28094973578308 333 NB (by decide +kernel) rfl (by decide)))

private theorem near349 : Good 2 13185917547475 6390473457643184 213 NB :=
  (chkN_sound [] sk_nil 2 13185917547475 6390473457643184 213 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 13935827550175 6752198370339968 225 NB :=
  (chkN_sound [] sk_nil 2 13935827550175 6752198370339968 225 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 15060692554225 7294785739385144 243 NB :=
  (chkN_sound [] sk_nil 2 15060692554225 7294785739385144 243 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 15810602556925 7656510652081928 255 NB :=
  (chkN_sound [] sk_nil 2 15810602556925 7656510652081928 255 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 17310422562325 8379960477475496 279 NB :=
  (chkN_sound [] sk_nil 2 17310422562325 8379960477475496 279 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 17685377563675 8560822933823888 285 NB :=
  (chkN_sound [] sk_nil 2 17685377563675 8560822933823888 285 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 19560152570425 9465135215565848 315 NB :=
  (chkN_sound [] sk_nil 2 19560152570425 9465135215565848 315 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 20685017574475 10007722584611024 333 NB :=
  (chkN_sound [] sk_nil 2 20685017574475 10007722584611024 333 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 21059972575825 10188585040959416 339 NB :=
  (chkN_sound [] sk_nil 2 21059972575825 10188585040959416 339 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 3 62492500225 30143742724732 175 NB :=
  (good_split (chkN_sound [(2, 13185917547475, 6390473457643184, 213), (2, 13935827550175, 6752198370339968, 225), (2, 15060692554225, 7294785739385144, 243), (2, 15810602556925, 7656510652081928, 255), (2, 17310422562325, 8379960477475496, 279), (2, 17685377563675, 8560822933823888, 285), (2, 19560152570425, 9465135215565848, 315), (2, 20685017574475, 10007722584611024, 333), (2, 21059972575825, 10188585040959416, 339)] (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 sk_nil))))))))) 3 62492500225 30143742724732 175 345 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 62492500225 30143742724732 345 NB (by decide +kernel) rfl (by decide)))

private theorem near359 : Good 2 14116408304275 6840097175654288 213 NB :=
  (chkN_sound [] sk_nil 2 14116408304275 6840097175654288 213 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 14919237212575 7227272487483776 225 NB :=
  (chkN_sound [] sk_nil 2 14919237212575 7227272487483776 225 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 16123480575025 7808035455228008 243 NB :=
  (chkN_sound [] sk_nil 2 16123480575025 7808035455228008 243 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 16926309483325 8195210767057496 255 NB :=
  (chkN_sound [] sk_nil 2 16926309483325 8195210767057496 255 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 18933381754075 9163149046631216 285 NB :=
  (chkN_sound [] sk_nil 2 18933381754075 9163149046631216 285 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 3 66902409025 32264609319124 181 NB :=
  (good_split (chkN_sound [(2, 14116408304275, 6840097175654288, 213), (2, 14919237212575, 7227272487483776, 225), (2, 16123480575025, 7808035455228008, 243), (2, 16926309483325, 8195210767057496, 255), (2, 18933381754075, 9163149046631216, 285)] (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 sk_nil))))) 3 66902409025 32264609319124 181 291 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 66902409025 32264609319124 291 NB (by decide +kernel) rfl (by decide)))

private theorem near365 : Good 2 79743762775 38636221283296 213 NB :=
  (chkN_sound [] sk_nil 2 79743762775 38636221283296 213 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 84278953075 40823177204992 225 NB :=
  (chkN_sound [] sk_nil 2 84278953075 40823177204992 225 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 19474485080725 9432523136601656 229 NB :=
  (chkN_sound [] sk_nil 2 19474485080725 9432523136601656 229 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 20517578849725 9936616476552584 235 NB :=
  (chkN_sound [] sk_nil 2 20517578849725 9936616476552584 235 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 21587883760525 10453831552033688 241 NB :=
  (chkN_sound [] sk_nil 2 21587883760525 10453831552033688 241 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 91081738525 44103611087536 243 NB :=
  (chkN_sound [] sk_nil 2 91081738525 44103611087536 243 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 23810127007525 11527626909586424 253 NB :=
  (chkN_sound [] sk_nil 2 23810127007525 11527626909586424 253 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 95616928825 46290567009232 255 NB :=
  (chkN_sound [] sk_nil 2 95616928825 46290567009232 255 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 24962065343725 12084207191658056 259 NB :=
  (chkN_sound [] sk_nil 2 24962065343725 12084207191658056 259 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 26141214821725 12653909209259864 265 NB :=
  (chkN_sound [] sk_nil 2 26141214821725 12653909209259864 265 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 3 377932525 182246326808 183 NB :=
  (good_split (chkN_sound [(2, 79743762775, 38636221283296, 213), (2, 84278953075, 40823177204992, 225), (2, 19474485080725, 9432523136601656, 229), (2, 20517578849725, 9936616476552584, 235), (2, 21587883760525, 10453831552033688, 241), (2, 91081738525, 44103611087536, 243), (2, 23810127007525, 11527626909586424, 253), (2, 95616928825, 46290567009232, 255), (2, 24962065343725, 12084207191658056, 259), (2, 26141214821725, 12653909209259864, 265)] (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 sk_nil)))))))))) 3 377932525 182246326808 183 265 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 377932525 182246326808 265 NB (by decide +kernel) rfl (by decide)))

private theorem near376 : Good 2 87072730525 42168996233728 225 NB :=
  (chkN_sound [] sk_nil 2 87072730525 42168996233728 225 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 20120048122075 9743485437808304 229 NB :=
  (chkN_sound [] sk_nil 2 20120048122075 9743485437808304 229 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 21197719585075 10264197239515856 235 NB :=
  (chkN_sound [] sk_nil 2 21197719585075 10264197239515856 235 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 22303504216675 10798463361441392 241 NB :=
  (chkN_sound [] sk_nil 2 22303504216675 10798463361441392 241 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 24599412985675 11907658565946416 253 NB :=
  (chkN_sound [] sk_nil 2 24599412985675 11907658565946416 253 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 98786550775 47816629657888 255 NB :=
  (chkN_sound [] sk_nil 2 98786550775 47816629657888 255 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 25789537123075 12482587648525904 259 NB :=
  (chkN_sound [] sk_nil 2 25789537123075 12482587648525904 259 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 27007774429075 13071071051323376 265 NB :=
  (chkN_sound [] sk_nil 2 27007774429075 13071071051323376 265 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 28254124903675 13673108774338832 271 NB :=
  (chkN_sound [] sk_nil 2 28254124903675 13673108774338832 271 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 108157606975 52334736397216 279 NB :=
  (chkN_sound [] sk_nil 2 108157606975 52334736397216 279 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 3 390460675 188254447472 189 NB :=
  (good_split (chkN_sound [(2, 87072730525, 42168996233728, 225), (2, 20120048122075, 9743485437808304, 229), (2, 21197719585075, 10264197239515856, 235), (2, 22303504216675, 10798463361441392, 241), (2, 24599412985675, 11907658565946416, 253), (2, 98786550775, 47816629657888, 255), (2, 25789537123075, 12482587648525904, 259), (2, 27007774429075, 13071071051323376, 265), (2, 28254124903675, 13673108774338832, 271), (2, 108157606975, 52334736397216, 279)] (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 sk_nil)))))))))) 3 390460675 188254447472 189 279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 390460675 188254447472 279 NB (by decide +kernel) rfl (by decide)))

private theorem near387 : Good 2 19271829726325 9327549252360248 255 NB :=
  (chkN_sound [] sk_nil 2 19271829726325 9327549252360248 255 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 21099987486925 10208892488803736 279 NB :=
  (chkN_sound [] sk_nil 2 21099987486925 10208892488803736 279 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 21557026927075 10429228297914608 285 NB :=
  (chkN_sound [] sk_nil 2 21557026927075 10429228297914608 285 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 23385184687675 11310571534358096 309 NB :=
  (chkN_sound [] sk_nil 2 23385184687675 11310571534358096 309 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 23842224127825 11530907343468968 315 NB :=
  (chkN_sound [] sk_nil 2 23842224127825 11530907343468968 315 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 25213342448275 12191914770801584 333 NB :=
  (chkN_sound [] sk_nil 2 25213342448275 12191914770801584 333 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 25670381888425 12412250579912456 339 NB :=
  (chkN_sound [] sk_nil 2 25670381888425 12412250579912456 339 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 3 76173240025 36722634851812 193 NB :=
  (good_split (chkN_sound [(2, 19271829726325, 9327549252360248, 255), (2, 21099987486925, 10208892488803736, 279), (2, 21557026927075, 10429228297914608, 285), (2, 23385184687675, 11310571534358096, 309), (2, 23842224127825, 11530907343468968, 315), (2, 25213342448275, 12191914770801584, 333), (2, 25670381888425, 12412250579912456, 339)] (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 sk_nil))))))) 3 76173240025 36722634851812 193 363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 76173240025 36722634851812 363 NB (by decide +kernel) rfl (by decide)))

private theorem near395 : Good 2 21877860320425 10591778002479128 235 NB :=
  (chkN_sound [] sk_nil 2 21877860320425 10591778002479128 235 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 23019124672825 11143095170849096 241 NB :=
  (chkN_sound [] sk_nil 2 23019124672825 11143095170849096 241 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 97120306825 47011541488912 243 NB :=
  (chkN_sound [] sk_nil 2 97120306825 47011541488912 243 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 25388698963825 12287690222306408 253 NB :=
  (chkN_sound [] sk_nil 2 25388698963825 12287690222306408 253 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 101956172725 49342692306544 255 NB :=
  (chkN_sound [] sk_nil 2 101956172725 49342692306544 255 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 26617008902425 12880968105393752 259 NB :=
  (chkN_sound [] sk_nil 2 26617008902425 12880968105393752 259 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 27874334036425 13488232893386888 265 NB :=
  (chkN_sound [] sk_nil 2 27874334036425 13488232893386888 265 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 29160674365825 14109484586285816 271 NB :=
  (chkN_sound [] sk_nil 2 29160674365825 14109484586285816 271 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 111627904525 54004993941808 279 NB :=
  (chkN_sound [] sk_nil 2 111627904525 54004993941808 279 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 31820400610825 15393948686801048 283 NB :=
  (chkN_sound [] sk_nil 2 31820400610825 15393948686801048 283 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 3 402988825 194262568136 195 NB :=
  (good_split (chkN_sound [(2, 21877860320425, 10591778002479128, 235), (2, 23019124672825, 11143095170849096, 241), (2, 97120306825, 47011541488912, 243), (2, 25388698963825, 12287690222306408, 253), (2, 101956172725, 49342692306544, 255), (2, 26617008902425, 12880968105393752, 259), (2, 27874334036425, 13488232893386888, 265), (2, 29160674365825, 14109484586285816, 271), (2, 111627904525, 54004993941808, 279), (2, 31820400610825, 15393948686801048, 283)] (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 sk_nil)))))))))) 3 402988825 194262568136 195 283 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 402988825 194262568136 283 NB (by decide +kernel) rfl (by decide)))

private theorem near406 : Good 2 22932667909675 11092981436390672 285 NB :=
  (chkN_sound [] sk_nil 2 22932667909675 11092981436390672 285 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 24877487803075 12030416487353264 309 NB :=
  (chkN_sound [] sk_nil 2 24877487803075 12030416487353264 309 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 25363692776425 12264775250093912 315 NB :=
  (chkN_sound [] sk_nil 2 25363692776425 12264775250093912 315 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 27308512669825 13202210301056504 339 NB :=
  (chkN_sound [] sk_nil 2 27308512669825 13202210301056504 339 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 3 81034162225 39059793790108 199 NB :=
  (good_split (chkN_sound [(2, 22932667909675, 11092981436390672, 285), (2, 24877487803075, 12030416487353264, 309), (2, 25363692776425, 12264775250093912, 315), (2, 27308512669825, 13202210301056504, 339)] (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 sk_nil)))) 3 81034162225 39059793790108 199 357 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 81034162225 39059793790108 357 NB (by decide +kernel) rfl (by decide)))

private theorem near411 : Good 3 91207020025 43950404010604 211 NB :=
  (chkN_sound [] sk_nil 3 91207020025 43950404010604 211 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 111465038575 53920880252512 255 NB :=
  (chkN_sound [] sk_nil 2 111465038575 53920880252512 255 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 29099424240475 14076109475997296 259 NB :=
  (chkN_sound [] sk_nil 2 29099424240475 14076109475997296 259 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 30474012858475 14739718419577424 265 NB :=
  (chkN_sound [] sk_nil 2 30474012858475 14739718419577424 265 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 31880322752275 15418612022126768 271 NB :=
  (chkN_sound [] sk_nil 2 31880322752275 15418612022126768 271 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 122038797175 59015766575584 279 NB :=
  (chkN_sound [] sk_nil 2 122038797175 59015766575584 279 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 3 440573275 212286930128 213 NB :=
  (good_split (chkN_sound [(2, 111465038575, 53920880252512, 255), (2, 29099424240475, 14076109475997296, 259), (2, 30474012858475, 14739718419577424, 265), (2, 31880322752275, 15418612022126768, 271), (2, 122038797175, 59015766575584, 279)] (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 sk_nil))))) 3 440573275 212286930128 213 283 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 440573275 212286930128 283 NB (by decide +kernel) rfl (by decide)))

private theorem near418 : Good 2 32207132073175 15574042103704448 265 NB :=
  (chkN_sound [] sk_nil 2 32207132073175 15574042103704448 265 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 3 465629575 224303171456 225 NB :=
  (good_split (chkN_sound [(2, 32207132073175, 15574042103704448, 265)] (sk_cons near418 sk_nil) 3 465629575 224303171456 225 271 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 465629575 224303171456 271 NB (by decide +kernel) rfl (by decide)))

private theorem near420 : Good 3 107593840225 51827050201108 229 NB :=
  (chkN_sound [] sk_nil 3 107593840225 51827050201108 229 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 3 503214025 242327533448 243 NB :=
  (chkN_sound [] sk_nil 3 503214025 242327533448 243 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 3 131547663025 63338609393332 253 NB :=
  (chkN_sound [] sk_nil 3 131547663025 63338609393332 253 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 3 528270325 254343774776 255 NB :=
  (chkN_sound [] sk_nil 3 528270325 254343774776 255 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 3 137911963225 66396742811308 259 NB :=
  (chkN_sound [] sk_nil 3 137911963225 66396742811308 259 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 4 2088025 1001353444 19 NB :=
  (good_split (chkN_sound [(3, 16539246025, 8021842439884, 91), (3, 21299943025, 10316944533532, 103), (3, 215066575, 104140758176, 105), (3, 23905798225, 11572641752308, 109), (3, 26661991225, 12900436419052, 115), (3, 252651025, 122165120168, 123), (3, 265179175, 128173240832, 129), (3, 35832597025, 17316405107092, 133), (3, 39190141225, 18932589565708, 139), (3, 46356243025, 22381250826844, 151)] (sk_cons near222 (sk_cons near227 (sk_cons near228 (sk_cons near235 (sk_cons near246 (sk_cons near253 (sk_cons near264 (sk_cons near275 (sk_cons near286 (sk_cons near297 sk_nil)))))))))) 4 2088025 1001353444 19 151 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 315291775, 152205723488, 153), (3, 327819925, 158213844152, 159), (3, 340348075, 164221964816, 165), (3, 58232929225, 28094973578308, 169), (3, 62492500225, 30143742724732, 175), (3, 66902409025, 32264609319124, 181), (3, 377932525, 182246326808, 183), (3, 390460675, 188254447472, 189), (3, 76173240025, 36722634851812, 193), (3, 402988825, 194262568136, 195)] (sk_cons near309 (sk_cons near324 (sk_cons near339 (sk_cons near348 (sk_cons near358 (sk_cons near364 (sk_cons near375 (sk_cons near386 (sk_cons near394 (sk_cons near405 sk_nil)))))))))) 4 2088025 1001353444 151 195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 81034162225, 39059793790108, 199), (3, 91207020025, 43950404010604, 211), (3, 440573275, 212286930128, 213), (3, 465629575, 224303171456, 225), (3, 107593840225, 51827050201108, 229), (3, 503214025, 242327533448, 243), (3, 131547663025, 63338609393332, 253), (3, 528270325, 254343774776, 255), (3, 137911963225, 66396742811308, 259)] (sk_cons near410 (sk_cons near411 (sk_cons near417 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 sk_nil))))))))) 4 2088025 1001353444 195 269 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2088025 1001353444 269 NB (by decide +kernel) rfl (by decide)))))

private theorem near426 : Good 4 603439225 289391348428 19 NB :=
  (chkN_sound [] sk_nil 4 603439225 289391348428 19 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 4 174393936025 83634099898804 19 NB :=
  (chkN_sound [] sk_nil 4 174393936025 83634099898804 19 NB (by decide +kernel) rfl (by decide))

private theorem nearLo4 : Good 4 180625 87275188 19 99 :=
  chkN_sound [] sk_nil
    4 180625 87275188 19 99 (by decide +kernel) rfl (by decide)

private theorem near429 : Good 4 52200625 25227646444 19 NB :=
  (chkN_sound [] sk_nil 4 52200625 25227646444 19 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 4 15085980625 7290794939428 19 NB :=
  (chkN_sound [] sk_nil 4 15085980625 7290794939428 19 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 4 4359848400625 2107039742611804 19 NB :=
  (chkN_sound [] sk_nil 4 4359848400625 2107039742611804 19 NB (by decide +kernel) rfl (by decide))

private theorem nearLo6 : Good 4 4515625 2182550188 19 99 :=
  chkN_sound [] sk_nil
    4 4515625 2182550188 19 99 (by decide +kernel) rfl (by decide)

private theorem near433 : Good 4 1305015625 630884971444 19 NB :=
  (chkN_sound [] sk_nil 4 1305015625 630884971444 19 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 4 377149515625 182325884714428 19 NB :=
  (chkN_sound [] sk_nil 4 377149515625 182325884714428 19 NB (by decide +kernel) rfl (by decide))

private theorem nearLo8 : Good 4 112890625 54564425188 19 99 :=
  chkN_sound [] sk_nil
    4 112890625 54564425188 19 99 (by decide +kernel) rfl (by decide)

private theorem near436 : Good 4 32625390625 15772318096444 19 NB :=
  (chkN_sound [] sk_nil 4 32625390625 15772318096444 19 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 4 9428737890625 4558203129089428 19 NB :=
  (chkN_sound [] sk_nil 4 9428737890625 4558203129089428 19 NB (by decide +kernel) rfl (by decide))

private theorem nearLo10 : Good 4 2822265625 1364111300188 19 99 :=
  chkN_sound [] sk_nil
    4 2822265625 1364111300188 19 99 (by decide +kernel) rfl (by decide)

private theorem near439 : Good 4 815634765625 394308146221444 19 NB :=
  (chkN_sound [] sk_nil 4 815634765625 394308146221444 19 NB (by decide +kernel) rfl (by decide))

private theorem nearLo12 : Good 4 70556640625 34102783175188 19 99 :=
  chkN_sound [] sk_nil
    4 70556640625 34102783175188 19 99 (by decide +kernel) rfl (by decide)

private theorem nearLo14 : Good 4 1763916015625 852569580050188 19 99 :=
  chkN_sound [] sk_nil
    4 1763916015625 852569580050188 19 99 (by decide +kernel) rfl (by decide)
set_option maxHeartbeats 2500000 in
private lemma checked {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : 3^5*5^a*17^b*(19*21*23*25) < 10^21) :
    Good 4 (5^a * 17^b) (sigmaPE 3 5 * sigmaPE 5 a * sigmaPE 17 b) 19 (if b = 2 then 99 else NB) := by
  have ha' : a ≤ 15 := by
    by_contra! hn
    have h0 : 3^5*5^16*17^2*(19*21*23*25) ≤ 3^5*5^a*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 5) hn))
        (Nat.pow_le_pow_right (by decide : 0 < 17) hb))
    omega
  interval_cases a
  · have hb' : b ≤ 9 := by
      by_contra! hn
      have h0 : 3^5*5^2*17^10*(19*21*23*25) ≤ 3^5*5^2*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact nearLo2
    · exact good_of_okB (by decide +kernel)
    · exact near425
    · exact good_of_okB (by decide +kernel)
    · exact near426
    · exact good_of_okB (by decide +kernel)
    · exact near427
    · exact good_of_okB (by decide +kernel)
  · have hb' : b ≤ 9 := by
      by_contra! hn
      have h0 : 3^5*5^3*17^10*(19*21*23*25) ≤ 3^5*5^3*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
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
  · have hb' : b ≤ 8 := by
      by_contra! hn
      have h0 : 3^5*5^4*17^9*(19*21*23*25) ≤ 3^5*5^4*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact nearLo4
    · exact good_of_okB (by decide +kernel)
    · exact near429
    · exact good_of_okB (by decide +kernel)
    · exact near430
    · exact good_of_okB (by decide +kernel)
    · exact near431
  · have hb' : b ≤ 7 := by
      by_contra! hn
      have h0 : 3^5*5^5*17^8*(19*21*23*25) ≤ 3^5*5^5*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have hb' : b ≤ 7 := by
      by_contra! hn
      have h0 : 3^5*5^6*17^8*(19*21*23*25) ≤ 3^5*5^6*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact nearLo6
    · exact good_of_okB (by decide +kernel)
    · exact near433
    · exact good_of_okB (by decide +kernel)
    · exact near434
    · exact good_of_okB (by decide +kernel)
  · have hb' : b ≤ 6 := by
      by_contra! hn
      have h0 : 3^5*5^7*17^7*(19*21*23*25) ≤ 3^5*5^7*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have hb' : b ≤ 6 := by
      by_contra! hn
      have h0 : 3^5*5^8*17^7*(19*21*23*25) ≤ 3^5*5^8*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact nearLo8
    · exact good_of_okB (by decide +kernel)
    · exact near436
    · exact good_of_okB (by decide +kernel)
    · exact near437
  · have hb' : b ≤ 5 := by
      by_contra! hn
      have h0 : 3^5*5^9*17^6*(19*21*23*25) ≤ 3^5*5^9*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have hb' : b ≤ 5 := by
      by_contra! hn
      have h0 : 3^5*5^10*17^6*(19*21*23*25) ≤ 3^5*5^10*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact nearLo10
    · exact good_of_okB (by decide +kernel)
    · exact near439
    · exact good_of_okB (by decide +kernel)
  · have hb' : b ≤ 4 := by
      by_contra! hn
      have h0 : 3^5*5^11*17^5*(19*21*23*25) ≤ 3^5*5^11*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have hb' : b ≤ 3 := by
      by_contra! hn
      have h0 : 3^5*5^12*17^4*(19*21*23*25) ≤ 3^5*5^12*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact nearLo12
    · exact good_of_okB (by decide +kernel)
  · have hb' : b ≤ 3 := by
      by_contra! hn
      have h0 : 3^5*5^13*17^4*(19*21*23*25) ≤ 3^5*5^13*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact good_of_okB (by decide +kernel)
    · exact good_of_okB (by decide +kernel)
  · have hb' : b ≤ 2 := by
      by_contra! hn
      have h0 : 3^5*5^14*17^3*(19*21*23*25) ≤ 3^5*5^14*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact nearLo14
  · have hb' : b ≤ 2 := by
      by_contra! hn
      have h0 : 3^5*5^15*17^3*(19*21*23*25) ≤ 3^5*5^15*17^b*(19*21*23*25) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 17) hn))
      omega
    interval_cases b
    · exact good_of_okB (by decide +kernel)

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
    (he : e = 5) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k < 10^21) (hp17 : p = 17) (hcut : b = 2 → r < 99)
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
  have p0 := hp.pos; have r0 := hr.pos; have x0 := hx.pos; have y0 := hy.pos; have z0 := hz.pos
  have lb1 : 19 ≤ r ^ c := le_trans (by omega) (pow_ge_self hr.pos hc)
  have lb2 : 21 ≤ x ^ i := le_trans (by omega) (pow_ge_self hx.pos hi)
  have lb3 : 23 ≤ y ^ j := le_trans (by omega) (pow_ge_self hy.pos hj)
  have lb4 : 25 ≤ z ^ k := le_trans (by omega) (pow_ge_self hz.pos hk)
  have hlow : 3^e*5^a*p^b*(19*21*23*25) < 10^21 := by
    have hh := Nat.mul_le_mul_left (3^e*5^a*p^b) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul lb1 lb2) lb3) lb4)
    exact lt_of_le_of_lt hh (by simpa only [mul_assoc] using hn)
  have hg := checked ha hb (by rw [he,hp17] at hlow; exact hlow)
  have heq : 243 * (5 ^ a * p ^ b) = 3^e * 5^a * p^b := by rw [he, mul_assoc]; rfl
  rw [← hp17] at hg
  have hse : sigmaPE 3 5 = sigmaPE 3 e := by rw [he]
  rw [hse] at hg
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
  refine hg (by positivity) (by rw [heq]; exact hd1) t hD [(r,c),(x,i),(y,j),(z,k)] rfl ?_
    ⟨by omega,hr,hc,fun _ => ?_,hrx,hx,hi,fun _ => ?_,hxy,hy,hj,
      fun _ => ?_,hyz,hz,hk,fun h => absurd rfl h,?_,?_⟩
  · intro w hw
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    subst hw
    change r < (if b = 2 then 99 else NB)
    split
    · exact hcut ‹b = 2›
    · unfold NB
      have hh : r ≤ 3^e*5^a*p^b*r^c*x^i*y^j*z^k := by
        have hr' := pow_ge_self hr.pos hc
        exact hr'.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^e*5^a*p^b)).trans
          ((Nat.le_mul_of_pos_right _ (by positivity : 0 < x^i)).trans
          ((Nat.le_mul_of_pos_right _ (by positivity : 0 < y^j)).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z^k)))))
      exact lt_of_le_of_lt hh hn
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


private lemma bounds {n p r x : ℕ} (hp : p.Prime) (hr : r.Prime) (hx : x.Prime)
    (h11 : 11 ≤ p) (h19 : p < 19) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x)
    (hd : 1215 * p * r * x ∣ n) (hlt : 1215 * p * r * x < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : 475000 ≤ 1215 * p * r ∧ 41 ≤ x := by
  have wh : p = 11 ∨ p = 13 ∨ p = 17 :=
    (by decide : ∀ i ∈ Finset.Ico 11 19, Nat.Prime i → i = 11 ∨ i = 13 ∨ i = 17) p
      (Finset.mem_Ico.mpr ⟨h11,h19⟩) hp
  have hp0 := hp.pos; have hr0 := hr.pos; have hx0 := hx.pos
  have sp : (∑ d ∈ (1215*p).divisors, d) = 2184 * (p+1) := by
    rw [show 1215*p = 3^5 * 5^1 * p^1 by ring,
      sig_mul_pow hp (by rcases wh with rfl|rfl|rfl <;> decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide),
      sigmaPE_succ_eq p 0]
    change 2184 * (1 + p*1) = _
    rw [mul_one,add_comm]
  have sr : (∑ d ∈ (1215*p*r).divisors, d) = 2184 * (p+1) * (r+1) := by
    have hn : ¬ r ∣ 1215 * p := no_prod hr (by
      rw [show 1215 = 3^5 * 5^1 by decide]
      exact no_prod hr (not_dvd_pow hr (by decide) (by omega)) (not_dvd_pow hr (by decide) (by omega)))
      (fun d => (by omega : r ≠ p) ((Nat.prime_dvd_prime_iff_eq hr hp).mp d))
    rw [show 1215*p*r = 1215*p*r^1 by ring, sig_mul_pow hr hn, sp, sigmaPE_succ_eq r 0]
    change _ * (1 + r*1) = _
    rw [mul_one,add_comm 1]
  have sx : (∑ d ∈ (1215*p*r*x).divisors, d) = 2184 * (p+1) * (r+1) * (x+1) := by
    have hn : ¬ x ∣ 1215 * p * r := no_prod hx (no_prod hx (by
      rw [show 1215 = 3^5 * 5^1 by decide]
      exact no_prod hx (not_dvd_pow hx (by decide) (by omega)) (not_dvd_pow hx (by decide) (by omega)))
      (fun d => (by omega : x ≠ p) ((Nat.prime_dvd_prime_iff_eq hx hp).mp d)))
      (fun d => (by omega : x ≠ r) ((Nat.prime_dvd_prime_iff_eq hx hr).mp d))
    rw [show 1215*p*r*x = 1215*p*r*x^1 by ring, sig_mul_pow hx hn, sr, sigmaPE_succ_eq x 0]
    change _ * (1 + x*1) = _
    rw [mul_one,add_comm 1]
  have hj : 1215*p*r ≤ 1215*p*r*x := Nat.le_mul_of_pos_right _ hx0
  have br := def_sig (by positivity : 0 < 1215*p*r) (hdef _ (Nat.mem_properDivisors.mpr
    ⟨(dvd_mul_right _ x).trans hd, lt_of_le_of_lt hj hlt⟩))
  have bx := def_sig (by positivity : 0 < 1215*p*r*x) (hdef _ (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩))
  rw [sr] at br
  rw [sx] at bx
  constructor
  · rcases wh with rfl|rfl|rfl
    · omega
    · omega
    · have := prime_gap hr (a := 20) (b := 23) (by omega) (by decide)
      omega
  · apply prime_gap hx (a := 39) _ (by decide)
    by_contra! h
    have hxr := Nat.mul_le_mul_left r (show x ≤ 38 by omega)
    have hrr := Nat.mul_le_mul_right x (show r ≤ 36 by omega)
    rcases wh with rfl|rfl|rfl <;> nlinarith only [bx,hxr,hrr,h,hrx]

set_option maxHeartbeats 3000000 in
private lemma close { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 11 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 5) (h25 : p < 19) (hcut : p = 17 → 2 ≤ a → b = 2 → r < 99)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) < 10^21)
    (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hw : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  have x17 : 17 ≤ x := prime_gap hx (a := 15) (by omega) (by decide)
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  let A := 3 ^ e * 5 ^ a * p ^ b
  let B := A * r ^ c
  let C := B * x ^ i
  let D := C * y ^ j
  let N := D * z ^ k
  change N.Weird at hw
  change D * z ^ k < 10^21 at hn
  obtain ⟨cA,mA,dA⟩ := initial hp hp1 h25 (by omega : 5 ≤ e) ha hb
  change 13365 ≤ A at mA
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
  have dB : 405 ∣ B := dvd_mul_of_dvd_left dA _
  have dC : 405 ∣ C := dvd_mul_of_dvd_left dB _
  have dD : 405 ∣ D := dvd_mul_of_dvd_left dC _
  have dN : 405 ∣ N := dvd_mul_of_dvd_left dD _
  have nr : ¬ r ∣ A := (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))
  have nx : ¬ x ∣ B := (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))
  have ny : ¬ y ∣ C := (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))
  have nz : ¬ z ∣ D := (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))
  have hn' : D * z < 10 ^ 21 := lt_of_le_of_lt ln hn
  have h0 : 1215 * p ∣ A := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (by rw [he] : 3^5 ∣ 3^e) (dvd_pow_self 5 (by omega : a ≠ 0))) (dvd_pow_self p (by omega : b ≠ 0))
  have h1 : 1215*p*r ∣ B := Nat.mul_dvd_mul h0 (dvd_pow_self r (by omega : c ≠ 0))
  have h2 : 1215*p*r*x ∣ C := Nat.mul_dvd_mul h1 (dvd_pow_self x (by omega : i ≠ 0))
  obtain ⟨hb475,hx41⟩ := bounds hp hr hx hp1 h25 hpr hrx (h2.trans dc)
    (lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < C) h2) (by omega : C < N)) hdef
  have mB : 475000 ≤ B := hb475.trans (Nat.le_of_dvd (by omega) h1)
  have mC : 19475000 ≤ C := (Nat.mul_le_mul mB hx41).trans lc
  have hN : 80000 < N := by omega
  have spec (ha2 : 2 ≤ a) : p = 17 := by
    have hd3 : 3^5 ∣ A := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 5 ≤ e)) _) _
    have hd5 : 25 ∣ A := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 5 ha2) _) _
    have hdp : p ∣ A := dvd_mul_of_dvd_right (dvd_pow_self p (by omega : b ≠ 0)) _
    have hp15 : 15 ≤ p := by
      by_contra! h15
      exact five_once hdef hN (hd3.trans da) hp (hdp.trans da) hp1 h15 (hd5.trans da)
    have := prime_gap hp hp15 (b := 17) (by decide)
    have hh : p ≠ 18 := fun h => (by decide : ¬ Nat.Prime 18) (h ▸ hp)
    omega
  have hnr : 18 * r + 1944 ≤ 7 * A := by
    by_cases big : 100000 ≤ A
    · suffices r < 10000 by omega
      by_contra! hl
      have h1' := (Nat.mul_le_mul big hl).trans lb
      have h2' := (Nat.mul_le_mul h1' (by omega : 10000 ≤ x)).trans lc
      have h3' := (Nat.mul_le_mul h2' (by omega : 10000 ≤ y)).trans ld
      have := Nat.mul_le_mul h3' (by omega : 10000 ≤ z)
      omega
    have ea : a = 1 := by
      by_contra ha'
      have hh := spec (by omega)
      have h3e : 243 ≤ 3^e := by rw [he]; decide
      have := Nat.mul_le_mul (Nat.mul_le_mul h3e (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a)))
        (pow_ge_self hp.pos hb)
      rw [hh] at this
      unfold A at big
      rw [hh] at big
      omega
    have eb : b = 1 := by
      by_contra hb'
      have h3e : 243 ≤ 3^e := by rw [he]; decide
      have hh : 11^2 ≤ p^b := (Nat.pow_le_pow_left hp1 2).trans (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ b))
      have := Nat.mul_le_mul (Nat.mul_le_mul h3e (pow_ge_self (q := 5) (by decide) ha)) hh
      unfold A at big
      omega
    have tailA : Tail A r 4 := by
      have h0 := close_tail (by omega : 0 < N) hw.1 (by omega : 9 ≤ r)
      have h1 := peel hz nz (by omega : 9 ≤ r) (by omega) (by decide) h0
      have h2 := peel hy ny (by omega : 9 ≤ r) (by omega) (by decide) h1
      have h3 := peel hx nx (by omega : 9 ≤ r) (by omega) (by decide) h2
      have h4 := peel hr nr (by omega : 9 ≤ r) (by omega) (by decide) h3
      exact h4
    have hs : (∑ d ∈ A.divisors, d) = 2184 * (1 + p) := by
      unfold A
      rw [he,ea,eb,sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h5 (by omega))),
        sig_mul_pow h5 (by decide), sum_divisors_prime_pow_eq_sigmaPE h3, sigmaPE_succ_eq p 0]
      change 2184 * (1 + p * 1) = _
      rw [mul_one]
    unfold Tail at tailA
    rw [hs] at tailA
    have hA : A = 1215 * p := by unfold A; rw [he,ea,eb,pow_one,pow_one]; rfl
    rw [hA,Nat.mul_sub] at tailA
    have wh : p = 11 ∨ p = 13 ∨ p = 17 :=
      (by decide : ∀ i ∈ Finset.Ico 11 19, Nat.Prime i → i = 11 ∨ i = 13 ∨ i = 17) p
        (Finset.mem_Ico.mpr ⟨hp1,h25⟩) hp
    suffices r < 500 by omega
    rcases wh with hh|hh|hh <;> rw [hh] at tailA <;> omega
  have hnx : x < 130000 := by
    by_contra! hl
    have h1 := (Nat.mul_le_mul mB hl).trans lc
    have h2 := (Nat.mul_le_mul h1 (by omega : 130000 ≤ y)).trans ld
    have := Nat.mul_le_mul h2 (by omega : 130000 ≤ z)
    omega
  have hny : y < 7200000 := by
    by_contra! hl
    have h1 := (Nat.mul_le_mul mC hl).trans ld
    have := Nat.mul_le_mul h1 (by omega : 7200000 ≤ z)
    omega
  have cB : Cov B := advance cA (by omega) dA hr (by omega) nr (by omega)
  have cC : Cov C := advance cB (by omega) dB hx (by omega) nx (by omega)
  have cD : Cov D := advance cC (by omega) dC hy (by omega) ny (by omega)
  have hD : D.Deficient := by
    have hd : D < N := lt_of_lt_of_le (show D < D * z by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < z) (by omega : 0 < D)) ln
    exact hdef D (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,hd⟩)
  by_cases hsix : a = 1 ∨ (p = 17 ∧ b = 1)
  · have h6 : 6 ∣ ∑ d ∈ D.divisors, d := by
      have h := sig_all (e := e) (a := a) (b := b) (c := c) (i := i) (j := j) (k := 0)
        hp hr hx hy hz (by omega) hpr hrx hxy hyz
      simp only [pow_zero, mul_one, sigmaPE] at h
      unfold D C B A
      rw [h]
      have hd : 6 ∣ sigmaPE 3 e * sigmaPE 5 a * sigmaPE p b := by
        rcases hsix with ha1|⟨hp17,hb1⟩
        · rw [ha1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
        · rw [hp17,hb1]; exact dvd_mul_of_dvd_right (by decide) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
    have hlast := last_prime (by omega : 10000 ≤ D) dD hz nz (by omega) h6 hD hw.1
    have cN : Cov N := cov_qlift hz (by omega) nz dD (by omega) cD (by omega) hlast k
    have h6s : 6 ∣ ∑ d ∈ N.divisors, d := by
      unfold N
      rw [sig_mul_pow hz nz]
      exact dvd_mul_of_dvd_left h6 _
    have hs := propsum (by omega : 0 < N)
    have ha' := hw.1
    unfold Nat.Abundant at ha'
    have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
    let t := (∑ d ∈ N.divisors, d) - 2 * N
    have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
      by_cases hi' : 108 ≤ t
      · exact cN t hi' (by unfold t; omega)
      · have hd : 6 ∣ t := Nat.dvd_sub h6s (Nat.mul_dvd_mul_left 2 ((by decide : 3 ∣ 405).trans dN))
        exact small_six dN (by omega) (by omega) hd
    obtain ⟨T,hT,heq⟩ := ht
    exact hw.2 (pseudoperfect_of_complement (by omega) hab hT heq)
  
  have ha2 : 2 ≤ a := by omega
  have hp17 := spec ha2
  have hb2 : 2 ≤ b := by omega
  have largeD : 58809845475 ≤ D := by
    have h0' : 243 ≤ 3^e := by rw [he]; decide
    have h1' : 25 ≤ 5^a := Nat.pow_le_pow_right (by decide : 0 < 5) ha2
    have h2' : 289 ≤ p^b := by rw [hp17]; exact Nat.pow_le_pow_right (by decide : 0 < 17) hb2
    have h3' := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0' h1') h2') (by omega : 19 ≤ r)).trans lb
    have h4' := (Nat.mul_le_mul h3' hx41).trans lc
    exact (Nat.mul_le_mul h4' (by omega : 43 ≤ y)).trans ld
  have hbound : z < 18000000000 := by
    by_contra! hz'
    have := Nat.mul_le_mul largeD hz'
    omega
  have cN : Cov N := advance cD (by omega) dD hz (by omega) nz (by omega)
  have hsig : 2 ∣ ∑ d ∈ N.divisors, d := by
    unfold N D C B A
    rw [sig_all hp hr hx hy hz (by omega) hpr hrx hxy hyz]
    have hd : 2 ∣ sigmaPE 3 e := by rw [he]; decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _) _) _
  have hs := propsum (by omega : 0 < N)
  have ha' := hw.1
  unfold Nat.Abundant at ha'
  have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
  let t := (∑ d ∈ N.divisors, d) - 2 * N
  have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hi' : 108 ≤ t
    · exact cN t hi' (by unfold t; omega)
    have hd : 2025 * p ∣ N := by
      have hd' : 2025 ∣ 3 ^ e * 5 ^ a := Nat.mul_dvd_mul (pow_dvd_pow 3 (by omega : 4 ≤ e))
        (pow_dvd_pow 5 (by omega : 2 ≤ a))
      exact (Nat.mul_dvd_mul hd' (dvd_pow_self p (by omega : b ≠ 0))).trans da
    have ht2 : t ≠ 2 := by
      intro h
      have hg : (∑ d ∈ N.divisors, d) = 2 * N + 2 := by unfold t at h; omega
      exact exclude hp hr hx hy hz hp1 hpr hrx hxy hyz he ha2 hb2 hc hi hj hk hn hp17 (hcut hp17 ha2) hdef hg (by decide)
    exact small_even hp17 hd (by omega) (by omega) (by unfold t; omega) ht2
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

end FiveValuations

open FiveValuations

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3.H1 := by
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
  by_cases h25 : 19 ≤ u
  · let xs := [(3,n.factorization 3),(5,n.factorization 5)]
    let ys := [(u,n.factorization u),(q,n.factorization q),(r,n.factorization r),
        (s,n.factorization s),(t,n.factorization t)]
    have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
      simpa [xs,ys,mul_assoc] using hprod
    apply hclose.1 xs ys
    · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 5 ≤ n.factorization 3; omega, fun _ => he.symm⟩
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
  have hcut (hu17 : u = 17) (ha2 : 2 ≤ n.factorization 5) (hb2 : n.factorization u = 2) : q < 99 := by
    by_contra! h99
    let xs := [(3,n.factorization 3),(5,n.factorization 5),(u,n.factorization u)]
    let ys := [(q,n.factorization q),(r,n.factorization r),
        (s,n.factorization s),(t,n.factorization t)]
    have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
      simpa [xs,ys,mul_assoc] using hprod
    apply hclose.2 xs ys
    · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 5 ≤ n.factorization 3; omega, fun _ => he.symm⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, ha2, by simp⟩
          (List.Forall₂.cons ⟨pu,hu17.symm,by change 2 ≤ n.factorization u; omega,fun _ => hb2.symm⟩ List.Forall₂.nil)), ?_, rfl⟩
      exact ⟨h99, by change 2 < q; omega, pq, oq, eq,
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
  exact close pu pq pr ps pt h11 (by omega) (by omega) (by omega) (by omega)
    he (by omega) hcut (hi 5 (by simp)).2.2 eu eq er es et (by rw [hprod]; exact hn)
    (by rw [hprod]; exact hdef) (by rw [hprod]; exact ⟨ha,hw⟩)
