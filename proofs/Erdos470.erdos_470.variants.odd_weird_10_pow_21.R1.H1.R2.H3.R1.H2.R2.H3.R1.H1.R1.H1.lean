import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H1_R1

/-
Abundancy leaves eight possible ordered prime pairs after 1029.
Lift an interval of divisor subset sums from 1029pq through the five
powers. Two finite deficit checks, one using a unique quotient, handle
the small prefixes. A scaled modular inverse prunes the remaining
search for missing excesses.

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
  ∀ t, 64 ≤ t → t + 64 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 64 ≤ t → t + 64 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 64 ≤ t → t < 64 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 128 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 64 ≤ t → t + 64 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 64 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 64 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 64 ≤ x := by
        have h0 : p * 64 = 64 * p := Nat.mul_comm p 64
        have : p * 64 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 64 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 128) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 64 ≤ t → t < 64 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 128 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 64 && Nat.ble (s - m - 64) iv.2)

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
  (List.range p).all (fun c => (List.range 4).any (fun j => hit ivs (c + p * j)))

private lemma res_ok {p m : ℕ} (hp : p ≤ 59) (l : List ℕ) (hn : nodupBool l = true)
    (hd : ∀ d ∈ l, d ∣ m) (h : resChk p l = true) : Res p m := by
  intro c hc
  have h0 := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  obtain ⟨j,hj,ht⟩ := List.any_eq_true.mp h0
  obtain ⟨R,hR,hs⟩ := hit_ok hn ht
  refine ⟨R, fun d h => hd d (List.mem_toFinset.mp (hR h)),?_,?_⟩
  · have hj2 : j ≤ 3 := Nat.le_of_lt_succ (List.mem_range.mp hj)
    have hb := Nat.mul_le_mul hp hj2
    omega
  · rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

private def Ps : List ℕ := [11,13,17]
private def Pairs : List (ℕ × ℕ) := [(11, 13), (11, 17), (11, 19), (11, 23), (13, 17), (13, 19), (13, 23), (17, 19)]
private def baseL (p : ℕ) : List ℕ := [49,21,7,3,1,p,3*p]

private lemma approximate {p : ℕ} (hp : p ∈ Ps) (j : ℕ) (h : j ≤ 66) :
    ∃ U ⊆ (1029*p).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 5 := by
  have cert : ∀ p ∈ Ps, ∀ i : Fin 67, (subsetSumIvs (baseL p)).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 5)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert p hp ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 5)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hn : ∀ p ∈ Ps, (baseL p).Nodup := by decide
  have hv := validIvs_subsetSumIvs (baseL p) (hn p hp) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ p ∈ Ps, ∀ d ∈ baseL p, (1029*p) % d = 0 ∧ d < 1029*p := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl p hp d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) {p : ℕ} (hpP : p ∈ Ps) (hd : 1029*p ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 6*q + 128 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 64 ≤ t) (ht' : t < 64*q + (64 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 64) / q
  have hj : j ≤ 66 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate hpP j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 64 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 64 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 64) q
    have hm := Nat.mod_lt (t - 64) hp.pos
    unfold j
    omega
  have hupper := Nat.mul_le_mul_left q hhi
  rw [Nat.mul_add, mul_comm q 5] at hupper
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq9 : 9 ≤ q) (hnd : ¬ q ∣ M) {p : ℕ} (hpP : p ∈ Ps) (hd : 1029*p ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hlarge : 975 ≤ M) (hbig : 6 * q + 128 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hpP hd hM hcov hlarge hbig k
    refine cov_lift hq hnd hM (64 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 64 < q * (64 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 64 q
        have := Nat.mod_lt 64 hq.pos
        omega
      have hhi := Nat.mul_div_le 64 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (64 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hpP hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((dvd_mul_of_dvd_left (by decide : 3 ∣ 1029) p).trans hd) hM
      have aux := Nat.mul_le_mul_right ((∑ d ∈ M.properDivisors, d) - 128) hq9
      rw [Nat.mul_sub, Nat.mul_sub] at aux
      have hx := Nat.mul_le_mul_left q (show 128 ≤ ∑ d ∈ M.properDivisors, d by omega)
      have hy := Nat.mul_le_mul_left q h1
      omega

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma root_p {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hnd : ¬ p ∣ 1029)
    (hnd' : ¬ q ∣ 1029*p) (hpQ : (p,q) ∈ Pairs) : Cov (1029*p*q) := by
  have hsum : ∑ d ∈ (1029*p*q).divisors, d = 1600*(1+p)*(1+q) := by
    conv_lhs => rw [show 1029*p*q = 1029*p^1*q^1 by simp]
    rw [sig_mul_pow hq (by simpa only [pow_one] using hnd'),sig_mul_pow hp hnd,
      show 1029 = 3^1*7^3 by decide,sig_mul_pow (by decide) (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    simp [sigmaPE]
  simp only [Pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hpQ
  rcases hpQ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact root_ok (by decide) hsum [49049, 21021, 13377, 11319, 7007, 4459, 3773, 3003, 1911, 1617, 1029, 1001, 637, 539, 429, 343, 273, 231, 147, 143, 91, 77, 49, 39, 33, 21, 13, 11, 7, 3, 1] (by decide +kernel)
  · exact root_ok (by decide) hsum [64141, 27489, 17493, 11319, 9163, 5831, 3927, 3773, 2499, 1617, 1309, 1029, 833, 561, 539, 357, 343, 231, 187, 147, 119, 77, 51, 49, 33, 21, 17, 11, 7, 3, 1] (by decide +kernel)
  · exact root_ok (by decide) hsum [71687, 30723, 19551, 11319, 10241, 6517, 4389, 3773, 2793, 1617, 1463, 1029, 931, 627, 539, 399, 343, 231, 209, 147, 133, 77, 57, 49, 33, 21, 19, 11, 7, 3, 1] (by decide +kernel)
  · exact root_ok (by decide) hsum [86779, 37191, 23667, 12397, 11319, 7889, 5313, 3773, 3381, 1771, 1617, 1127, 1029, 759, 539, 483, 343, 253, 231, 161, 147, 77, 69, 49, 33, 23, 21, 11, 7, 3, 1] (by decide +kernel)
  · exact root_ok (by decide) hsum [75803, 32487, 17493, 13377, 10829, 5831, 4641, 4459, 2499, 1911, 1547, 1029, 833, 663, 637, 357, 343, 273, 221, 147, 119, 91, 51, 49, 39, 21, 17, 13, 7, 3, 1] (by decide +kernel)
  · exact root_ok (by decide) hsum [84721, 36309, 19551, 13377, 12103, 6517, 5187, 4459, 2793, 1911, 1729, 1029, 931, 741, 637, 399, 343, 273, 247, 147, 133, 91, 57, 49, 39, 21, 19, 13, 7, 3, 1] (by decide +kernel)
  · exact root_ok (by decide) hsum [102557, 43953, 23667, 14651, 13377, 7889, 6279, 4459, 3381, 2093, 1911, 1127, 1029, 897, 637, 483, 343, 299, 273, 161, 147, 91, 69, 49, 39, 23, 21, 13, 7, 3, 1] (by decide +kernel)
  · exact root_ok (by decide) hsum [110789, 47481, 19551, 17493, 15827, 6783, 6517, 5831, 2793, 2499, 2261, 1029, 969, 931, 833, 399, 357, 343, 323, 147, 133, 119, 57, 51, 49, 21, 19, 17, 7, 3, 1] (by decide +kernel)

private lemma repeat_step {p m k : ℕ} (hp : p.Prime) (hp₀ : 11 ≤ p) (hp₁ : p ≤ 41)
    (hnd : ¬ p ∣ m) (h3 : 3 ∣ m) (hres : Res p m) (hm : 0 < m)
    (hL : 147147 ≤ m*p^k) (ih : Cov (m*p^k)) : Cov (m*p^(k+1)) := by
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

private def allL (p : ℕ) : List ℕ := [49,21,7,3,1,p,3*p]

private lemma reps {p q : ℕ} (hpQ : (p,q) ∈ Pairs) : Res q (1029*p) ∧ Res p (1029*q) := by
  have hr : ∀ v ∈ Pairs, resChk v.2 (allL v.1) = true ∧ resChk v.1 (allL v.2) = true := by decide +kernel
  have hy : ∀ v ∈ Pairs, v.1 ≤ 59 ∧ v.2 ≤ 59 ∧ nodupBool (allL v.1) = true ∧
      nodupBool (allL v.2) = true ∧ (∀ d ∈ allL v.1, d ∣ 1029*v.1) ∧ (∀ d ∈ allL v.2, d ∣ 1029*v.2) := by decide +kernel
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hy (p,q) hpQ
  exact ⟨res_ok h2 (allL p) h3 h5 (hr (p,q) hpQ).1, res_ok h1 (allL q) h4 h6 (hr (p,q) hpQ).2⟩

private lemma cov_seed {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp0 : 11 ≤ p)
    (hpq : p+2 ≤ q) (hpQ : (p,q) ∈ Pairs) (hnd : ¬ p ∣ 1029) (hnd' : ¬ q ∣ 1029*p)
    (j b : ℕ) (hj : 1 ≤ j) (hb : 1 ≤ b) : Cov (1029*p^j*q^b) := by
  have hQ : q ≤ 41 := (show ∀ v ∈ Pairs, v.2 ≤ 41 by decide) (p,q) hpQ
  obtain ⟨hr1,hr2⟩ := reps hpQ
  have hql : 13 ≤ q := by omega
  have hfirst : ∀ e, 1 ≤ e → Cov (1029*p*q^e) := by
    intro e he
    induction e with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst k; simpa using root_p hp hq hnd hnd' hpQ
      exact repeat_step hq (by omega) hQ hnd' (dvd_mul_of_dvd_left (by decide) _) (hr1)
        (by positivity) (Nat.mul_le_mul (Nat.mul_le_mul_left 1029 hp0)
          (hql.trans (pow_ge_self hq.one_lt.le (by omega)))) (ih (by omega))
  have hsecond : ∀ e, 1 ≤ e → Cov (1029*q^b*p^e) := by
    intro e he
    induction e with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst k; rw [pow_one,mul_right_comm]; exact hfirst b hb
      have hr : Res p (1029*q^b) := by
        intro c hc
        obtain ⟨T,hT,hs⟩ := hr2 c hc
        exact ⟨T,fun d hd => (hT d hd).trans (Nat.mul_dvd_mul_left 1029 (dvd_pow_self q (by omega : b ≠ 0))),hs⟩
      exact repeat_step hp hp0 (by omega) (no_prod hp hnd (not_dvd_pow hp hq (by omega)))
        (dvd_mul_of_dvd_left (by decide) _) hr (by positivity)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 1029 (hql.trans (pow_ge_self hq.one_lt.le hb)))
          (hp0.trans (pow_ge_self hp.one_lt.le (by omega)))) (ih (by omega))
  rw [mul_right_comm]; exact hsecond j hj

private lemma large_prop {M : ℕ} (hd : 1029 ∣ M) (hp : 0 < M) :
    M ≤ 2 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨a,rfl⟩ := hd
  have ha : 0 < a := by omega
  have hsum : ∑ d ∈ (1029 : ℕ).divisors, d = 1600 := by
    rw [show 1029 = 3^1*7^3 by decide,
      sig_mul_pow (by decide) (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  have h := propsum (by decide : 0 < 1029)
  rw [hsum] at h
  have hs : ∑ d ∈ (1029 : ℕ).properDivisors, d = 571 := Nat.add_right_cancel
    (show (∑ d ∈ (1029 : ℕ).properDivisors, d) + 1029 = 571 + 1029 from h)
  have hsub : (1029 : ℕ).properDivisors.image (· * a) ⊆ (1029*a).properDivisors := by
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
    (hk : k ≤ 4) (h : Tail (M * p ^ a) q k) : Tail M q (k+1) := by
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

private def Ds : List ℕ := [2, 5, 6, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 30, 33, 34, 35, 36, 46, 63]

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

private lemma small_cases {N p q : ℕ} (hpQ : (p,q) ∈ Pairs) (hN : 1029*p*q ∣ N)
    (hN0 : N ≠ 0) (t : ℕ) (ht : t < 64)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  let L := fun p q : ℕ => [3*p,3*q,p,q,49,21,7,3,1]
  have hchk : ∀ v ∈ Pairs, ∀ i ∈ Finset.Ico 1 64, i ∉ Ds →
      hit (subsetSumIvs (L v.1 v.2)) i = true := by unfold L; decide +kernel
  have hy : ∀ v ∈ Pairs, nodupBool (L v.1 v.2) = true ∧
      (∀ d ∈ L v.1 v.2, d ∣ 1029*v.1*v.2 ∧ d < 1029*v.1*v.2) := by unfold L; decide +kernel
  obtain ⟨hn,hd⟩ := hy (p,q) hpQ
  obtain ⟨T,hT,h⟩ := hit_ok (l := L p q) hn (hchk (p,q) hpQ t (Finset.mem_Ico.mpr ⟨ht0,ht⟩) hD)
  refine ⟨T,?_,h⟩
  apply Finset.Subset.trans _ (prop_mono hN hN0)
  intro d hdT
  exact Nat.mem_properDivisors.mpr (hd d (List.mem_toFinset.mp (hT hdT)))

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

private lemma unique_small {m s q b : ℕ} (hg : s+32 ≤ 2*m) (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hd : s*sigmaPE q b < 2*(m*q^b)) (h : 2*(m*q^b) < s*sigmaPE q b + 32) :
    q = s / (2*m-s) + 1 := by
  let d := 2*m-s
  have h0 : d+s = 2*m := by unfold d; omega
  have h32 : 32 ≤ d := by unfold d; omega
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

private def Rs : List ℕ := [17, 19, 23, 29, 31, 37, 41]

private def gapChk (p q : ℕ) : Bool :=
  (List.range 5).all fun i => (List.range (5-i)).all fun k =>
    (List.range (5-i-k)).all fun l => Rs.all fun r =>
      let s := 1600 * sigmaPE p (i+1) * sigmaPE q (k+1) * sigmaPE r (l+1)
      let m := 1029*p^(i+1)*q^(k+1)*r^(l+1)
      let t := s / (2*m-s) + 1
      decide (s < 2*m → s+54 ≤ 2*m) &&
        (List.range (5-i-k-l)).all fun n =>
          decide (s*sigmaPE t (n+1) < 2*(m*t^(n+1)) → s*sigmaPE t (n+1) + 32 ≤ 2*(m*t^(n+1)))

private lemma gap_11_13 : gapChk 11 13 = true := by decide +kernel
private lemma gap_11_17 : gapChk 11 17 = true := by decide +kernel
private lemma gap_11_19 : gapChk 11 19 = true := by decide +kernel
private lemma gap_11_23 : gapChk 11 23 = true := by decide +kernel
private lemma gap_13_17 : gapChk 13 17 = true := by decide +kernel
private lemma gap_13_19 : gapChk 13 19 = true := by decide +kernel
private lemma gap_13_23 : gapChk 13 23 = true := by decide +kernel
private lemma gap_17_19 : gapChk 17 19 = true := by decide +kernel

private lemma gaps {p q j b r a : ℕ} (hpQ : (p,q) ∈ Pairs) (hrR : r ∈ Rs)
    (hj : 1 ≤ j) (hb : 1 ≤ b) (ha : 1 ≤ a) (hs : j+b+a ≤ 7)
    (hd : 1600*sigmaPE p j*sigmaPE q b*sigmaPE r a < 2*(1029*p^j*q^b*r^a)) :
    1600*sigmaPE p j*sigmaPE q b*sigmaPE r a + 54 ≤ 2*(1029*p^j*q^b*r^a) ∧
    ∀ x c, 2 ≤ x → 1 ≤ c → j+b+a+c ≤ 8 →
      1600*sigmaPE p j*sigmaPE q b*sigmaPE r a*sigmaPE x c < 2*(1029*p^j*q^b*r^a*x^c) →
      1600*sigmaPE p j*sigmaPE q b*sigmaPE r a*sigmaPE x c + 32 ≤ 2*(1029*p^j*q^b*r^a*x^c) := by
  have hc : gapChk p q = true := by
    simp only [Pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hpQ
    rcases hpQ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact gap_11_13
    · exact gap_11_17
    · exact gap_11_19
    · exact gap_11_23
    · exact gap_13_17
    · exact gap_13_19
    · exact gap_13_23
    · exact gap_17_19
  unfold gapChk at hc
  have hi := List.all_eq_true.mp hc (j-1) (List.mem_range.mpr (by omega))
  have hk := List.all_eq_true.mp hi (b-1) (List.mem_range.mpr (by omega))
  have hl := List.all_eq_true.mp hk (a-1) (List.mem_range.mpr (by omega))
  have hx := List.all_eq_true.mp hl r hrR
  dsimp only at hx
  rw [Nat.sub_add_cancel hj,Nat.sub_add_cancel hb,Nat.sub_add_cancel ha,Bool.and_eq_true] at hx
  have hg := (of_decide_eq_true hx.1) hd
  refine ⟨hg,?_⟩
  intro x c hx2 hc1 hsum hd'
  by_contra! h
  have hu := unique_small (m := 1029*p^j*q^b*r^a) (s := 1600*sigmaPE p j*sigmaPE q b*sigmaPE r a)
    (by omega) hx2 hc1 hd' h
  have hcheck := List.all_eq_true.mp hx.2 (c-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hc1,← hu] at hcheck
  exact h.not_ge (of_decide_eq_true hcheck hd')

private lemma tail_bound {M q k d : ℕ} (h : Tail M q k) (hg : (∑ i ∈ M.divisors, i) + d ≤ 2*M) :
    d*q < 2*M*k := by
  unfold Tail at h
  have hh := Nat.mul_le_mul_right q hg
  rw [Nat.add_mul] at hh
  rw [Nat.mul_sub] at h
  omega

private lemma pair_bound {p j q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp0 : 11 ≤ p) (hpq : p+2 ≤ q)
    (ndp : ¬ p ∣ 1029) (ndq : ¬ q ∣ 1029*p^j)
    (ht : ∀ x : ℕ, 11 ≤ x → x ≤ q+2 → Tail (1029*p^j*q^b) x 3) :
    (p,q) ∈ Pairs ∧ 1600*sigmaPE p j*sigmaPE q b + 150*(p^j*q^b) ≤ 2*(1029*p^j*q^b) := by
  have hS : ∑ d ∈ (1029 : ℕ).divisors, d = 1600 := by
    rw [show 1029 = 3^1*7^3 by decide,sig_mul_pow (by decide) (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  have hp1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 11) hp0 j
  have hq1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 13) (by omega : 13 ≤ q) b
  have h1 := Nat.mul_le_mul hp1.le hq1.le
  norm_num only [Nat.reduceSub] at hp1 hq1 h1
  rw [mul_mul_mul_comm, mul_mul_mul_comm (p^j)] at h1
  have hp22 : p ≤ 22 := by
    have hy := peel hp ndp (by omega : 9 ≤ p) le_rfl (by decide : 4 ≤ 4)
      (peel hq ndq (by omega) (by omega) (by decide : 3 ≤ 4) (ht p hp0 (by omega)))
    have hx := tail_bound (d := 458) hy (by rw [hS])
    omega
  have hq27 : q ≤ 27 := by
    have hy := peel hq ndq (by omega : 9 ≤ q) le_rfl (by decide : 3 ≤ 4) (ht q (by omega) (by omega))
    have hx := tail_bound (d := 298*p^j) hy (by rw [sig_mul_pow hp ndp,hS]; omega)
    by_contra! hh
    have hl := Nat.mul_le_mul_left (298*p^j) hh
    omega
  refine ⟨?_,?_⟩
  · have ht' := ht (q+2) (by omega) le_rfl
    unfold Tail at ht'
    rw [sig_mul_pow hq ndq,sig_mul_pow hp ndp,hS,show q+2-3 = q-1 by omega] at ht'
    have hi := Nat.mul_le_mul (sigmaPE_mul_sub_lt hp.one_lt.le j).le (sigmaPE_mul_sub_lt hq.one_lt.le b).le
    have hL : 2058*(p-1)*(q-1)*(q-1) < 1600*p*q*(q+2) := by
      refine Nat.lt_of_mul_lt_mul_right (show 2058*(p-1)*(q-1)*(q-1)*(p^j*q^b) < 1600*p*q*(q+2)*(p^j*q^b) from ?_)
      calc
        _ = (2*(1029*p^j*q^b)*(q-1)) * ((p-1)*(q-1)) := by ring
        _ < (1600*sigmaPE p j*sigmaPE q b*(q+2))*((p-1)*(q-1)) :=
          Nat.mul_lt_mul_of_pos_right ht' (Nat.mul_pos (by omega) (by omega))
        _ = 1600 * (sigmaPE p j*(p-1)*(sigmaPE q b*(q-1))) * (q+2) := by ring
        _ ≤ 1600 * (p*p^j*(q*q^b)) * (q+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)
        _ = _ := by ring
    have check : ∀ p ∈ Finset.Icc 11 22, Nat.Prime p → 
        ∀ q ∈ Finset.Icc (p+2) 27, Nat.Prime q →
          2058*(p-1)*(q-1)*(q-1) < 1600*p*q*(q+2) → (p,q) ∈ Pairs := by decide +kernel
    exact check p (Finset.mem_Icc.mpr ⟨hp0,hp22⟩) hp q (Finset.mem_Icc.mpr ⟨hpq,hq27⟩) hq hL
  · rw [mul_assoc 1600,mul_assoc 1029]; omega

private lemma bounds {p j q b r a x c t f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hx : x.Prime) (ht : t.Prime) (hp0 : 11 ≤ p)
    (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrx : r+2 ≤ x) (hxt : x+2 ≤ t)
    (hj : 1 ≤ j) (hb : 1 ≤ b) (ha : 1 ≤ a) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (ndp : ¬ p ∣ 1029) (ndq : ¬ q ∣ 1029*p^j) (nd1 : ¬ r ∣ 1029*p^j*q^b) (nd2 : ¬ x ∣ 1029*p^j*q^b*r^a)
    (nd3 : ¬ t ∣ 1029*p^j*q^b*r^a*x^c)
    (hn : 1029*p^j*q^b*r^a*x^c*t^f < NB)
    (hd1 : 1600*sigmaPE p j*sigmaPE q b*sigmaPE r a < 2*(1029*p^j*q^b*r^a))
    (hd2 : 1600*sigmaPE p j*sigmaPE q b*sigmaPE r a*sigmaPE x c < 2*(1029*p^j*q^b*r^a*x^c))
    (haN : (1029*p^j*q^b*r^a*x^c*t^f).Abundant) :
    (p,q) ∈ Pairs ∧ r ≤ 41 ∧ 2*(6*x+128) ≤ (1029*p^j*q^b*r^a) ∧
      2*(6*t+128) ≤ (1029*p^j*q^b*r^a*x^c) := by
  have hS : ∑ i ∈ (1029*p^j*q^b).divisors, i = 1600*sigmaPE p j*sigmaPE q b := by
    rw [sig_mul_pow hq ndq,sig_mul_pow hp ndp,show 1029 = 3^1*7^3 by decide,
      sig_mul_pow (by decide) (by decide),sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  have hm : 1029*11^(j+b+a) ≤ 1029*p^j*q^b*r^a := by
    simp only [pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hp0 _) (Nat.mul_le_mul
      (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)))
  have hm' := Nat.mul_le_mul_left 1029 (Nat.pow_le_pow_right (by decide : 0 < 11) (show 3 ≤ j+b+a by omega))
  have h0 : 0 < 1029*p^j*q^b*r^a*x^c*t^f := by
    have := hp.pos; have := hq.pos; have := hr.pos; have := hx.pos; have := ht.pos
    positivity
  have upper (y : ℕ) (hy : 11 ≤ y) (hyt : y ≤ t) : Tail (1029*p^j*q^b*r^a*x^c) y 1 :=
    peel ht nd3 (by omega) hyt (by decide : 0 ≤ 4) (close_tail h0 haN (by omega))
  have hy (y : ℕ) (hy : 11 ≤ y) (hyr : y ≤ r) : Tail (1029*p^j*q^b) y 3 :=
    peel hr nd1 (by omega) hyr (by decide : 2 ≤ 4)
      (peel hx nd2 (by omega) (by omega) (by decide : 1 ≤ 4) (upper y hy (by omega)))
  obtain ⟨hpQ,hg⟩ := pair_bound hp hq hp0 hpq ndp ndq (fun y h1 h2 => hy y h1 (by omega))
  have h41 : r ≤ 41 := by
    have hu := tail_bound (d := 150*(p^j*q^b)) (hy r (by omega) le_rfl) (by rw [hS]; exact hg)
    rw [mul_assoc 1029] at hu
    by_contra! hh
    have hl := Nat.mul_le_mul_left (150*(p^j*q^b)) hh
    omega
  have hrR : r ∈ Rs := (show ∀ r ∈ Finset.Icc 15 41, Nat.Prime r → r ∈ Rs by decide +kernel)
    r (Finset.mem_Icc.mpr ⟨by omega,h41⟩) hr
  refine ⟨hpQ,h41,?_,?_⟩
  · by_cases hs : 1029*p^j*q^b*r^a < 1000000000
    · have hsum : j+b+a ≤ 7 := by
        by_contra! hh
        have := Nat.mul_le_mul_left 1029 (Nat.pow_le_pow_right (by decide : 0 < 11) hh)
        omega
      have hY := peel hx nd2 (by omega : 9 ≤ x) le_rfl (by decide : 1 ≤ 4) (upper x (by omega) (by omega))
      have hgap := (gaps hpQ hrR hj hb ha hsum hd1).1
      have := tail_bound (d := 54) hY (by rw [sig_mul_pow hr nd1,hS]; exact hgap)
      omega
    · by_contra! hh
      have h1 : 1000000 ≤ x := by omega
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_not_gt hs) (h1.trans (pow_ge_self hx.one_lt.le hc)))
        ((show 1000000 ≤ t by omega).trans (pow_ge_self ht.one_lt.le hf))
      exact hn.not_ge h2
  · by_cases hs : 1029*p^j*q^b*r^a*x^c < 110000000000
    · have hsum : j+b+a+c ≤ 8 := by
        by_contra! hh
        have h1 := Nat.mul_le_mul_left 1029 (Nat.pow_le_pow_right (by decide : 0 < 11) hh)
        have h2 := Nat.mul_le_mul hm (Nat.pow_le_pow_left (show 11 ≤ x by omega) c)
        rw [pow_add _ (j+b+a),← mul_assoc] at h1
        omega
      have hgap := (gaps hpQ hrR hj hb ha (by omega) hd1).2 x c hx.two_le hc hsum hd2
      have := tail_bound (d := 32) (upper t (by omega) le_rfl)
        (by rw [sig_mul_pow hx nd2,sig_mul_pow hr nd1,hS]; exact hgap)
      have := Nat.le_mul_of_pos_right (1029*p^j*q^b*r^a) (pow_pos hx.pos c)
      omega
    · have := Nat.mul_le_mul (Nat.le_of_not_gt hs) (pow_ge_self ht.one_lt.le hf)
      unfold NB at hn
      omega

private theorem near0 : Good 2 7758129379 44692992000 25 NB :=
  (chkN_sound [] sk_nil 2 7758129379 44692992000 25 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 3 637637 3513600 15 NB :=
  (good_split (chkN_sound [(2, 7758129379, 44692992000, 25)] (sk_cons near0 sk_nil) 3 637637 3513600 15 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 637637 3513600 25 NB (by decide +kernel) rfl (by decide)))

private theorem near2 : Good 3 107760653 594067200 15 NB :=
  (chkN_sound [] sk_nil 3 107760653 594067200 15 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 3 18211550357 100397625600 15 NB :=
  (chkN_sound [] sk_nil 3 18211550357 100397625600 15 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 3 1185367183 6584244800 15 NB :=
  (chkN_sound [] sk_nil 3 1185367183 6584244800 15 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 3 77154077 428659200 15 NB :=
  (chkN_sound [] sk_nil 3 77154077 428659200 15 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 3 13039039013 72476198400 15 NB :=
  (chkN_sound [] sk_nil 3 13039039013 72476198400 15 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 3 65284219 360752000 15 NB :=
  (chkN_sound [] sk_nil 3 65284219 360752000 15 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 3 848694847 4715544000 15 NB :=
  (chkN_sound [] sk_nil 3 848694847 4715544000 15 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 3 11033033011 61327840000 15 NB :=
  (chkN_sound [] sk_nil 3 11033033011 61327840000 15 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 3 7899390499 43651260800 15 NB :=
  (chkN_sound [] sk_nil 3 7899390499 43651260800 15 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 3 64141 345600 19 NB :=
  (chkN_sound [] sk_nil 3 64141 345600 19 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 3 1090397 5894400 19 NB :=
  (chkN_sound [] sk_nil 3 1090397 5894400 19 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 3 18536749 100224000 19 NB :=
  (chkN_sound [] sk_nil 3 18536749 100224000 19 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 3 315124733 1703827200 19 NB :=
  (chkN_sound [] sk_nil 3 315124733 1703827200 19 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 3 11994367 65329600 19 NB :=
  (chkN_sound [] sk_nil 3 11994367 65329600 19 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 3 3466372063 18884084800 19 NB :=
  (chkN_sound [] sk_nil 3 3466372063 18884084800 19 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 3 7761061 42163200 19 NB :=
  (chkN_sound [] sk_nil 3 7761061 42163200 19 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 3 131938037 719116800 19 NB :=
  (chkN_sound [] sk_nil 3 131938037 719116800 19 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 3 2242946629 12227328000 19 NB :=
  (chkN_sound [] sk_nil 3 2242946629 12227328000 19 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 3 38130092693 207866918400 19 NB :=
  (chkN_sound [] sk_nil 3 38130092693 207866918400 19 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 3 85371671 463824000 19 NB :=
  (chkN_sound [] sk_nil 3 85371671 463824000 19 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 3 1451318407 7910776000 19 NB :=
  (chkN_sound [] sk_nil 3 1451318407 7910776000 19 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 3 10329972191 56123049600 19 NB :=
  (chkN_sound [] sk_nil 3 10329972191 56123049600 19 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 3 71687 384000 21 NB :=
  (chkN_sound [] sk_nil 3 71687 384000 21 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 3 1362053 7315200 21 NB :=
  (chkN_sound [] sk_nil 3 1362053 7315200 21 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 3 25879007 139008000 21 NB :=
  (chkN_sound [] sk_nil 3 25879007 139008000 21 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 3 491701133 2641171200 21 NB :=
  (chkN_sound [] sk_nil 3 491701133 2641171200 21 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 3 8674127 46848000 21 NB :=
  (chkN_sound [] sk_nil 3 8674127 46848000 21 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 3 164808413 892454400 21 NB :=
  (chkN_sound [] sk_nil 3 164808413 892454400 21 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 3 3131359847 16958976000 21 NB :=
  (chkN_sound [] sk_nil 3 3131359847 16958976000 21 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 3 95415397 515360000 21 NB :=
  (chkN_sound [] sk_nil 3 95415397 515360000 21 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 3 1812892543 9817608000 21 NB :=
  (chkN_sound [] sk_nil 3 1812892543 9817608000 21 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 3 34444958317 186560320000 21 NB :=
  (chkN_sound [] sk_nil 3 34444958317 186560320000 21 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 3 11545263037 62358944000 21 NB :=
  (chkN_sound [] sk_nil 3 11545263037 62358944000 21 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 3 86779 460800 25 NB :=
  (chkN_sound [] sk_nil 3 86779 460800 25 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 3 45906091 244224000 25 NB :=
  (chkN_sound [] sk_nil 3 45906091 244224000 25 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 3 1055840093 5617171200 25 NB :=
  (chkN_sound [] sk_nil 3 1055840093 5617171200 25 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 3 11614241023 62256980800 25 NB :=
  (chkN_sound [] sk_nil 3 11614241023 62256980800 25 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 3 10500259 56217600 25 NB :=
  (chkN_sound [] sk_nil 3 10500259 56217600 25 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 3 5554637011 29795328000 25 NB :=
  (chkN_sound [] sk_nil 3 5554637011 29795328000 25 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 3 115502849 618432000 25 NB :=
  (chkN_sound [] sk_nil 3 115502849 618432000 25 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 3 2656565527 14249704000 25 NB :=
  (chkN_sound [] sk_nil 3 2656565527 14249704000 25 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 3 13975844729 74830732800 25 NB :=
  (chkN_sound [] sk_nil 3 13975844729 74830732800 25 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 3 1288651 6876800 19 NB :=
  (chkN_sound [] sk_nil 3 1288651 6876800 19 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 3 372420139 1987798400 19 NB :=
  (chkN_sound [] sk_nil 3 372420139 1987798400 19 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 3 985439 5270400 19 NB :=
  (chkN_sound [] sk_nil 3 985439 5270400 19 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 3 16752463 89889600 19 NB :=
  (chkN_sound [] sk_nil 3 16752463 89889600 19 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 3 284791871 1528416000 19 NB :=
  (chkN_sound [] sk_nil 3 284791871 1528416000 19 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 3 4841461807 25983364800 19 NB :=
  (chkN_sound [] sk_nil 3 4841461807 25983364800 19 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 3 166539191 891100800 19 NB :=
  (chkN_sound [] sk_nil 3 166539191 891100800 19 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 3 2831166247 15198219200 19 NB :=
  (chkN_sound [] sk_nil 3 2831166247 15198219200 19 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 3 48129826199 258419232000 19 NB :=
  (chkN_sound [] sk_nil 3 48129826199 258419232000 19 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 3 84721 448000 21 NB :=
  (chkN_sound [] sk_nil 3 84721 448000 21 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 3 30584281 162176000 21 NB :=
  (chkN_sound [] sk_nil 3 30584281 162176000 21 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 3 581101339 3081366400 21 NB :=
  (chkN_sound [] sk_nil 3 581101339 3081366400 21 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 3 1101373 5856000 21 NB :=
  (chkN_sound [] sk_nil 3 1101373 5856000 21 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 3 20926087 111556800 21 NB :=
  (chkN_sound [] sk_nil 3 20926087 111556800 21 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 3 397595653 2119872000 21 NB :=
  (chkN_sound [] sk_nil 3 397595653 2119872000 21 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 3 7554317407 40277860800 21 NB :=
  (chkN_sound [] sk_nil 3 7554317407 40277860800 21 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 3 14317849 76160000 21 NB :=
  (chkN_sound [] sk_nil 3 14317849 76160000 21 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 3 5168743489 27569920000 21 NB :=
  (chkN_sound [] sk_nil 3 5168743489 27569920000 21 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 3 186132037 990112000 21 NB :=
  (chkN_sound [] sk_nil 3 186132037 990112000 21 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 3 3536508703 18861633600 21 NB :=
  (chkN_sound [] sk_nil 3 3536508703 18861633600 21 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 3 67193665357 358420544000 21 NB :=
  (chkN_sound [] sk_nil 3 67193665357 358420544000 21 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 3 31456314253 167329376000 21 NB :=
  (chkN_sound [] sk_nil 3 31456314253 167329376000 21 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 3 1247811019 6553366400 25 NB :=
  (chkN_sound [] sk_nil 3 1247811019 6553366400 25 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 3 1333241 7027200 25 NB :=
  (chkN_sound [] sk_nil 3 1333241 7027200 25 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 3 705284489 3724416000 25 NB :=
  (chkN_sound [] sk_nil 3 705284489 3724416000 25 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 3 16221543247 85661860800 25 NB :=
  (chkN_sound [] sk_nil 3 16221543247 85661860800 25 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 3 225317729 1188134400 25 NB :=
  (chkN_sound [] sk_nil 3 225317729 1188134400 25 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 3 5182307767 27376596800 25 NB :=
  (chkN_sound [] sk_nil 3 5182307767 27376596800 25 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 3 110789 576000 21 NB :=
  (chkN_sound [] sk_nil 3 110789 576000 21 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 3 2104991 10972800 21 NB :=
  (chkN_sound [] sk_nil 3 2104991 10972800 21 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 3 39994829 208512000 21 NB :=
  (chkN_sound [] sk_nil 3 39994829 208512000 21 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 3 759901751 3961756800 21 NB :=
  (chkN_sound [] sk_nil 3 759901751 3961756800 21 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 3 1883413 9824000 21 NB :=
  (chkN_sound [] sk_nil 3 1883413 9824000 21 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 3 35784847 187147200 21 NB :=
  (chkN_sound [] sk_nil 3 35784847 187147200 21 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 3 679912093 3556288000 21 NB :=
  (chkN_sound [] sk_nil 3 679912093 3556288000 21 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 3 12918329767 67569963200 21 NB :=
  (chkN_sound [] sk_nil 3 12918329767 67569963200 21 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 3 32018021 167040000 21 NB :=
  (chkN_sound [] sk_nil 3 32018021 167040000 21 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 3 608342399 3182112000 21 NB :=
  (chkN_sound [] sk_nil 3 608342399 3182112000 21 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 3 11558505581 60468480000 21 NB :=
  (chkN_sound [] sk_nil 3 11558505581 60468480000 21 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 3 544306357 2839712000 21 NB :=
  (chkN_sound [] sk_nil 3 544306357 2839712000 21 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 3 10341820783 54096513600 21 NB :=
  (chkN_sound [] sk_nil 3 10341820783 54096513600 21 NB (by decide +kernel) rfl (by decide))

private lemma v_11_13_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^1*13^b)*4845 < 10^21) :
    Good 3 (343*11^1*13^b) (1600 * sigmaPE 11 1 * sigmaPE 13 b) 15 NB := by
  have hu : b ≤ 11 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 13) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact near1
  · exact good_of_okB (by decide +kernel)
  · exact near2
  · exact good_of_okB (by decide +kernel)
  · exact near3
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_13_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^2*13^b)*4845 < 10^21) :
    Good 3 (343*11^2*13^b) (1600 * sigmaPE 11 2 * sigmaPE 13 b) 15 NB := by
  have hu : b ≤ 10 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 13) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact near4
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_13_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^3*13^b)*4845 < 10^21) :
    Good 3 (343*11^3*13^b) (1600 * sigmaPE 11 3 * sigmaPE 13 b) 15 NB := by
  have hu : b ≤ 10 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 13) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact near5
  · exact good_of_okB (by decide +kernel)
  · exact near6
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_13_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^4*13^b)*4845 < 10^21) :
    Good 3 (343*11^4*13^b) (1600 * sigmaPE 11 4 * sigmaPE 13 b) 15 NB := by
  have hu : b ≤ 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 13) hh
    omega
  interval_cases b
  · exact near7
  · exact near8
  · exact near9
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_13_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^5*13^b)*4845 < 10^21) :
    Good 3 (343*11^5*13^b) (1600 * sigmaPE 11 5 * sigmaPE 13 b) 15 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 13) hh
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

private lemma v_11_13_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^6*13^b)*4845 < 10^21) :
    Good 3 (343*11^6*13^b) (1600 * sigmaPE 11 6 * sigmaPE 13 b) 15 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 13) hh
    omega
  interval_cases b
  · exact near10
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_13_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^7*13^b)*4845 < 10^21) :
    Good 3 (343*11^7*13^b) (1600 * sigmaPE 11 7 * sigmaPE 13 b) 15 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 13) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_13_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^8*13^b)*4845 < 10^21) :
    Good 3 (343*11^8*13^b) (1600 * sigmaPE 11 8 * sigmaPE 13 b) 15 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 13) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_13_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^9*13^b)*4845 < 10^21) :
    Good 3 (343*11^9*13^b) (1600 * sigmaPE 11 9 * sigmaPE 13 b) 15 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 13) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_13_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^10*13^b)*4845 < 10^21) :
    Good 3 (343*11^10*13^b) (1600 * sigmaPE 11 10 * sigmaPE 13 b) 15 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 13) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_13_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^11*13^b)*4845 < 10^21) :
    Good 3 (343*11^11*13^b) (1600 * sigmaPE 11 11 * sigmaPE 13 b) 15 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 13) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_13_12 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^12*13^b)*4845 < 10^21) :
    Good 3 (343*11^12*13^b) (1600 * sigmaPE 11 12 * sigmaPE 13 b) 15 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 13) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_11_17_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^1*17^b)*9177 < 10^21) :
    Good 3 (343*11^1*17^b) (1600 * sigmaPE 11 1 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 10 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact near11
  · exact near12
  · exact near13
  · exact near14
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_17_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^2*17^b)*9177 < 10^21) :
    Good 3 (343*11^2*17^b) (1600 * sigmaPE 11 2 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact near15
  · exact good_of_okB (by decide +kernel)
  · exact near16
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_17_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^3*17^b)*9177 < 10^21) :
    Good 3 (343*11^3*17^b) (1600 * sigmaPE 11 3 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact near17
  · exact near18
  · exact near19
  · exact near20
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_17_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^4*17^b)*9177 < 10^21) :
    Good 3 (343*11^4*17^b) (1600 * sigmaPE 11 4 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact near21
  · exact near22
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_17_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^5*17^b)*9177 < 10^21) :
    Good 3 (343*11^5*17^b) (1600 * sigmaPE 11 5 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 7 := by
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

private lemma v_11_17_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^6*17^b)*9177 < 10^21) :
    Good 3 (343*11^6*17^b) (1600 * sigmaPE 11 6 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact near23
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_17_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^7*17^b)*9177 < 10^21) :
    Good 3 (343*11^7*17^b) (1600 * sigmaPE 11 7 * sigmaPE 17 b) 19 NB := by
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

private lemma v_11_17_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^8*17^b)*9177 < 10^21) :
    Good 3 (343*11^8*17^b) (1600 * sigmaPE 11 8 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_17_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^9*17^b)*9177 < 10^21) :
    Good 3 (343*11^9*17^b) (1600 * sigmaPE 11 9 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_17_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^10*17^b)*9177 < 10^21) :
    Good 3 (343*11^10*17^b) (1600 * sigmaPE 11 10 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_17_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^11*17^b)*9177 < 10^21) :
    Good 3 (343*11^11*17^b) (1600 * sigmaPE 11 11 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_17_12 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^12*17^b)*9177 < 10^21) :
    Good 3 (343*11^12*17^b) (1600 * sigmaPE 11 12 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_11_19_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^1*19^b)*12075 < 10^21) :
    Good 3 (343*11^1*19^b) (1600 * sigmaPE 11 1 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 10 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near24
  · exact near25
  · exact near26
  · exact near27
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_19_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^2*19^b)*12075 < 10^21) :
    Good 3 (343*11^2*19^b) (1600 * sigmaPE 11 2 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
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

private lemma v_11_19_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^3*19^b)*12075 < 10^21) :
    Good 3 (343*11^3*19^b) (1600 * sigmaPE 11 3 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near28
  · exact near29
  · exact near30
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_19_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^4*19^b)*12075 < 10^21) :
    Good 3 (343*11^4*19^b) (1600 * sigmaPE 11 4 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near31
  · exact near32
  · exact near33
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_19_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^5*19^b)*12075 < 10^21) :
    Good 3 (343*11^5*19^b) (1600 * sigmaPE 11 5 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_19_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^6*19^b)*12075 < 10^21) :
    Good 3 (343*11^6*19^b) (1600 * sigmaPE 11 6 * sigmaPE 19 b) 21 NB := by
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

private lemma v_11_19_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^7*19^b)*12075 < 10^21) :
    Good 3 (343*11^7*19^b) (1600 * sigmaPE 11 7 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_19_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^8*19^b)*12075 < 10^21) :
    Good 3 (343*11^8*19^b) (1600 * sigmaPE 11 8 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_19_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^9*19^b)*12075 < 10^21) :
    Good 3 (343*11^9*19^b) (1600 * sigmaPE 11 9 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_19_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^10*19^b)*12075 < 10^21) :
    Good 3 (343*11^10*19^b) (1600 * sigmaPE 11 10 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_19_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^11*19^b)*12075 < 10^21) :
    Good 3 (343*11^11*19^b) (1600 * sigmaPE 11 11 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_11_19_12 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^12*19^b)*12075 < 10^21) :
    Good 3 (343*11^12*19^b) (1600 * sigmaPE 11 12 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_11_23_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^1*23^b)*19575 < 10^21) :
    Good 3 (343*11^1*23^b) (1600 * sigmaPE 11 1 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact near35
  · exact good_of_okB (by decide +kernel)
  · exact near36
  · exact near37
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_23_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^2*23^b)*19575 < 10^21) :
    Good 3 (343*11^2*23^b) (1600 * sigmaPE 11 2 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact near38
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_23_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^3*23^b)*19575 < 10^21) :
    Good 3 (343*11^3*23^b) (1600 * sigmaPE 11 3 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact near39
  · exact good_of_okB (by decide +kernel)
  · exact near40
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_23_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^4*23^b)*19575 < 10^21) :
    Good 3 (343*11^4*23^b) (1600 * sigmaPE 11 4 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact near41
  · exact near42
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_23_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^5*23^b)*19575 < 10^21) :
    Good 3 (343*11^5*23^b) (1600 * sigmaPE 11 5 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_23_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^6*23^b)*19575 < 10^21) :
    Good 3 (343*11^6*23^b) (1600 * sigmaPE 11 6 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact near43
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_23_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^7*23^b)*19575 < 10^21) :
    Good 3 (343*11^7*23^b) (1600 * sigmaPE 11 7 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_23_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^8*23^b)*19575 < 10^21) :
    Good 3 (343*11^8*23^b) (1600 * sigmaPE 11 8 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_23_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^9*23^b)*19575 < 10^21) :
    Good 3 (343*11^9*23^b) (1600 * sigmaPE 11 9 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_23_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^10*23^b)*19575 < 10^21) :
    Good 3 (343*11^10*23^b) (1600 * sigmaPE 11 10 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_11_23_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*11^11*23^b)*19575 < 10^21) :
    Good 3 (343*11^11*23^b) (1600 * sigmaPE 11 11 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_13_17_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^1*17^b)*9177 < 10^21) :
    Good 3 (343*13^1*17^b) (1600 * sigmaPE 13 1 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 10 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact near44
  · exact good_of_okB (by decide +kernel)
  · exact near45
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_17_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^2*17^b)*9177 < 10^21) :
    Good 3 (343*13^2*17^b) (1600 * sigmaPE 13 2 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact near46
  · exact near47
  · exact near48
  · exact near49
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_17_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^3*17^b)*9177 < 10^21) :
    Good 3 (343*13^3*17^b) (1600 * sigmaPE 13 3 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 8 := by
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

private lemma v_13_17_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^4*17^b)*9177 < 10^21) :
    Good 3 (343*13^4*17^b) (1600 * sigmaPE 13 4 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact near50
  · exact near51
  · exact near52
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_17_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^5*17^b)*9177 < 10^21) :
    Good 3 (343*13^5*17^b) (1600 * sigmaPE 13 5 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 6 := by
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

private lemma v_13_17_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^6*17^b)*9177 < 10^21) :
    Good 3 (343*13^6*17^b) (1600 * sigmaPE 13 6 * sigmaPE 17 b) 19 NB := by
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

private lemma v_13_17_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^7*17^b)*9177 < 10^21) :
    Good 3 (343*13^7*17^b) (1600 * sigmaPE 13 7 * sigmaPE 17 b) 19 NB := by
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

private lemma v_13_17_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^8*17^b)*9177 < 10^21) :
    Good 3 (343*13^8*17^b) (1600 * sigmaPE 13 8 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_17_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^9*17^b)*9177 < 10^21) :
    Good 3 (343*13^9*17^b) (1600 * sigmaPE 13 9 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_17_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^10*17^b)*9177 < 10^21) :
    Good 3 (343*13^10*17^b) (1600 * sigmaPE 13 10 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_17_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^11*17^b)*9177 < 10^21) :
    Good 3 (343*13^11*17^b) (1600 * sigmaPE 13 11 * sigmaPE 17 b) 19 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_13_19_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^1*19^b)*12075 < 10^21) :
    Good 3 (343*13^1*19^b) (1600 * sigmaPE 13 1 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 10 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near53
  · exact good_of_okB (by decide +kernel)
  · exact near54
  · exact near55
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_19_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^2*19^b)*12075 < 10^21) :
    Good 3 (343*13^2*19^b) (1600 * sigmaPE 13 2 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near56
  · exact near57
  · exact near58
  · exact near59
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_19_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^3*19^b)*12075 < 10^21) :
    Good 3 (343*13^3*19^b) (1600 * sigmaPE 13 3 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near60
  · exact good_of_okB (by decide +kernel)
  · exact near61
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_19_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^4*19^b)*12075 < 10^21) :
    Good 3 (343*13^4*19^b) (1600 * sigmaPE 13 4 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near62
  · exact near63
  · exact near64
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_19_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^5*19^b)*12075 < 10^21) :
    Good 3 (343*13^5*19^b) (1600 * sigmaPE 13 5 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_19_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^6*19^b)*12075 < 10^21) :
    Good 3 (343*13^6*19^b) (1600 * sigmaPE 13 6 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near65
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_19_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^7*19^b)*12075 < 10^21) :
    Good 3 (343*13^7*19^b) (1600 * sigmaPE 13 7 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_19_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^8*19^b)*12075 < 10^21) :
    Good 3 (343*13^8*19^b) (1600 * sigmaPE 13 8 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_19_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^9*19^b)*12075 < 10^21) :
    Good 3 (343*13^9*19^b) (1600 * sigmaPE 13 9 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_19_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^10*19^b)*12075 < 10^21) :
    Good 3 (343*13^10*19^b) (1600 * sigmaPE 13 10 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_19_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^11*19^b)*12075 < 10^21) :
    Good 3 (343*13^11*19^b) (1600 * sigmaPE 13 11 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_13_23_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^1*23^b)*19575 < 10^21) :
    Good 3 (343*13^1*23^b) (1600 * sigmaPE 13 1 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact near66
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_23_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^2*23^b)*19575 < 10^21) :
    Good 3 (343*13^2*23^b) (1600 * sigmaPE 13 2 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact near67
  · exact good_of_okB (by decide +kernel)
  · exact near68
  · exact near69
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_23_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^3*23^b)*19575 < 10^21) :
    Good 3 (343*13^3*23^b) (1600 * sigmaPE 13 3 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_23_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^4*23^b)*19575 < 10^21) :
    Good 3 (343*13^4*23^b) (1600 * sigmaPE 13 4 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact near70
  · exact near71
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_23_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^5*23^b)*19575 < 10^21) :
    Good 3 (343*13^5*23^b) (1600 * sigmaPE 13 5 * sigmaPE 23 b) 25 NB := by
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

private lemma v_13_23_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^6*23^b)*19575 < 10^21) :
    Good 3 (343*13^6*23^b) (1600 * sigmaPE 13 6 * sigmaPE 23 b) 25 NB := by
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

private lemma v_13_23_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^7*23^b)*19575 < 10^21) :
    Good 3 (343*13^7*23^b) (1600 * sigmaPE 13 7 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_23_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^8*23^b)*19575 < 10^21) :
    Good 3 (343*13^8*23^b) (1600 * sigmaPE 13 8 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_23_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^9*23^b)*19575 < 10^21) :
    Good 3 (343*13^9*23^b) (1600 * sigmaPE 13 9 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_13_23_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^10*23^b)*19575 < 10^21) :
    Good 3 (343*13^10*23^b) (1600 * sigmaPE 13 10 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_13_23_11 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*13^11*23^b)*19575 < 10^21) :
    Good 3 (343*13^11*23^b) (1600 * sigmaPE 13 11 * sigmaPE 23 b) 25 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 23) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma v_17_19_1 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*17^1*19^b)*12075 < 10^21) :
    Good 3 (343*17^1*19^b) (1600 * sigmaPE 17 1 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near72
  · exact near73
  · exact near74
  · exact near75
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_19_2 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*17^2*19^b)*12075 < 10^21) :
    Good 3 (343*17^2*19^b) (1600 * sigmaPE 17 2 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near76
  · exact near77
  · exact near78
  · exact near79
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_19_3 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*17^3*19^b)*12075 < 10^21) :
    Good 3 (343*17^3*19^b) (1600 * sigmaPE 17 3 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near80
  · exact near81
  · exact near82
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_19_4 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*17^4*19^b)*12075 < 10^21) :
    Good 3 (343*17^4*19^b) (1600 * sigmaPE 17 4 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact near83
  · exact near84
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_19_5 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*17^5*19^b)*12075 < 10^21) :
    Good 3 (343*17^5*19^b) (1600 * sigmaPE 17 5 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 6 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_19_6 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*17^6*19^b)*12075 < 10^21) :
    Good 3 (343*17^6*19^b) (1600 * sigmaPE 17 6 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_19_7 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*17^7*19^b)*12075 < 10^21) :
    Good 3 (343*17^7*19^b) (1600 * sigmaPE 17 7 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_19_8 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*17^8*19^b)*12075 < 10^21) :
    Good 3 (343*17^8*19^b) (1600 * sigmaPE 17 8 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_19_9 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*17^9*19^b)*12075 < 10^21) :
    Good 3 (343*17^9*19^b) (1600 * sigmaPE 17 9 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)
  · exact good_of_okB (by decide +kernel)

private lemma v_17_19_10 {b : ℕ} (hb : 1 ≤ b) (hn : 3*(343*17^10*19^b)*12075 < 10^21) :
    Good 3 (343*17^10*19^b) (1600 * sigmaPE 17 10 * sigmaPE 19 b) 21 NB := by
  have hu : b ≤ 1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 19) hh
    omega
  interval_cases b
  · exact good_of_okB (by decide +kernel)

private lemma verified {p q j b : ℕ} (hj : 1 ≤ j) (hb : 1 ≤ b) (hpQ : (p,q) ∈ Pairs)
    (hn : 3*(343*p^j*q^b)*((q+2)*(q+4)*(q+6)) < 10^21) :
    Good 3 (343*p^j*q^b) (1600 * sigmaPE p j * sigmaPE q b) (q+2) NB := by
  simp only [Pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hpQ
  rcases hpQ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hu : j ≤ 12 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 11) hh) (pow_ge_self (q := 13) (by decide) hb)
      rw [mul_assoc 343] at hn
      omega
    interval_cases j
    · exact v_11_13_1 hb hn
    · exact v_11_13_2 hb hn
    · exact v_11_13_3 hb hn
    · exact v_11_13_4 hb hn
    · exact v_11_13_5 hb hn
    · exact v_11_13_6 hb hn
    · exact v_11_13_7 hb hn
    · exact v_11_13_8 hb hn
    · exact v_11_13_9 hb hn
    · exact v_11_13_10 hb hn
    · exact v_11_13_11 hb hn
    · exact v_11_13_12 hb hn
  · have hu : j ≤ 12 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 11) hh) (pow_ge_self (q := 17) (by decide) hb)
      rw [mul_assoc 343] at hn
      omega
    interval_cases j
    · exact v_11_17_1 hb hn
    · exact v_11_17_2 hb hn
    · exact v_11_17_3 hb hn
    · exact v_11_17_4 hb hn
    · exact v_11_17_5 hb hn
    · exact v_11_17_6 hb hn
    · exact v_11_17_7 hb hn
    · exact v_11_17_8 hb hn
    · exact v_11_17_9 hb hn
    · exact v_11_17_10 hb hn
    · exact v_11_17_11 hb hn
    · exact v_11_17_12 hb hn
  · have hu : j ≤ 12 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 11) hh) (pow_ge_self (q := 19) (by decide) hb)
      rw [mul_assoc 343] at hn
      omega
    interval_cases j
    · exact v_11_19_1 hb hn
    · exact v_11_19_2 hb hn
    · exact v_11_19_3 hb hn
    · exact v_11_19_4 hb hn
    · exact v_11_19_5 hb hn
    · exact v_11_19_6 hb hn
    · exact v_11_19_7 hb hn
    · exact v_11_19_8 hb hn
    · exact v_11_19_9 hb hn
    · exact v_11_19_10 hb hn
    · exact v_11_19_11 hb hn
    · exact v_11_19_12 hb hn
  · have hu : j ≤ 11 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 11) hh) (pow_ge_self (q := 23) (by decide) hb)
      rw [mul_assoc 343] at hn
      omega
    interval_cases j
    · exact v_11_23_1 hb hn
    · exact v_11_23_2 hb hn
    · exact v_11_23_3 hb hn
    · exact v_11_23_4 hb hn
    · exact v_11_23_5 hb hn
    · exact v_11_23_6 hb hn
    · exact v_11_23_7 hb hn
    · exact v_11_23_8 hb hn
    · exact v_11_23_9 hb hn
    · exact v_11_23_10 hb hn
    · exact v_11_23_11 hb hn
  · have hu : j ≤ 11 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 13) hh) (pow_ge_self (q := 17) (by decide) hb)
      rw [mul_assoc 343] at hn
      omega
    interval_cases j
    · exact v_13_17_1 hb hn
    · exact v_13_17_2 hb hn
    · exact v_13_17_3 hb hn
    · exact v_13_17_4 hb hn
    · exact v_13_17_5 hb hn
    · exact v_13_17_6 hb hn
    · exact v_13_17_7 hb hn
    · exact v_13_17_8 hb hn
    · exact v_13_17_9 hb hn
    · exact v_13_17_10 hb hn
    · exact v_13_17_11 hb hn
  · have hu : j ≤ 11 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 13) hh) (pow_ge_self (q := 19) (by decide) hb)
      rw [mul_assoc 343] at hn
      omega
    interval_cases j
    · exact v_13_19_1 hb hn
    · exact v_13_19_2 hb hn
    · exact v_13_19_3 hb hn
    · exact v_13_19_4 hb hn
    · exact v_13_19_5 hb hn
    · exact v_13_19_6 hb hn
    · exact v_13_19_7 hb hn
    · exact v_13_19_8 hb hn
    · exact v_13_19_9 hb hn
    · exact v_13_19_10 hb hn
    · exact v_13_19_11 hb hn
  · have hu : j ≤ 11 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 13) hh) (pow_ge_self (q := 23) (by decide) hb)
      rw [mul_assoc 343] at hn
      omega
    interval_cases j
    · exact v_13_23_1 hb hn
    · exact v_13_23_2 hb hn
    · exact v_13_23_3 hb hn
    · exact v_13_23_4 hb hn
    · exact v_13_23_5 hb hn
    · exact v_13_23_6 hb hn
    · exact v_13_23_7 hb hn
    · exact v_13_23_8 hb hn
    · exact v_13_23_9 hb hn
    · exact v_13_23_10 hb hn
    · exact v_13_23_11 hb hn
  · have hu : j ≤ 10 := by
      by_contra! hh
      have hx := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 17) hh) (pow_ge_self (q := 19) (by decide) hb)
      rw [mul_assoc 343] at hn
      omega
    interval_cases j
    · exact v_17_19_1 hb hn
    · exact v_17_19_2 hb hn
    · exact v_17_19_3 hb hn
    · exact v_17_19_4 hb hn
    · exact v_17_19_5 hb hn
    · exact v_17_19_6 hb hn
    · exact v_17_19_7 hb hn
    · exact v_17_19_8 hb hn
    · exact v_17_19_9 hb hn
    · exact v_17_19_10 hb hn

private lemma core_gen {j p q b u0 S0 q1 e1 q2 e2 q3 e3 : ℕ}
    (hu0 : 49049 ≤ u0) (hS0 : ∑ d ∈ (3 * u0).divisors, d = S0)
    (hd0p : 1029*p*q ∣ 3 * u0) (hj : 1 ≤ j) (hp : p.Prime) (hp0 : 11 ≤ p) (hb : 1 ≤ b)
    (hq : q.Prime) (hpq : p+2 ≤ q)
    (ndp : ¬ p ∣ 1029) (ndq : ¬ q ∣ 1029*p^j)
    (heu : u0 = 343*p^j*q^b) (hes : S0 = 1600 * sigmaPE p j * sigmaPE q b)
    (nd0 : ∀ z, z.Prime → q+2 ≤ z → ¬ z ∣ 3 * u0)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hlo : q+2 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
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
  have hb1 : 49049 * 15 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans (by omega) g1)
  have hb2 : 49049 * 15 * 17 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 49049 * 15 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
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
  have bds : (p,q) ∈ Pairs ∧ q1 ≤ 41 ∧ 2*(6*q2+128) ≤ (3*(u0*q1^e1)) ∧
      2*(6*q3+128) ≤ (3*(u0*q1^e1*q2^e2)) := by
    subst u0 S0
    rw [← mul_assoc 3, ← mul_assoc 3] at nd3 hd2
    rw [← mul_assoc 3] at nd2 hd1
    have ha := hW.1
    rw [← mul_assoc 3, ← mul_assoc 3, ← mul_assoc 3] at hn ha
    rw [← mul_assoc 3 (343*p^j*q^b) (q1^e1), ← mul_assoc 3 (343*p^j*q^b*q1^e1) (q2^e2),
      ← mul_assoc 3 (343*p^j*q^b) (q1^e1)]
    have heq : 3 * (343 * p ^ j * q ^ b) = 1029 * p ^ j * q ^ b := by ring
    rw [heq] at nd2 nd3 hn hd1 hd2 ha ⊢
    exact bounds hp hq hq1 hq2 hq3 hp0 hpq hlo h12 h23 hj hb he1 he2 he3 ndp ndq
      (by rw [← heq];exact nd0 q1 hq1 hlo) nd2 nd3 hn hd1 hd2 ha
  obtain ⟨hpQ,h1,h2,h3⟩ := bds
  have hroot : Good 3 u0 S0 (q+2) NB := by
    subst u0 S0
    apply verified hj hb hpQ
    have hw := Nat.mul_le_mul_left (3*(343*p^j*q^b)) (Nat.mul_le_mul (Nat.mul_le_mul
      (le_trans hlo g1) (le_trans (by omega : q+4 ≤ q2) g2)) (le_trans (by omega : q+6 ≤ q3) g3))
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
      2 * (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) < 64
  · obtain ⟨T,hT,hs⟩ := small_cases hpQ (dvd_trans hd0p hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hpP : p ∈ Ps := (show ∀ v ∈ Pairs, v.1 ∈ Ps by decide) (p,q) hpQ
  have hL1 : 1029*p ∣ 3*u0 := (dvd_mul_right _ q).trans hd0p
  have hL2 : 1029*p ∣ 3 * (u0*q1^e1) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hL1 _
  have hL3 : 1029*p ∣ 3 * (u0*q1^e1*q2^e2) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hL2 _
  have hcov0 : Cov (3*u0) := by
    rw [heu,show 3 * (343*p^j*q^b) = 1029*p^j*q^b by ring]
    have hnd : ¬ q ∣ 1029*p := fun h => ndq (h.trans (Nat.mul_dvd_mul_left 1029 (dvd_pow_self p (by omega : j ≠ 0))))
    exact cov_seed hp hq hp0 hpq hpQ ndp hnd j b hj hb
  have lift {M z : ℕ} (hc : Cov M) (hd : 1029*p ∣ M) (hm : 975 ≤ M) (hz : Nat.Prime z)
      (hg : 9 ≤ z) (hnd : ¬ z ∣ M) (hu : 2 * (6*z+128) ≤ M) (e : ℕ) : Cov (M*z^e) := by
    have := large_prop ((dvd_mul_right 1029 p).trans hd) (by omega)
    exact cov_qlift hz hg hnd hpP hd (by omega) hc hm (by omega) e
  have cov1 := lift hcov0 hL1 (by omega) hq1 (by omega) (nd0 q1 hq1 hlo) (by omega) e1
  rw [mul_assoc] at cov1
  have cov2 := lift cov1 hL2 (by omega) hq2 (by omega) nd2 h2 e2
  rw [mul_assoc] at cov2
  have cov3 := lift cov2 hL3 (by omega) hq3 (by omega) nd3 h3 e3
  rw [mul_assoc] at cov3
  obtain ⟨T, hT, hs⟩ := cov3 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 -
    2 * (3 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3))) (by omega) (by omega)
  exact finish T hT hs


private lemma nd_prefix {p : ℕ} (hp : p.Prime) (hp0 : 11 ≤ p) : ¬ p ∣ 1029 := by
  rw [show (1029 : ℕ) = 3^1*7^3 by decide]
  exact no_prod hp (not_dvd_pow hp (by decide) (by omega)) (not_dvd_pow hp (by decide) (by omega))

private lemma seed_sum {j p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hnd : ¬ p ∣ 1029)
    (hnd' : ¬ q ∣ 1029*p^j) :
    ∑ d ∈ (3 * (343*p^j*q^b)).divisors, d = 1600 * sigmaPE p j * sigmaPE q b := by
  rw [show 3 * (343*p^j*q^b) = 1029*p^j*q^b by ring,
    sig_mul_pow hq hnd', sig_mul_pow hp hnd, show 1029 = 3^1*7^3 by decide,
    sig_mul_pow (by decide) (by decide),sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

end Eleven

open Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H1_R1.H1 := by
  intro xs ys ⟨hxs,hys,hlen⟩ hsupp
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', ex⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he⟩
  rcases h7 with ⟨_, rfl, _, ha⟩
  have ex' : ex = 1 := (he rfl).symm
  have a' : a = 3 := (ha rfl).symm
  subst ex a
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p,j⟩, _ | ⟨⟨q,b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp0, _, hp, _, hj, hpq, uq, hq, oq, hb, hlo, u1, hq1, o1, he1, h12, u2, hq2, o2, he2,
    h23, u3, hq3, o3, he3, _⟩
  have hn_eq : n = 3 * (343*p^j*q^b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  have hl : 343*11*13 ≤ 343*p^j*q^b := Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (hp0.trans (pow_ge_self hp.one_lt.le hj)))
    ((show 13 ≤ q by omega).trans (pow_ge_self hq.one_lt.le hb))
  have hd : 1029*p*q ∣ 3*(343*p^j*q^b) := by
    rw [← mul_assoc 3,← mul_assoc 3]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 1029 (dvd_pow_self p (by omega : j ≠ 0)))
      (dvd_pow_self q (by omega : b ≠ 0))
  have nd0 : ∀ z : ℕ, z.Prime → q+2 ≤ z → ¬ z ∣ 3*(343*p^j*q^b) := by
    intro z hz hzq
    rw [show 3*(343*p^j*q^b) = 1029*p^j*q^b by ring]
    exact no_prod hz (no_prod hz (nd_prefix hz (by omega)) (not_dvd_pow hz hp (by omega)))
      (not_dvd_pow hz hq (by omega))
  have ndp := nd_prefix hp hp0
  have ndq : ¬ q ∣ 1029*p^j := no_prod hq (nd_prefix hq (by omega)) (not_dvd_pow hq hp (by omega))
  exact core_gen hl (seed_sum hp hq ndp ndq) hd hj hp hp0 hb hq hpq ndp ndq
    rfl rfl nd0 hq1 hq2 hq3 hlo h12 h23 he1 he2 he3 hn hW hdef
