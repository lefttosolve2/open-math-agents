import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 4, true), (5, 2, true), (13, 1, true), (967, 1, false)] 969 4 (10 ^ 21) ∧     closes [(3, 4, true), (5, 2, true), (13, 1, true), (991, 1, false)] 993 4 (10 ^ 21) ∧     closes [(3, 4, true), (5, 2, true), (13, 1, true), (997, 1, false)] 999 4 (10 ^ 21) ∧     closes [(3, 4, true), (5, 2, true), (13, 1, true), (1021, 1, false)] 1023 4 (10 ^ 21) ∧     closes [(3, 4, true), (5, 2, true), (13, 1, true), (1033, 1, false)] 1035 4 (10 ^ 21) ∧     closes [(3, 4, true), (5, 2, true), (13, 1, true), (1051, 1, false)] 1053 4 (10 ^ 21) ∧     closes [(3, 4, true), (5, 2, true), (13, 1, true), (1087, 1, false)] 1089 4 (10 ^ 21) ∧     closes [(3, 4, true), (5, 2, true), (13, 1, true)] 1089 5 (10 ^ 21)) →   closes [(3, 4, true), (5, 2, true), (13, 1, true)] 939 5 (10 ^ 21)

-- AM–GM on the four products of three later primes forces the excess
-- sigma(n) - 2*n to be at least 12. The proper divisors of 3^4 * 5^2 * 13
-- cover an interval starting at 12, which lifts through the five new primes.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddNineThirtyNine

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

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

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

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

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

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

private def Cover (m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, m ≤ 2 * (∑ d ∈ A, d) ∧
    ∀ t, 12 ≤ t → t ≤ (∑ d ∈ A, d) - 12 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def seed : List ℕ :=
  [8775,5265,2925,2025,1755,1053,975,675,585,405,351,325,225,195,135,
   117,81,75,65,45,39,27,25,15,13,9,5,3,1]

private lemma base_cover : Cover 26325 := by
  have ck : nodupBool seed = true ∧
      seed.all (fun d => decide (26325 % d = 0 ∧ d < 26325)) = true ∧
      26325 ≤ 2 * seed.sum ∧
      (subsetSumIvs seed).any (fun j => decide (j.1 ≤ 12 ∧ seed.sum - 12 ≤ j.2)) = true := by
    decide +kernel
  obtain ⟨hn,hd,hs,hi⟩ := ck
  have hnodup := nodup_of_nodupBool hn
  have hsum : (∑ d ∈ seed.toFinset, d) = seed.sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  have hsub : seed.toFinset ⊆ Nat.properDivisors 26325 := by
    intro d hd'
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have hv := validIvs_subsetSumIvs seed hnodup
  refine ⟨_, hsub, hsum ▸ hs, ?_⟩
  obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hi
  obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
  intro t ht ht'
  rw [hsum] at ht'
  exact hv j hj t (h1.trans ht) (ht'.trans h2)

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 2 * (24 + p * 12) ≤ m) : Cover (m * p^a) := by
  obtain ⟨A,hsub,hs,hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  obtain ⟨B,hB,hS,hV⟩ := cover_mul_prime_pow_sym (by decide) hp.two_le hd
    (by omega) hiv a
  refine ⟨B, ?_, ?_, ?_⟩
  · intro d h
    obtain ⟨x,hx,j,hj,rfl⟩ := hB d h
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [hS, ← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)
  · rw [hS]; exact hV


private lemma lift_one {m p : ℕ} (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 2 * (24 + p * 12) ≤ m) : Cover (m * p) := by
  simpa only [pow_one] using lift_cover 1 hc hp hcop hsize

private lemma cover_end {z p q r s : ℕ} (hz : z.Prime) (hz0 : 939 ≤ z) (hz1 : z < 1089)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsmax : s < 270000) :
    Cover (26325*z * (p*q*r*s)) := by
  have cop0 {u : ℕ} (hu : u.Prime) (hu0 : 939 ≤ u) : ¬u ∣ 26325 := by
    change ¬u ∣ 81 * 25 * 13
    rw [hu.dvd_mul, hu.dvd_mul]
    intro h
    rcases h with (h|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  have h0 := lift_one base_cover hz (cop0 hz hz0) (by omega)
  have free {u v : ℕ} (hv : 0 < v) (hlt : v < u) : ¬u ∣ v :=
    fun h => hlt.not_ge (Nat.le_of_dvd hv h)
  have cop {u : ℕ} (hu : u.Prime) (hu0 : z < u) : ¬u ∣ 26325*z := by
    rw [hu.dvd_mul]
    exact not_or.mpr ⟨cop0 hu (by omega),free hz.pos hu0⟩
  have h1 := lift_one h0 hp (cop hp hp0) (by omega)
  have hm1 : 26325*z ≤ 26325*z*p := Nat.le_mul_of_pos_right _ hp.pos
  have h2 := lift_one h1 hq (by
    rw [hq.dvd_mul]; exact not_or.mpr ⟨cop hq (by omega),free hp.pos hpq⟩) (by omega)
  have hm2 : 26325*z ≤ 26325*z*p*q :=
    (Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)
  have h3 := lift_one h2 hr (by
    rw [hr.dvd_mul,hr.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨cop hr (by omega),free hp.pos (by omega)⟩,free hq.pos hqr⟩)
    (by omega)
  have hm3 := hm2.trans (Nat.le_mul_of_pos_right _ hr.pos)
  have h4 := lift_one h3 hs (by
    rw [hs.dvd_mul,hs.dvd_mul,hs.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨cop hs (by omega),free hp.pos (by omega)⟩,
      free hq.pos (by omega)⟩,free hr.pos hrs⟩) (by omega)
  simpa only [mul_assoc] using h4

private lemma amgm4 (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have pair (u v : ℕ) : 4*(u*v) ≤ (u+v)^2 := by
    zify
    nlinarith [sq_nonneg ((u : ℤ) - v)]
  calc
    _ = 4^2 * (4*(a*b) * (4*(c*d))) := by ring
    _ ≤ 4^2 * ((a+b)^2 * (c+d)^2) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (pair a b) (pair c d))
    _ = (4*((a+b)*(c+d)))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair _ _) _
    _ = _ := by ring

private lemma amgm3 (a b c : ℕ) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  by_cases h : 0 < a+b+c
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (show 0 < 256 by decide) h)
    calc
      _ = 256*(3*a*(3*b)*(3*c)*(a+b+c)) := by ring
      _ ≤ (3*a+3*b+3*c+(a+b+c))^4 := amgm4 _ _ _ _
      _ = _ := by ring
  have ha : a = 0 := by omega
  simp [ha]

private lemma cubic {m S q r s d : ℕ} (hd : d < 3)
    (hpos : 0 < q*r*s) (he : 2*m*(q*r*s)+d = S*((q+1)*(r+1)*(s+1))) :
    S^3*27 ≤ (2*m+2-S)^3*(q*r*s) := by
  let x := q*r*s
  let t := q*r+q*s+r*s
  have ht : 27*x^2 ≤ t^3 := by
    change 27*x^2 ≤ (q*r+q*s+r*s)^3
    convert amgm3 (q*r) (q*s) (r*s) using 1
    dsimp only [x]; ring
  have hsum : x+t ≤ (q+1)*(r+1)*(s+1) := by
    dsimp only [x,t]
    ring_nf
    omega
  let c := 2*m+2-S
  have ht' : S*t ≤ c*x := by
    have hle : 2*m+2 ≤ c + S := by dsimp only [c]; omega
    apply Nat.le_of_add_le_add_left (a := S*x)
    calc
      _ = S*(x+t) := (Nat.mul_add _ _ _).symm
      _ ≤ S*((q+1)*(r+1)*(s+1)) := Nat.mul_le_mul_left _ hsum
      _ = 2*(m*x)+d := by rw [← Nat.mul_assoc 2 m x]; exact he.symm
      _ ≤ 2*(m*x)+2*x := Nat.add_le_add_left ((show d ≤ 2 by omega).trans (Nat.le_mul_of_pos_right _ hpos)) _
      _ = (2*m+2)*x := by ring
      _ ≤ (c+S)*x := Nat.mul_le_mul_right x hle
      _ = _ := by ring
  have h : S^3*27 ≤ c^3*x := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 2)
    calc
      _ = S^3*(27*x^2) := by rw [mul_assoc]
      _ ≤ S^3*t^3 := Nat.mul_le_mul_left _ ht
      _ = (S*t)^3 := by rw [mul_pow]
      _ ≤ (c*x)^3 := Nat.pow_le_pow_left ht' 3
      _ = _ := by ring
  exact h

private def survives (m S lo d : ℕ) : Bool :=
  decide (m*lo < 10^21 ∧ d % Nat.gcd (2*m) S = 0)

private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

-- For z=1063 and fixed p, m = 26325*z*p, S = sigma(m). An excess of 2
-- determines X = q*r*s modulo S/g, g = gcd(2*m,S). The only possible
-- representative below 10^21/m violates the cubic AM-GM bound.
private def reject (m S p d : ℕ) : Bool :=
  !survives m S (p^3) d ||
    let g := Nat.gcd (2*m) S
    let w := euclid S 128 S (2*m) 0 (S-1)
    let t := (w*d) % S
    decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*(t+S) ∧
      (g*10^21 ≤ m*t ∨ (2*m+2-S)^3*(t/g) < S^3*27))

set_option maxHeartbeats 3000000 in
private lemma sieve : ((List.range 1380).map (· + 1065)).all (fun p =>
    decide (p.gcd 7420738134810 ≠ 1) || reject (27983475*p) (55874896*(p+1)) p 2) = true := by
  decide +kernel

private lemma necessary {m S d x y lo : ℕ} (hx : lo ≤ x)
    (hsize : m*x < 10^21) (he : 2*m*x + d = S*y) : survives m S lo d = true := by
  apply decide_eq_true
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left m hx) hsize, ?_⟩
  have hmod := congrArg (· % Nat.gcd (2*m) S) he
  rw [Nat.mul_mod _ y, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), zero_mul,
    Nat.zero_mod, Nat.add_mod, Nat.mul_mod _ x, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
    zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at hmod
  exact hmod

private lemma cop_small {p : ℕ} (hp : p.Prime) (hl : 939 ≤ p) : p.gcd 7420738134810 = 1 := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 37) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  have htest : p.gcd 7420738134810 = 1 := by
    change p.Coprime (2*3*5*7*11*13*17*19*23*29*31*37)
    repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)
  exact htest

private lemma reject_sound {m S p d x y : ℕ} (hx : p^3 ≤ x)
    (hsize : m*x < 10^21) (he : 2*m*x + d = S*y) (hc : S^3*27 ≤ (2*m+2-S)^3*x)
    (hck : reject m S p d = true) : False := by
  have hsur := necessary hx hsize he
  simp only [reject, hsur, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hck
  let g := Nat.gcd (2*m) S
  let w := euclid S 128 S (2*m) 0 (S-1)
  let t := (w*d) % S
  obtain ⟨hg,hmod,hbound,hbad⟩ := hck
  have hr : g*x % S = t := by
    have hh : (2*m*w+g)*x + w*d = S*(w*y) + g*x := by
      linear_combination w * he
    have h := congrArg (· % S) hh
    rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at h
    exact h.symm
  have hlt : m*(g*x) < g*10^21 := by
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hsize hg
  have heq : t = g*x := by
    by_cases h : g*x < S
    · exact hr.symm.trans (Nat.mod_eq_of_lt h)
    by_cases hS : S = 0
    · rw [hS, Nat.mod_zero] at hr
      exact hr.symm
    exfalso
    apply hlt.not_ge
    apply hbound.trans
    apply Nat.mul_le_mul_left
    change t + S ≤ _
    rw [← hr]
    have hh := Nat.mod_add_div (g*x) S
    have hS0 : 0 < S := Nat.pos_of_ne_zero hS
    have hd : 1 ≤ g*x / S := (Nat.le_div_iff_mul_le hS0).mpr (by omega)
    have h1 := Nat.le_mul_of_pos_right S hd
    omega
  change g*10^21 ≤ m*t ∨ (2*m+2-S)^3*(t/g) < S^3*27 at hbad
  rw [heq, Nat.mul_div_cancel_left _ hg] at hbad
  exact hbad.elim hlt.not_ge hc.not_gt

private lemma excludes_1063 {p q r s : ℕ} (hp : p.Prime) (hp0 : 1065 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hn : 26325*1063*(p*q*r*s) < 10^21)
    (he : 2*(26325*1063*(p*q*r*s))+2 = 52514*(1063+1)*((p+1)*(q+1)*(r+1)*(s+1))) : False := by
  have hx : p^3 ≤ q*r*s := by
    rw [show p^3 = p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul hpq.le (by omega)) (by omega)
  have hsize : (27983475*p)*(q*r*s) < 10^21 := by
    convert hn using 1
    ring
  have hh : p < 2445 := by
    by_contra! h
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 27983475 h)
      ((Nat.pow_le_pow_left h 3).trans hx)
    exact (show ¬27983475*2445*2445^3 < 10^21 by decide) (lt_of_le_of_lt h1 hsize)
  have hck := List.all_eq_true.mp sieve p
    (List.mem_map.mpr ⟨p-1065, List.mem_range.mpr (by omega), by omega⟩)
  simp only [cop_small hp (by omega), ne_eq, not_true_eq_false, decide_false, Bool.false_or] at hck
  have he' : 2*(27983475*p)*(q*r*s)+2 = 55874896*(p+1)*((q+1)*(r+1)*(s+1)) := by
    convert he using 1 <;> ring
  exact reject_sound hx hsize he' (cubic (by decide) (lt_of_lt_of_le (pow_pos hp.pos _) hx) he') hck

private lemma classify {z : ℕ} (hz : z.Prime) (hz0 : 939 ≤ z) (hz1 : z < 1089) :
    3 ∣ z+1 ∨ 5 ∣ z+1 ∨ z = 1063 ∨ z = 967 ∨ z = 991 ∨ z = 997 ∨ z = 1021 ∨ z = 1033 ∨ z = 1051 ∨ z = 1087 := by
  have h : ((List.range 150).map (· + 939)).all (fun z =>
      decide (z.gcd 7420738134810 = 1 → 3 ∣ z+1 ∨ 5 ∣ z+1 ∨ z = 1063 ∨ z = 967 ∨ z = 991 ∨ z = 997 ∨ z = 1021 ∨ z = 1033 ∨ z = 1051 ∨ z = 1087)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h z
    (List.mem_map.mpr ⟨z-939,List.mem_range.mpr (by omega), by omega⟩)) (cop_small hz hz0)


private lemma size_bounds {z a p q r s i j k l : ℕ}
    (ha : 1 ≤ a) (hz0 : 939 ≤ z) (hp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : 26325 * z^a * (p^i*q^j*r^k*s^l) < 10^21) :
    a = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 ∧ s < 270000 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    suffices 26325 * 939^2 * (939^1*939^1*939^1*939^1) ≤
        26325 * z^a * (p^i*q^j*r^k*s^l) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 26325 * 939^1 * (939^2*939^1*939^1*939^1) ≤
        26325 * z^a * (p^i*q^j*r^k*s^l) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 26325 * 939^1 * (939^1*939^2*939^1*939^1) ≤
        26325 * z^a * (p^i*q^j*r^k*s^l) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 26325 * 939^1 * (939^1*939^1*939^2*939^1) ≤
        26325 * z^a * (p^i*q^j*r^k*s^l) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 26325 * 939^1 * (939^1*939^1*939^1*939^2) ≤
        26325 * z^a * (p^i*q^j*r^k*s^l) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 26325 * 939^1 * (939^1*939^1*939^1*270000^1) ≤
        26325 * z^a * (p^i*q^j*r^k*s^l) by omega
    gcongr <;> omega

private lemma excludes_range {n z p q r s : ℕ}
    (hz : z.Prime) (hz0 : 939 ≤ z) (hz1 : z < 1089)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : z+2 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsmax : s < 270000)
    (hn : n = 26325*z * (p*q*r*s))
    (hsig : ∑ d ∈ n.divisors, d = 52514*(z+1)*((p+1)*(q+1)*(r+1)*(s+1)))
    (hnmax : n < 10^21) (hw : n.Weird) (hclass : 3 ∣ z+1 ∨ 5 ∣ z+1 ∨ z = 1063) : False := by
  have hpos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hs.pos
  have hnmin : 26325*z ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ hpos
  have hnpos : 0 < n := by omega
  have hAb : 2*n < ∑ d ∈ n.divisors, d := by
    have hAb' : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  let d := (∑ z ∈ n.divisors, z) - 2*n
  have hd : 2*n + d = ∑ z ∈ n.divisors, z := Nat.add_sub_of_le hAb.le
  have hmn : 26325 ∣ n := by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hne : d ≠ 2 := by
    intro h2
    rw [hsig,h2] at hd
    rcases hclass with h3 | h5 | rfl
    · have hn3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 26325) hmn
      have hs3 : 3 ∣ 2*n + 2 := by
        rw [hd]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _
      omega
    · have hn5 : 5 ∣ n := dvd_trans (by decide : 5 ∣ 26325) hmn
      have hs5 : 5 ∣ 2*n + 2 := by
        rw [hd]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5 _) _
      omega
    · rw [hn] at hnmax hd
      exact excludes_1063 hp hp0 hpq hqr hrs hnmax hd
  have hEven : 2 ∣ 2*n + d := by
    rw [hd, hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 52514) _) _
  by_cases hlo : 12 ≤ d
  swap
  · have hsmall : d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 := by omega
    have hmem (v : ℕ) (hv : v ∣ 26325) (hv' : v ≤ 9) : v ∈ n.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨hv.trans hmn, by omega⟩
    have hpseudo (u v : ℕ) (hu : u ∣ 26325) (hv : v ∣ 26325) (huv : u < v) (hv' : v ≤ 9)
        (he : u+v = d) : False := by
      have hsub : ({u,v} : Finset ℕ) ⊆ n.properDivisors := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨hmem u hu (by omega),hmem v hv hv'⟩
      apply hw.2 (pseudoperfect_of_complement hnpos hAb hsub _)
      rw [Finset.sum_pair huv.ne]
      exact he
    rcases hsmall with h|h|h|h
    · exact hpseudo 1 3 (by decide) (by decide) (by decide) (by decide) h.symm
    · exact hpseudo 1 5 (by decide) (by decide) (by decide) (by decide) h.symm
    · exact hpseudo 3 5 (by decide) (by decide) (by decide) (by decide) h.symm
    · exact hpseudo 1 9 (by decide) (by decide) (by decide) (by decide) h.symm
  have hup : 3 * (∑ z ∈ n.divisors, z) ≤ 7*n := by
    have h1 (u : ℕ) (hu : 615 ≤ u) : 615*(u+1) ≤ 616*u := by omega
    have hz' := h1 z (by omega)
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (h1 p (by omega))
      (h1 q (by omega))) (h1 r (by omega))) (h1 s (by omega))
    have hh := Nat.mul_le_mul hz' h
    rw [hsig, hn]
    linarith only [hh, Nat.zero_le (z*(p*q*r*s))]
  have hc := cover_end hz hz0 hz1 hp hq hr hs (by omega) hpq hqr hrs hsmax
  rw [← hn] at hc
  obtain ⟨A,hA,hsize,hiv⟩ := hc
  obtain ⟨T,hT,hS⟩ := hiv d hlo (by omega)
  exact hw.2 (pseudoperfect_of_complement hnpos hAb (hT.trans hA) hS)

end OddNineThirtyNine

open OddNineThirtyNine
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro h xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hw hdef
  rcases h with ⟨h967,h991,h997,h1021,h1033,h1051,h1087,h1089⟩
  rcases ys with _ | ⟨⟨z,a⟩,rest⟩
  · simp at hlen
  rcases hys with ⟨hz0,hz2,hz,hzo,ha,hrest⟩
  by_cases hz1 : z < 1089
  swap
  · exact h1089 xs ((z,a) :: rest) ⟨hxs,⟨by omega,hz2,hz,hzo,ha,hrest⟩,hlen⟩ hgood hnmax hw hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', e13⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h13 with ⟨_, rfl, _, he13_eq⟩
  have he3 : e3 = 4 := (he3_eq rfl).symm
  have he5 : e5 = 2 := (he5_eq rfl).symm
  have he13 : e13 = 1 := (he13_eq rfl).symm
  subst e3 e5 e13
  have hslot : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3,4,true),(5,2,true),(13,1,true),(z,1,false)] [(3,4),(5,2),(13,1),(z,a)] :=
    .cons (by decide) (.cons (by decide) (.cons (by decide) (.cons ⟨hz,rfl,ha,by simp⟩ .nil)))
  have hlen4 : rest.length = 4 := by simp only [List.length_cons] at hlen; omega
  have hclass : 3 ∣ z+1 ∨ 5 ∣ z+1 ∨ z = 1063 := by
    rcases classify hz hz0 hz1 with h|h|h|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact False.elim (h967 _ rest ⟨hslot,hrest,hlen4⟩ hgood hnmax hw hdef)
    · exact False.elim (h991 _ rest ⟨hslot,hrest,hlen4⟩ hgood hnmax hw hdef)
    · exact False.elim (h997 _ rest ⟨hslot,hrest,hlen4⟩ hgood hnmax hw hdef)
    · exact False.elim (h1021 _ rest ⟨hslot,hrest,hlen4⟩ hgood hnmax hw hdef)
    · exact False.elim (h1033 _ rest ⟨hslot,hrest,hlen4⟩ hgood hnmax hw hdef)
    · exact False.elim (h1051 _ rest ⟨hslot,hrest,hlen4⟩ hgood hnmax hw hdef)
    · exact False.elim (h1087 _ rest ⟨hslot,hrest,hlen4⟩ hgood hnmax hw hdef)
  rcases rest with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hrest
  rcases hrest with ⟨hp0,_,hp,_,hi,hpq,_,hq,_,hj,hqr,_,hr,_,hk,hrs,_,hs,_,hl,_⟩
  have hn : n = 26325 * z^a * (p^i*q^j*r^k*s^l) := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hb := hnmax
  rw [hn] at hb
  obtain ⟨rfl,rfl,rfl,rfl,rfl,hsmax⟩ := size_bounds ha hz0 (by omega) (by omega) (by omega)
    (by omega) hi hj hk hl hb
  have hsig : ∑ d ∈ n.divisors, d = 52514*(z+1)*((p+1)*(q+1)*(r+1)*(s+1)) := by
    have hs' := sum_divisors_eq_prod_sigmaPE _ hgood.1 hgood.2
    dsimp only [n]
    rw [hs']
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, sigmaPE]
    ring
  simp only [pow_one] at hn
  exact excludes_range hz hz0 hz1 hp hq hr hs (by omega) (by omega) (by omega) (by omega) hsmax hn hsig hnmax hw hclass


