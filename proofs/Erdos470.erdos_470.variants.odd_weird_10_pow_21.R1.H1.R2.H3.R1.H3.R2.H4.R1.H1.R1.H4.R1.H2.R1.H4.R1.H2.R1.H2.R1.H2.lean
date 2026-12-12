import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 12, true), (5, 1, false)] 19 6 (10 ^ 21)

-- If 5 occurs once, 3 divides the excess. Starting from {1, 3, 5},
-- cover every multiple of three up to the sum of the base divisors.
-- Otherwise cover a full interval with four gaps below 23. A modular
-- inverse certificate on the first three new prime powers excludes these.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddTwelveSix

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

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {c S L p : ℕ}
    (hsum : ∑ d ∈ A, d = c * S)
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ S + 1)
    (hcov : ∀ t, L ≤ t → t ≤ S - L → ∃ T ⊆ A, ∑ d ∈ T, d = c * t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = c * (S * sigmaPE p a) ∧
      ∀ t, L ≤ t → t ≤ S * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = c * t := by
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, hsum]
    · simpa [sigmaPE] using hcov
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
    have himg_sum : ∑ d ∈ img, d = c * (p * Sk) := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum, hsum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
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
          have hT2'_sum : ∑ d ∈ T2', d = c * (p * q) := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum, ← mul_add, Nat.sub_add_cancel (by omega : p * q ≤ t)]
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum, ← mul_add, Nat.sub_add_cancel (by omega : p * Sk ≤ t)]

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

private def paired (l : List ℕ) : Finset ℕ :=
  {1,3,5} ∪ (l.map (3 * ·)).toFinset

private def checkPairs : List ℕ → Bool
  | [] => true
  | d :: l => decide (d ≤ 4 + l.sum ∧ 3 * d ∉ paired l) && checkPairs l

private lemma pairs_cover (l : List ℕ) (h : checkPairs l = true) :
    (∑ d ∈ paired l, d) = 3 * (3 + l.sum) ∧
    ∀ t ≤ 3 + l.sum, ∃ T ⊆ paired l, ∑ d ∈ T, d = 3 * t := by
  induction l with
  | nil =>
    constructor
    · decide
    intro t ht
    simp only [List.sum_nil, Nat.add_zero] at ht
    interval_cases t
    · exact ⟨∅, by decide, by decide⟩
    · exact ⟨{3}, by decide, by decide⟩
    · exact ⟨{1,5}, by decide, by decide⟩
    · exact ⟨{1,3,5}, by decide, by decide⟩
  | cons d l ih =>
    simp only [checkPairs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd,hfresh⟩,hrest⟩ := h
    obtain ⟨hsum,hcov⟩ := ih hrest
    have he : paired (d :: l) = insert (3*d) (paired l) := by
      ext x
      simp [paired, or_left_comm]
    rw [he,List.sum_cons]
    constructor
    · rw [Finset.sum_insert hfresh, hsum]; omega
    intro t ht
    by_cases hl : t ≤ 3 + l.sum
    · obtain ⟨T,hT,hS⟩ := hcov t hl
      exact ⟨T,hT.trans (Finset.subset_insert _ _),hS⟩
    · obtain ⟨T,hT,hS⟩ := hcov (t-d) (by omega)
      refine ⟨insert (3*d) T, Finset.insert_subset_insert _ hT, ?_⟩
      rw [Finset.sum_insert (fun hmem => hfresh (hT hmem)),hS]; omega

private def blocks : List ℕ :=
  [295245, 177147, 98415, 59049, 32805, 19683, 10935, 6561, 3645, 2187, 1215, 729, 405,
  243, 135, 81, 45, 27, 15, 9, 5, 3]


private def gaps : List ℕ := [2,7,11,22]

private def base (a : ℕ) : List ℕ :=
  (((List.range 13).flatMap fun i =>
    (List.range (a + 1)).map fun j => 3 ^ i * 5 ^ j).insertionSort (· ≥ ·)).tail

private def checkBase (a : ℕ) : Bool :=
  let L := base a
  let m := 531441 * 5 ^ a
  let I := subsetSumIvs L
  nodupBool L && L.all (fun d => decide (m % d = 0 ∧ d < m)) &&
    decide (3 * m ≤ 4 * L.sum) &&
    I.any (fun j => decide (j.1 ≤ 23 ∧ L.sum - 23 ≤ j.2)) &&
    (List.range 23).all (fun t => decide (t ∈ gaps) || I.any fun j => decide (j.1 ≤ t ∧ t ≤ j.2))

set_option maxHeartbeats 3000000 in
private lemma base_ok : ((List.range 9).map (· + 2)).all checkBase = true := by
  decide +kernel

-- Write n = m * x with m = 3^12 * 5^a * z^b * p^i * q^j.
-- We need 2*m*x + d = S*y, where S = sigma(m), y = sigma(x).
-- Prune prefixes by the size bound and gcd(2*m,S) | d.
private def survives (m S lo d : ℕ) : Bool :=
  decide (m*lo < 10^21 ∧ d % Nat.gcd (2*m) S = 0)

private def candidates : List ℕ :=
  [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
  139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
  281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
  443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
  523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
  613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683,
  691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773,
  787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
  877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967,
  971, 977, 983, 991, 997, 1009]

private lemma candidates_ok : (List.range 1011).all (fun p =>
    decide (p < 19 ∨ ¬p.Prime) || decide (p ∈ candidates)) = true := by
  decide +kernel

-- A bounded Euclidean algorithm produces a proposed inverse of -m
-- modulo t. The certificate checks the inverse before using it.
private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

private def exps := (List.range 6).map (· + 1)

-- For even sigma(m) halve the equation before inverting -m.
-- The odd case occurs, for example, with 5^2 * 23^2 * 29^2 * 41^2
-- following 3^12. Invert -2m directly in that case.
private def checkTwo (m S q d : ℕ) : Bool :=
  !survives m S (q^3) d ||
    (if S = 2 * (S/2) then
      let w := euclid (S/2) 128 (S/2) m 0 (S/2 - 1)
      decide ((m*w + 1) % (S/2) = 0 ∧ 10^21 ≤ m*((w*(d/2)) % (S/2)))
    else
      let w := euclid S 128 S (2*m) 0 (S - 1)
      decide ((2*m*w+1) % S = 0 ∧ 10^21 ≤ m*((w*d) % S)))

private def checkOne (m S p d : ℕ) : Bool :=
  !survives m S (p^4) d || candidates.all fun q => decide (q ≤ p ∨ 10^21 ≤ m*q^4) ||
    exps.all fun j => checkTwo (m*q^j) (S*sigmaPE q j) q d

private def checkFirst (m S z d : ℕ) : Bool :=
  !survives m S (19^5) d || candidates.all fun p => decide (p ≤ z ∨ 457 ≤ p) ||
    exps.all fun i => checkOne (m*p^i) (S*sigmaPE p i) p d

private def checkGap (a d : ℕ) : Bool :=
  let m := 531441 * 5^a
  let S := 797161 * sigmaPE 5 a
  !survives m S (19^6) d || candidates.all fun z => decide (94 ≤ z) ||
    exps.all fun b => checkFirst (m*z^b) (S*sigmaPE z b) z d

set_option maxHeartbeats 24000000 in
private lemma gaps_ok : ((List.range 9).map (· + 2)).all (fun a =>
    gaps.all (checkGap a)) = true := by
  decide +kernel


private def Cover (c m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, ∃ S : ℕ, (∑ d ∈ A, d) = c * S ∧ 3 * m ≤ 4 * c * S ∧
    ∀ t, 23 ≤ t → t ≤ S - 23 → ∃ T ⊆ A, ∑ d ∈ T, d = c * t

private lemma base_cover {a : ℕ} (ha : 2 ≤ a) (ha' : a < 11) :
    Cover 1 (531441 * 5 ^ a) ∧
    ∀ t < 23, t ∉ gaps → ∃ T ⊆ (531441 * 5 ^ a).properDivisors, ∑ d ∈ T, d = t := by
  have ck := List.all_eq_true.mp base_ok a
    (List.mem_map.mpr ⟨a-2, List.mem_range.mpr (by omega), by omega⟩)
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨⟨⟨hn,hd⟩,hs⟩,hi⟩,hl⟩ := ck
  have hnodup := nodup_of_nodupBool hn
  have hsum : (∑ d ∈ (base a).toFinset, d) = (base a).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  have hsub : (base a).toFinset ⊆ (531441 * 5 ^ a).properDivisors := by
    intro d hd'
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have hv := validIvs_subsetSumIvs (base a) hnodup
  constructor
  · refine ⟨_, hsub, (base a).sum, by simpa only [one_mul] using hsum, by simpa only [mul_one] using hs, ?_⟩
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hi
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    intro t ht ht'
    rw [one_mul]
    exact hv j hj t (h1.trans ht) (ht'.trans h2)
  · intro t ht hgap
    have hx := List.all_eq_true.mp hl t (List.mem_range.mpr ht)
    simp only [hgap, decide_false, Bool.false_or] at hx
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hx
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    obtain ⟨T,hT,hv⟩ := hv j hj t h1 h2
    exact ⟨T,hT.trans hsub,hv⟩

private lemma core_cover {a d : ℕ} (ha : 1 ≤ a) (ha' : a < 11)
    (hd : a = 1 → 3 ∣ d) (hgap : 2 ≤ a → d ∉ gaps) :
    ∃ c u : ℕ, c ≤ 3 ∧ d = c * u ∧ Cover c (531441 * 5^a) ∧
      (u < 23 → ∃ T ⊆ (531441 * 5^a).properDivisors, ∑ z ∈ T, z = d) := by
  rcases ha.eq_or_lt with he | he
  · subst a
    obtain ⟨u,hu⟩ := hd rfl
    obtain ⟨hsum,hcov⟩ := pairs_cover blocks (by decide +kernel)
    have hsub : paired blocks ⊆ (531441 * 5^1).properDivisors := by
      have h0 : ∀ x ∈ paired blocks, (531441 * 5^1) % x = 0 ∧ x < 531441 * 5^1 := by
        decide +kernel
      intro d h
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero (h0 d h).1,(h0 d h).2⟩
    refine ⟨3,u,by decide,hu,⟨_,hsub,_,hsum,by decide +kernel,?_⟩,?_⟩
    · intro t _ ht
      exact hcov t (le_trans ht (Nat.sub_le _ _))
    · intro hlow
      have hblocks : 23 ≤ 3 + blocks.sum := by decide +kernel
      obtain ⟨T,hT,hS⟩ := hcov u (by omega)
      exact ⟨T,hT.trans hsub,hS.trans hu.symm⟩
  · obtain ⟨hc,hl⟩ := base_cover he ha'
    exact ⟨1,d,by decide,(one_mul _).symm,hc,fun h => hl d h (hgap he)⟩

private lemma lift_cover {m p c : ℕ} (hc3 : c ≤ 3) (a : ℕ) (hc : Cover c m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 6 * (46 + p * 23) ≤ m) : Cover c (m * p^a) := by
  obtain ⟨A,hsub,S,hsum,hs,hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  have hs' : 3 * m ≤ 4 * 3 * S := hs.trans (Nat.mul_le_mul_right S (Nat.mul_le_mul_left 4 hc3))
  obtain ⟨B,hB,hS,hV⟩ := cover_mul_prime_pow_sym hsum (by decide) hp.two_le hd
    (by omega) hiv a
  refine ⟨B, ?_, _, hS, ?_, hV⟩
  · intro d h
    obtain ⟨x,hx,j,hj,rfl⟩ := hB d h
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)

private lemma tail_upper (z p q r s t i j k l h a b : ℕ)
    (hz : 19 ≤ z) (hp : 19 ≤ p) (hq : 19 ≤ q) (hr : 19 ≤ r) (hs : 19 ≤ s) (ht : 19 ≤ t) :
    3 * (797161 * sigmaPE 5 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h)) ≤
    8 * (531441 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h)) := by
  have h1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) (le_refl 5) a).le
  have h2 := (sigmaPE_mul_sub_lt_of_le (by decide) hz b).le
  have h3 := (sigmaPE_mul_sub_lt_of_le (by decide) hp i).le
  have h4 := (sigmaPE_mul_sub_lt_of_le (by decide) hq j).le
  have h5 := (sigmaPE_mul_sub_lt_of_le (by decide) hr k).le
  have h6 := (sigmaPE_mul_sub_lt_of_le (by decide) hs l).le
  have h7 := (sigmaPE_mul_sub_lt_of_le (by decide) ht h).le
  have h8 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5) h6) h7)
  norm_num at h8
  linarith only [h8, Nat.zero_le (5^a*z^b*(p^i*q^j*r^k*s^l*t^h))]
-- Beyond this cutoff the abundancy ratio is strictly below two.
private lemma prime_limits {a b z p q r s t i j k l h : ℕ}
    (hp : z < p) (hq : p < q) (hr : q < r) (hs : r < s) (ht : s < t)
    (hab : 2 * (531441 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h)) <
      797161 * sigmaPE 5 a * sigmaPE z b *
        (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h)) :
    z < 94 := by
  have h1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) (le_refl 5) a).le
  have hup (w u v : ℕ) (hw : 2 ≤ w) (hu : 2 ≤ u) (hv : 2 ≤ v)
      (hw' : w ≤ z) (hu' : u ≤ p) (hv' : v ≤ q) :=
    have h2 := (sigmaPE_mul_sub_lt_of_le hw hw' b).le
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul
        (sigmaPE_mul_sub_lt_of_le hu hu' i).le (sigmaPE_mul_sub_lt_of_le hv hv' j).le)
        (sigmaPE_mul_sub_lt_of_le hv (hv'.trans hr.le) k).le)
        (sigmaPE_mul_sub_lt_of_le hv (hv'.trans (hr.le.trans hs.le)) l).le)
        (sigmaPE_mul_sub_lt_of_le hv (hv'.trans (hr.le.trans (hs.le.trans ht.le))) h).le)
  have hn := Nat.zero_le (5^a*z^b*(p^i*q^j*r^k*s^l*t^h))
  by_contra! hbad
  have h' := hup 94 94 94 (by decide) (by decide) (by decide) hbad (by omega) (by omega)
  norm_num at h'
  linarith only [hn,hab,h']


private lemma end_bounds {a b z p q r s t i j k l h : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hz : 19 ≤ z) (hp : z < p) (hq : p < q) (hr : q < r) (hs : r < s) (ht : s < t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hn : 531441 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h) < 10^21) :
    a < 11 ∧ b < 7 ∧ s ≤ 60000 ∧ t ≤ 160000000 ∧
    i < 7 ∧ j < 7 ∧ p < 457 ∧ q < 1011 := by
  have h1 : p ≤ p^i := Nat.le_self_pow (by omega) _
  have h2 : q ≤ q^j := Nat.le_self_pow (by omega) _
  have h3 : r ≤ r^k := Nat.le_self_pow (by omega) _
  have h4 : s ≤ s^l := Nat.le_self_pow (by omega) _
  have h5 : t ≤ t^h := Nat.le_self_pow (by omega) _
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hn
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h'
    suffices 531441 * 5^11 * 19^1 * (19*19*19*19*19) ≤
        531441 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 531441 * 5^1 * 19^7 * (19*19*19*19*19) ≤
        531441 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 531441 * 5^1 * 19^1 * (19*19*19*60000*60000) ≤
        531441 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 531441 * 5^1 * 19^1 * (19*19*19*19*160000000) ≤
        531441 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 531441 * 5^1 * 19^1 * (19^7*19^1*19^1*19^1*19^1) ≤
        531441 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 531441 * 5^1 * 19^1 * (19^1*19^7*19^1*19^1*19^1) ≤
        531441 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 531441 * 5^1 * 19^1 * (457*457*457*457*457) ≤
        531441 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 531441 * 5^1 * 19^1 * (19*1011*1011*1011*1011) ≤
        531441 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬p ∣ m*q^e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

private lemma cover_end {c : ℕ} (hc3 : c ≤ 3) {a b z p q r s t : ℕ} (i j k l h : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hz : z.Prime) (hz0 : 19 ≤ z) (hz1 : z < 94) (hzp : z < p)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hsmax : s ≤ 60000) (htmax : t ≤ 160000000)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hc : Cover c (531441 * 5^a)) :
    Cover c (531441 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h)) := by
  have hcop {u : ℕ} (hu : u.Prime) (hu0 : z ≤ u) : ¬u ∣ 531441 * 5^a := by
    apply not_dvd_extend a hu _ (by decide) (by omega)
    change ¬u ∣ 3^12
    exact fun hd => show False from (show 3 < u by omega).not_ge
      (Nat.le_of_dvd (by decide) (hu.dvd_of_dvd_pow hd))
  have hm : 2657205 ≤ 531441 * 5^a := Nat.mul_le_mul_left 531441 (Nat.pow_le_pow_right (by decide : 0 < 5) ha)
  have c0 := lift_cover hc3 b hc hz (hcop hz le_rfl) (by omega)
  have hm0 : 50486895 ≤ 531441 * 5^a * z^b :=
    Nat.mul_le_mul hm (hz0.trans (Nat.le_self_pow (by omega : b ≠ 0) z))
  have cop1 {u : ℕ} (hu : u.Prime) (hu0 : z < u) : ¬u ∣ 531441 * 5^a * z^b :=
    not_dvd_extend b hu (hcop hu (by omega)) (by omega) hu0
  have c1 := lift_cover hc3 i c0 hp (cop1 hp (by omega)) (by omega)
  have hm1 : 959251005 ≤ 531441 * 5^a * z^b * p^i :=
    Nat.mul_le_mul hm0 ((by omega : 19 ≤ p).trans (Nat.le_self_pow (by omega) _))
  have cop2 {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ 531441 * 5^a * z^b * p^i :=
    not_dvd_extend i hu (cop1 hu (by omega)) (by omega) hu0
  have c2 := lift_cover hc3 j c1 hq (cop2 hq (by omega)) (by omega)
  have hm2 : 18225769095 ≤ 531441 * 5^a * z^b * p^i * q^j :=
    Nat.mul_le_mul hm1 ((by omega : 19 ≤ q).trans (Nat.le_self_pow (by omega) _))
  have cop3 {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬u ∣ 531441 * 5^a * z^b * p^i * q^j :=
    not_dvd_extend j hu (cop2 hu (by omega)) (by omega) hu0
  have c3 := lift_cover hc3 k c2 hr (cop3 hr (by omega)) (by omega)
  have hm3 : 346289612805 ≤ 531441 * 5^a * z^b * p^i * q^j * r^k :=
    Nat.mul_le_mul hm2 ((by omega : 19 ≤ r).trans (Nat.le_self_pow (by omega) _))
  have cop4 {u : ℕ} (hu : u.Prime) (hu0 : r < u) : ¬u ∣ 531441 * 5^a * z^b * p^i * q^j * r^k :=
    not_dvd_extend k hu (cop3 hu (by omega)) (by omega) hu0
  have c4 := lift_cover hc3 l c3 hs (cop4 hs (by omega)) (by omega)
  have hm4 : 6579502643295 ≤ 531441 * 5^a * z^b * p^i * q^j * r^k * s^l :=
    Nat.mul_le_mul hm3 ((by omega : 19 ≤ s).trans (Nat.le_self_pow (by omega) _))
  have cop5 {u : ℕ} (hu : u.Prime) (hu0 : s < u) : ¬u ∣ 531441 * 5^a * z^b * p^i * q^j * r^k * s^l :=
    not_dvd_extend l hu (cop4 hu (by omega)) (by omega) hu0
  have c5 := lift_cover hc3 h c4 ht (cop5 ht (by omega)) (by omega)
  simpa only [mul_assoc] using c5
private lemma odd_obstruction {x y m S d w : ℕ}
    (hb : m*x < 10^21) (heq : 2*m*x + d = S*y)
    (hmod : (2*m*w+1) % S = 0) (hbound : 10^21 ≤ m*((w*d) % S)) : False := by
  have hr : x % S = (w*d) % S := by
    have he : (2*m*w+1)*x + w*d = S*(w*y) + x := by
      linear_combination w * heq
    have he' := congrArg (· % S) he
    rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at he'
    exact he'.symm
  rw [← hr] at hbound
  exact hb.not_ge (hbound.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))

private lemma necessary {m S d x y lo : ℕ} (hx : lo ≤ x)
    (hsize : m*x < 10^21) (he : 2*m*x + d = S*y) : survives m S lo d = true := by
  apply decide_eq_true
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left m hx) hsize, ?_⟩
  have hmod := congrArg (· % Nat.gcd (2*m) S) he
  rw [Nat.mul_mod _ y, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), zero_mul,
    Nat.zero_mod, Nat.add_mod, Nat.mul_mod _ x, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
    zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at hmod
  exact hmod

private lemma candidate_mem {p : ℕ} (hh : p < 1011) (hp : p.Prime) (hl : 19 ≤ p) :
    p ∈ candidates := by
  have hc := List.all_eq_true.mp candidates_ok p (List.mem_range.mpr hh)
  simpa [hp, hl.not_gt] using hc

private lemma no_two {m S q d x y : ℕ} (hx : q^3 ≤ x) (hsize : m*x < 10^21)
    (he : 2*m*x + d = S*y) (hck : checkTwo m S q d = true) : False := by
  have hsur := necessary hx hsize he
  simp only [checkTwo, hsur, Bool.not_true, Bool.false_or] at hck
  split at hck
  case isFalse =>
    simp only [decide_eq_true_eq] at hck
    exact odd_obstruction hsize he hck.1 hck.2
  rename_i heven
  simp only [decide_eq_true_eq] at hck
  obtain ⟨hmod,hbound⟩ := hck
  let w := euclid (S/2) 128 (S/2) m 0 (S/2 - 1)
  change (m*w + 1) % (S/2) = 0 at hmod
  change 10^21 ≤ m*((w*(d/2)) % (S/2)) at hbound
  have hhalf : m*x + d/2 = S/2*y := by
    rw [heven, mul_assoc, mul_assoc] at he
    omega
  have hr : x % (S/2) = (w*(d/2)) % (S/2) := by
    have he' : (m*w+1)*x + w*(d/2) = (S/2)*(w*y) + x := by
      linear_combination w * hhalf
    have hm := congrArg (· % (S/2)) he'
    rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at hm
    exact hm.symm
  rw [← hr] at hbound
  exact hsize.not_ge (hbound.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))

private lemma no_gap {a b z p q r i j d x y : ℕ}
    (ha : 2 ≤ a) (ha' : a < 11) (hb : 1 ≤ b) (hb' : b < 7)
    (hz : z.Prime) (hp : p.Prime) (hq : q.Prime)
    (hz0 : 19 ≤ z) (hzp : z < p) (hpq : p < q) (hqr : q < r)
    (hz1 : z < 94) (hp1 : p < 457) (hq1 : q < 1011)
    (hi : 1 ≤ i) (hi' : i < 7) (hj : 1 ≤ j) (hj' : j < 7)
    (hr : r^3 ≤ x)
    (hsize : 531441 * 5^a * z^b * (p^i*q^j*x) < 10^21)
    (he : 2 * (531441 * 5^a * z^b * (p^i*q^j*x)) + d =
      797161 * sigmaPE 5 a * sigmaPE z b * (sigmaPE p i * sigmaPE q j * y))
    (hd : d ∈ gaps) : False := by
  have hxp : 19^5 ≤ p^i*q^j*x := by
    rw [show 19^5 = 19^1*19^1*19^3 by decide]
    apply Nat.mul_le_mul _ ((Nat.pow_le_pow_left (by omega : 19 ≤ r) 3).trans hr)
    gcongr <;> omega
  have hxz : 19^6 ≤ z^b*(p^i*q^j*x) := by
    rw [show 19^6 = 19^1*19^5 by decide]
    exact Nat.mul_le_mul (by gcongr; omega) hxp
  have hc := List.all_eq_true.mp gaps_ok a
    (List.mem_map.mpr ⟨a-2, List.mem_range.mpr (by omega), by omega⟩)
  have h := List.all_eq_true.mp hc d hd
  rw [← mul_assoc 2] at he
  have hs := necessary hxp hsize he
  have hsize' := hsize
  have he' := he
  rw [mul_assoc _ (z^b)] at hsize'
  rw [← mul_assoc 2 _ (z^b), mul_assoc _ (z^b), mul_assoc _ (sigmaPE z b)] at he'
  have hsu := necessary hxz hsize' he'
  simp only [checkGap, hsu, Bool.not_true, Bool.false_or] at h
  have hz' := List.all_eq_true.mp h z (candidate_mem (by omega) hz hz0)
  simp only [hz1.not_ge, decide_false, Bool.false_or] at hz'
  have h0 := List.all_eq_true.mp hz' b
    (List.mem_map.mpr ⟨b-1, List.mem_range.mpr (by omega), by omega⟩)
  simp only [checkFirst, hs, Bool.not_true, Bool.false_or] at h0
  have h' := List.all_eq_true.mp h0 p (candidate_mem (by omega) hp (by omega))
  simp only [hzp.not_ge, hp1.not_ge, or_self, decide_false, Bool.false_or] at h'
  have hp' := List.all_eq_true.mp h' i
    (List.mem_map.mpr ⟨i-1, List.mem_range.mpr (by omega), by omega⟩)
  have hxq : p^4 ≤ q^j*x := by
    rw [show p^4 = p^1*p^3 by ring]
    apply Nat.mul_le_mul _ ((Nat.pow_le_pow_left (by omega : p ≤ r) 3).trans hr)
    gcongr
    omega
  rw [mul_assoc (p^i), ← mul_assoc _ (p^i)] at hsize
  rw [mul_assoc (p^i), ← mul_assoc _ (p^i), mul_assoc 2 _ (p^i),
    mul_assoc (sigmaPE p i), ← mul_assoc _ (sigmaPE p i)] at he
  have hs' := necessary hxq hsize he
  simp only [checkOne, hs', Bool.not_true, Bool.false_or] at hp'
  have h'' := List.all_eq_true.mp hp' q (candidate_mem hq1 hq (by omega))
  have hq4 : q^4 ≤ q^j*x := by
    rw [show q^4 = q^1*q^3 by ring]
    exact Nat.mul_le_mul (by gcongr; omega) ((Nat.pow_le_pow_left hqr.le 3).trans hr)
  have hlim := lt_of_le_of_lt (Nat.mul_le_mul_left _ hq4) hsize
  simp only [hpq.not_ge, hlim.not_ge, or_self, decide_false, Bool.false_or] at h''
  have hq' := List.all_eq_true.mp h'' j
    (List.mem_map.mpr ⟨j-1, List.mem_range.mpr (by omega), by omega⟩)
  rw [← mul_assoc _ (q^j)] at hsize
  rw [← mul_assoc _ (q^j), mul_assoc 2 _ (q^j), ← mul_assoc _ (sigmaPE q j)] at he
  exact no_two ((Nat.pow_le_pow_left hqr.le 3).trans hr) hsize he hq'


private lemma proper_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdm,hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdm.trans h, hdlt.trans_le (Nat.le_of_dvd hn h)⟩

set_option maxHeartbeats 1000000 in
private lemma excludes_six {n a b z p q r s t i j k l h : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hz0 : 19 ≤ z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hn : n = 531441 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h))
    (hsig : ∑ d ∈ n.divisors, d = 797161 * sigmaPE 5 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h))
    (hnmax : n < 10^21) (hw : n.Weird) : False := by
  have hnpos : 0 < n := by
    rw [hn]
    have := hz.pos
    have := hp.pos
    have := hq.pos
    have := hr.pos
    have := hs.pos
    have := ht.pos
    positivity
  have hnmin : 2657205 ≤ n := by
    rw [hn]
    have hprefix : 2657205 ≤ 531441 * 5^a :=
      Nat.mul_le_mul_left 531441 (Nat.pow_le_pow_right (by decide : 0 < 5) ha)
    apply le_trans hprefix
    exact Nat.le_of_dvd (by rw [← hn]; exact hnpos) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hAb : 2*n < ∑ d ∈ n.divisors, d := by
    have hAb' : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  let d := (∑ z ∈ n.divisors, z) - 2*n
  have hd : 2*n + d = ∑ z ∈ n.divisors, z := Nat.add_sub_of_le hAb.le
  apply hw.2
  suffices ∃ T ⊆ n.properDivisors, ∑ z ∈ T, z = d by
    obtain ⟨T,hT,hS⟩ := this
    exact pseudoperfect_of_complement hnpos hAb hT hS
  have hbound := hnmax
  rw [hn] at hbound
  obtain ⟨ha',hb',hsmax,htmax,hi',hj',hp1,hq1⟩ :=
    end_bounds ha hb hz0 hzp hpq hqr hrs hst hi hj hk hl hh hbound
  have hAb' := hAb
  rw [hsig, hn] at hAb'
  have hz1 :=
    prime_limits (a := a) (b := b) (i := i) (j := j) (k := k) (l := l) (h := h)
      hzp hpq hqr hrs hst hAb'
  have hdm : 531441 * 5^a ∣ n := by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h3 : a = 1 → 3 ∣ d := by
    intro he
    have h3n : 3 ∣ n := (by decide : 3 ∣ 531441).trans ((dvd_mul_right _ _).trans hdm)
    have h3s : 3 ∣ ∑ z ∈ n.divisors, z := by
      rw [hsig,he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (by decide : 3 ∣ sigmaPE 5 1) _) _) _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h3n 2)).mp (hd.symm ▸ h3s)
  have hg : 2 ≤ a → d ∉ gaps := by
    intro ha2 hgap
    rw [hsig, hn] at hd
    rw [mul_assoc _ (s^l), mul_assoc _ (r^k)] at hbound hd
    rw [mul_assoc _ (sigmaPE s l), mul_assoc _ (sigmaPE r k)] at hd
    refine no_gap (x := r^k*(s^l*t^h)) (y := sigmaPE r k * (sigmaPE s l * sigmaPE t h))
      ha2 ha' hb hb' hz hp hq hz0 hzp hpq hqr hz1 hp1 hq1 hi hi' hj hj' ?_ hbound hd hgap
    · rw [show r^3 = r^1*(r^1*r^1) by ring]
      gcongr <;> omega
  obtain ⟨c,u,hc3,hu,hc,hsmall⟩ := core_cover ha ha' h3 hg
  by_cases hlow : u < 23
  · obtain ⟨T,hT,hS⟩ := hsmall hlow
    exact ⟨T, hT.trans (proper_mono hdm hnpos), hS⟩
  · have hcov := cover_end hc3 i j k l h ha hb hz hz0 hz1 hzp hp hq hr hs ht hpq hqr hrs hst hsmax htmax hi hj hk hl hc
    rw [← hn] at hcov
    obtain ⟨A,hA,S,_,hsize,hinterval⟩ := hcov
    have hub : 3 * (∑ z ∈ n.divisors, z) ≤ 8*n := by
      rw [hsig, hn]
      exact tail_upper z p q r s t i j k l h a b hz0 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hupp : u ≤ S - 23 := by
      by_contra! hbad
      have hlt : S ≤ u + 23 := by omega
      have hlt' := Nat.mul_le_mul_left c hlt
      rw [mul_add] at hlt'
      rw [mul_assoc] at hsize
      omega
    obtain ⟨T,hT,hS⟩ := hinterval u (by omega) hupp
    exact ⟨T,hT.trans hA,hS.trans hu.symm⟩

end OddTwelveSix

open OddTwelveSix

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hw _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', a⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, ha, _⟩
  have he3 : e3 = 12 := (he3_eq rfl).symm
  subst e3
  rcases ys with _ | ⟨⟨z,b⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨⟨t,h⟩, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hz0,_,hz,_,hb,hzp,_,hp,_,hi,hpq,_,hq,_,hj,hqr,_,hr,_,hk,hrs,_,hs,_,hl,hst,_,ht,_,hh,_⟩
  have hn : n = 531441 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h) := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hsig : ∑ d ∈ n.divisors, d = 797161 * sigmaPE 5 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h) := by
    have hs' := sum_divisors_eq_prod_sigmaPE _ hgood.1 hgood.2
    dsimp only [n]
    rw [hs']
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, show sigmaPE 3 12 = 797161 by decide]
    ring
  exact excludes_six ha hb hz hp hq hr hs ht hz0 (by omega) (by omega) (by omega) (by omega) (by omega)
    hi hj hk hl hh hn hsig hnmax hw

