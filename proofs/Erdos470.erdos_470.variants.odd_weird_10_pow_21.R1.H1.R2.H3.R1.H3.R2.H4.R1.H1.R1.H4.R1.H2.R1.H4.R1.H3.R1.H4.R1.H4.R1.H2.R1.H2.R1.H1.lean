import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 6, true), (5, 2, false), (29, 1, false)] 31 5 (10 ^ 21) ∧     closes [(3, 6, true), (5, 2, false), (31, 1, false)] 33 5 (10 ^ 21) ∧     closes [(3, 6, true), (5, 2, false), (37, 1, false)] 39 5 (10 ^ 21) ∧     closes [(3, 6, true), (5, 2, false), (43, 1, false)] 45 5 (10 ^ 21) ∧     closes [(3, 6, true), (5, 2, false), (41, 1, false)] 45 5 (10 ^ 21)) →   closes [(3, 6, true), (5, 1, false)] 25 6 (10 ^ 21)

-- For v₅ = 1, lift a complete interval of multiples of three from 3645.
-- For v₅ ≥ 2 the hypotheses for 29,31,37 leave all six primes ≥41.
-- Lift ordinary intervals in this last case, excluding the four small gaps
-- by a modular inverse certificate.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddSixCutoffTwentyFive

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

private def gaps : List ℕ := [2,7,11,22]

private def base (a : ℕ) : List ℕ :=
  (((List.range 7).flatMap fun i =>
    (List.range (a + 1)).map fun j => 3 ^ i * 5 ^ j).insertionSort (· ≥ ·)).tail

private def checkBase (a : ℕ) : Bool :=
  let L := base a
  let m := 729 * 5 ^ a
  let I := subsetSumIvs L
  nodupBool L && L.all (fun d => decide (m % d = 0 ∧ d < m)) &&
    decide (m ≤ 2 * L.sum) &&
    I.any (fun j => decide (j.1 ≤ 23 ∧ L.sum - 23 ≤ j.2)) &&
    (List.range 23).all (fun t => decide (t ∈ gaps) || I.any fun j => decide (j.1 ≤ t ∧ t ≤ j.2))

set_option maxHeartbeats 3000000 in
private lemma base_ok : ((List.range 11).map (· + 2)).all checkBase = true := by
  decide +kernel

-- Write n = m * x with m = 3^6 * 5^a * z^b * p^i * q^j.
-- We need 2*m*x + d = S*y, where S = sigma(m), y = sigma(x).
-- Prune prefixes by the size bound and gcd(2*m,S) | d.
private def survives (m S lo d : ℕ) : Bool :=
  decide (m*lo < 10^21 ∧ d % Nat.gcd (2*m) S = 0)

private def candidates : List ℕ :=
  [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251]

private lemma candidates_ok : (List.range 257).all (fun p =>
    decide (p < 41 ∨ ¬p.Prime) || decide (p ∈ candidates)) = true := by
  decide +kernel

-- A bounded Euclidean algorithm produces a proposed inverse of -m
-- modulo t. The certificate checks the inverse before using it.
private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

private def admissible (x y r : ℕ) : Bool :=
  x % r == 0 && (x % (r*r) == 0 || y % (r+1) == 0)

private def checkResidues (m S w d : ℕ) (valid : ℕ → ℕ → Bool) : Bool :=
  let x₀ := (w * d) % S
  let K := (10^21 / m) / S
  decide (0 < S ∧ (m*w+1) % S = 0) &&
    (List.range (K+1)).all fun k =>
      let x := x₀ + S*k
      !(valid x ((m*x+d)/S))

-- A lower bound u for all three primes gives y*(u-1)^3 ≤ x*u^3.
private def smallPrimes : List ℕ :=
  (List.range 200).filter fun t => decide (39 ≤ t ∧ t.gcd 7420738134810 = 1)

private def tailPossible (q m x y : ℕ) : Bool :=
  decide (m*x < 10^21 ∧ q^3 ≤ x ∧ y*(q-1)^3 ≤ x*q^3 ∧ x.gcd 7420738134810 = 1) &&
    (decide (y*199^3 ≤ x*200^3) || smallPrimes.any (fun r => admissible x y r &&
      decide (q < r ∧ r^3 ≤ x ∧ y*(r-1)^3 ≤ x*r^3)))

private def exps := (List.range 5).map (· + 1)

private def checkTwo (m S q d : ℕ) : Bool :=
  !survives m S (q^3) d ||
    (if S = 2 * (S/2) then
      checkResidues m (S/2) (euclid (S/2) 128 (S/2) m 0 (S/2 - 1)) (d/2) (tailPossible q m)
    else
      let w := euclid S 128 S (2*m) 0 (S - 1)
      decide ((2*m*w+1) % S = 0 ∧ 10^21 ≤ m*((w*d) % S)))

private def checkOne (m S p d : ℕ) : Bool :=
  !survives m S (p^4) d || candidates.all fun q => decide (q ≤ p) ||
    exps.all fun j => checkTwo (m*q^j) (S*sigmaPE q j) q d

private def checkFirst (m S z d : ℕ) : Bool :=
  !survives m S (41^5) d || candidates.all fun p => decide (p ≤ z ∨ 125 ≤ p) ||
    exps.all fun i => checkOne (m*p^i) (S*sigmaPE p i) p d

private def checkGap (a d : ℕ) : Bool :=
  let m := 729 * 5^a
  let S := 1093 * sigmaPE 5 a
  !survives m S (41^6) d || candidates.all fun z => decide (93 ≤ z) ||
    exps.all fun b => checkFirst (m*z^b) (S*sigmaPE z b) z d

set_option maxHeartbeats 24000000 in
private lemma gaps_ok : ((List.range 11).map (· + 2)).all (fun a =>
    gaps.all (checkGap a)) = true := by
  decide +kernel


-- Cover all multiples c*t with L ≤ t ≤ S-L. The bound m ≤ w*S
-- determines how large a new prime can be introduced at the next step.
private def Cover (c w L m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, ∃ S, (∑ d ∈ A, d) = c * S ∧ m ≤ w * S ∧
    ∀ t, L ≤ t → t ≤ S - L → ∃ T ⊆ A, ∑ d ∈ T, d = c * t

private lemma scaled_base : Cover 3 4 1 3645 := by
  have hn : (base 1).Nodup := nodup_of_nodupBool (by decide +kernel)
  have hsum : (∑ d ∈ (base 1).toFinset, d) = 3*971 := by
    rw [List.sum_toFinset _ hn]; decide +kernel
  have hd : (base 1).all (fun d => decide (3645 % d = 0 ∧ d < 3645)) = true := by decide +kernel
  refine ⟨_, ?_, 971, hsum, by decide, ?_⟩
  · intro d hd'
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  · have hv : (List.range 971).all (fun t => (subsetSumIvs (base 1)).any
        fun j => decide (j.1 ≤ 3*t ∧ 3*t ≤ j.2)) = true := by decide +kernel
    intro t _ ht
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp hv t (List.mem_range.mpr (by omega)))
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    exact validIvs_subsetSumIvs (base 1) hn j hj _ h1 h2

private lemma base_cover {a : ℕ} (ha : 2 ≤ a) (ha' : a < 13) :
    Cover 1 2 23 (729 * 5 ^ a) ∧
    ∀ t < 23, t ∉ gaps → ∃ T ⊆ (729 * 5 ^ a).properDivisors, ∑ d ∈ T, d = t := by
  have ck := List.all_eq_true.mp base_ok a
    (List.mem_map.mpr ⟨a-2, List.mem_range.mpr (by omega), by omega⟩)
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨⟨⟨hn,hd⟩,hs⟩,hi⟩,hl⟩ := ck
  have hnodup := nodup_of_nodupBool hn
  have hsum : (∑ d ∈ (base a).toFinset, d) = (base a).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  have hsub : (base a).toFinset ⊆ (729 * 5 ^ a).properDivisors := by
    intro d hd'
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have hv := validIvs_subsetSumIvs (base a) hnodup
  constructor
  · refine ⟨_, hsub, (base a).sum, by simpa only [one_mul] using hsum, hs, ?_⟩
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

private lemma lift_cover {m p c w L : ℕ} (a : ℕ) (hc : Cover c w L m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : w * (2*L + p*L) ≤ m) (hw : 0 < w := by decide)
    (hL : 0 < L := by decide) : Cover c w L (m * p^a) := by
  obtain ⟨A,hsub,S,hsum,hs,hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  have hstep := Nat.le_of_mul_le_mul_left (hsize.trans hs) hw
  obtain ⟨B,hB,hS,hV⟩ := cover_mul_prime_pow_sym hsum hL hp.two_le hd
    (by omega) hiv a
  refine ⟨B, ?_, _, hS, ?_, hV⟩
  · intro d h
    obtain ⟨x,hx,j,hj,rfl⟩ := hB d h
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)

private lemma is_admissible {x y p e : ℕ} (he : 0 < e)
    (hx : p^e ∣ x) (hy : sigmaPE p e ∣ y) : admissible x y p = true := by
  have h1 := Nat.dvd_trans (dvd_pow_self p he.ne') hx
  simp only [admissible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨Nat.mod_eq_zero_of_dvd h1, ?_⟩
  rcases (show e = 1 ∨ 2 ≤ e by omega) with rfl | h
  · right
    apply Nat.mod_eq_zero_of_dvd
    simpa [sigmaPE, add_comm] using hy
  · left
    rw [← pow_two]
    exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow p h).trans hx)

private lemma residue_obstruction {x y m S d w : ℕ} {valid : ℕ → ℕ → Bool} (hm : 0 < m) (hb : m*x < 10^21)
    (heq : m*x + d = S*y) (hpair : valid x y = true)
    (ok : checkResidues m S w d valid = true) : False := by
  simp only [checkResidues, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hS,hmod⟩,hall⟩ := ok
  have hr : x % S = (w*d) % S := by
    have he : (m*w+1)*x + w*d = S*(w*y) + x := by
      linear_combination w * heq
    have he' := congrArg (· % S) he
    rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at he'
    exact he'.symm
  let k := x / S
  have hk : k ≤ 10^21 / m / S := Nat.div_le_div_right
    ((Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hb.le))
  have hj := List.all_eq_true.mp hall k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hx : (w*d) % S + S*k = x := by rw [← hr]; exact Nat.mod_add_div x S
  have hy : (m*x+d)/S = y := by rw [heq, Nat.mul_div_cancel_left _ hS]
  simp only [hx, hy, hpair, Bool.not_true, Bool.false_eq_true] at hj
private lemma tail_upper (z p q r s t i j k l h a b : ℕ)
    (hz : 41 ≤ z) (hp : 41 ≤ p) (hq : 41 ≤ q) (hr : 41 ≤ r) (hs : 41 ≤ s) (ht : 41 ≤ t) :
    3 * (1093 * sigmaPE 5 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h)) ≤
    7 * (729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h)) := by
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
-- Beyond these cutoffs the abundancy ratio is strictly below two.
private lemma prime_limits {a b z p q r s t i j k l h : ℕ}
    (hz : 41 ≤ z) (hp : z < p) (hq : p < q) (hr : q < r) (hs : r < s) (ht : s < t)
    (hab : 2 * (729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h)) <
      1093 * sigmaPE 5 a * sigmaPE z b *
        (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h)) :
    z < 93 ∧ p < 125 ∧ q < 257 := by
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
  refine ⟨?_,?_,?_⟩
  · by_contra! hbad
    have h' := hup 93 93 93 (by decide) (by decide) (by decide) hbad (by omega) (by omega)
    norm_num at h'
    linarith only [hn,hab,h']
  · by_contra! hbad
    have h' := hup 41 125 125 (by decide) (by decide) (by decide) hz hbad (by omega)
    norm_num at h'
    linarith only [hn,hab,h']
  · by_contra! hbad
    have h' := hup 41 41 257 (by decide) (by decide) (by decide) hz (by omega) hbad
    norm_num at h'
    linarith only [hn,hab,h']


private lemma end_bounds {a b z p q r s t i j k l h : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hz : 41 ≤ z) (hp : z < p) (hq : p < q) (hr : q < r) (hs : r < s) (ht : s < t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hn : 729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h) < 10^21) :
    a < 13 ∧ b < 6 ∧ s ≤ 140000 ∧ t ≤ 474000000 ∧
    i < 6 ∧ j < 6 ∧ r < 9269 := by
  have h1 : p ≤ p^i := Nat.le_self_pow (by omega) _
  have h2 : q ≤ q^j := Nat.le_self_pow (by omega) _
  have h3 : r ≤ r^k := Nat.le_self_pow (by omega) _
  have h4 : s ≤ s^l := Nat.le_self_pow (by omega) _
  have h5 : t ≤ t^h := Nat.le_self_pow (by omega) _
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hn
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h'
    suffices 729 * 5^13 * 41^1 * (41*41*41*41*41) ≤
        729 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 729 * 5^2 * 41^6 * (41*41*41*41*41) ≤
        729 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 729 * 5^2 * 41^1 * (41*41*41*140000*140000) ≤
        729 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 729 * 5^2 * 41^1 * (41*41*41*41*474000000) ≤
        729 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 729 * 5^2 * 41^1 * (41^6*41^1*41^1*41^1*41^1) ≤
        729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 729 * 5^2 * 41^1 * (41^1*41^6*41^1*41^1*41^1) ≤
        729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 729 * 5^2 * 41^1 * (41*41*9269*9269*9269) ≤
        729 * 5^a * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬p ∣ m*q^e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

private lemma cover_end {a b z p q r s t : ℕ} (i j k l h : ℕ)
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hz : z.Prime) (hz0 : 41 ≤ z) (hz1 : z < 93) (hp1 : p < 125) (hzp : z < p)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hsmax : s ≤ 140000) (htmax : t ≤ 474000000)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hc : Cover 1 2 23 (729 * 5^a)) :
    Cover 1 2 23 (729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h)) := by
  have hcop {u : ℕ} (hu : u.Prime) (hu0 : z ≤ u) : ¬u ∣ 729 * 5^a := by
    apply not_dvd_extend a hu _ (by decide) (by omega)
    change ¬u ∣ 3^6
    exact fun hd => show False from (show 3 < u by omega).not_ge
      (Nat.le_of_dvd (by decide) (hu.dvd_of_dvd_pow hd))
  have hm : 18225 ≤ 729 * 5^a := Nat.mul_le_mul_left 729 (Nat.pow_le_pow_right (by decide : 0 < 5) ha)
  have c0 := lift_cover b hc hz (hcop hz le_rfl) (by omega)
  have hm0 : 747225 ≤ 729 * 5^a * z^b :=
    Nat.mul_le_mul hm (hz0.trans (Nat.le_self_pow (by omega : b ≠ 0) z))
  have cop1 {u : ℕ} (hu : u.Prime) (hu0 : z < u) : ¬u ∣ 729 * 5^a * z^b :=
    not_dvd_extend b hu (hcop hu (by omega)) (by omega) hu0
  have c1 := lift_cover i c0 hp (cop1 hp (by omega)) (by omega)
  have hm1 : 30636225 ≤ 729 * 5^a * z^b * p^i :=
    Nat.mul_le_mul hm0 ((by omega : 41 ≤ p).trans (Nat.le_self_pow (by omega) _))
  have cop2 {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ 729 * 5^a * z^b * p^i :=
    not_dvd_extend i hu (cop1 hu (by omega)) (by omega) hu0
  have c2 := lift_cover j c1 hq (cop2 hq (by omega)) (by omega)
  have hm2 : 1256085225 ≤ 729 * 5^a * z^b * p^i * q^j :=
    Nat.mul_le_mul hm1 ((by omega : 41 ≤ q).trans (Nat.le_self_pow (by omega) _))
  have cop3 {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬u ∣ 729 * 5^a * z^b * p^i * q^j :=
    not_dvd_extend j hu (cop2 hu (by omega)) (by omega) hu0
  have c3 := lift_cover k c2 hr (cop3 hr (by omega)) (by omega)
  have hm3 : 51499494225 ≤ 729 * 5^a * z^b * p^i * q^j * r^k :=
    Nat.mul_le_mul hm2 ((by omega : 41 ≤ r).trans (Nat.le_self_pow (by omega) _))
  have cop4 {u : ℕ} (hu : u.Prime) (hu0 : r < u) : ¬u ∣ 729 * 5^a * z^b * p^i * q^j * r^k :=
    not_dvd_extend k hu (cop3 hu (by omega)) (by omega) hu0
  have c4 := lift_cover l c3 hs (cop4 hs (by omega)) (by omega)
  have hm4 : 2111479263225 ≤ 729 * 5^a * z^b * p^i * q^j * r^k * s^l :=
    Nat.mul_le_mul hm3 ((by omega : 41 ≤ s).trans (Nat.le_self_pow (by omega) _))
  have cop5 {u : ℕ} (hu : u.Prime) (hu0 : s < u) : ¬u ∣ 729 * 5^a * z^b * p^i * q^j * r^k * s^l :=
    not_dvd_extend l hu (cop4 hu (by omega)) (by omega) hu0
  have c5 := lift_cover h c4 ht (cop5 ht (by omega)) (by omega)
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

private lemma candidate_mem {p : ℕ} (hh : p < 257) (hp : p.Prime) (hl : 41 ≤ p) :
    p ∈ candidates := by
  have hc := List.all_eq_true.mp candidates_ok p (List.mem_range.mpr hh)
  simpa [hp, hl.not_gt] using hc

private lemma cop_small {p : ℕ} (hp : p.Prime) (hl : 39 ≤ p) : p.gcd 7420738134810 = 1 := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 37) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  have htest : p.gcd 7420738134810 = 1 := by
    change p.Coprime (2*3*5*7*11*13*17*19*23*29*31*37)
    repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)
  exact htest

private def TailTest (r x y : ℕ) : Prop :=
  39 ≤ r ∧ r.Prime ∧ x.gcd 7420738134810 = 1 ∧
    (∀ u, 2 ≤ u → u ≤ r → y*(u-1)^3 ≤ x*u^3)

private lemma valid_tail {q r s j k l : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hq0 : 39 ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) :
    TailTest q (q^j*r^k*s^l) (sigmaPE q j * sigmaPE r k * sigmaPE s l) := by
  refine ⟨hq0,hq,?_,?_⟩
  · have hc1 : q.Coprime 7420738134810 := cop_small hq hq0
    have hc2 : r.Coprime 7420738134810 := cop_small hr (by omega)
    have hc3 : s.Coprime 7420738134810 := cop_small hs (by omega)
    exact ((hc1.pow_left j).mul_left (hc2.pow_left k)).mul_left (hc3.pow_left l)
  · intro u hu huq
    have hg := Nat.mul_le_mul (Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le hu huq j).le
      (sigmaPE_mul_sub_lt_of_le hu (huq.trans hqr) k).le)
      (sigmaPE_mul_sub_lt_of_le hu ((huq.trans hqr).trans hrs) l).le
    convert hg using 1 <;> ring

private lemma no_two {m S q r d x y : ℕ} (hm : 0 < m)
    (hqr : q < r) (hq0 : 2 ≤ q) (htest : TailTest r x y) (hr : r^3 ≤ x) (hsize : m*x < 10^21)
    (he : 2*m*x + d = S*y) (hadm : admissible x y r = true)
    (hck : checkTwo m S q d = true) : False := by
  have hx := (Nat.pow_le_pow_left hqr.le 3).trans hr
  have hsur := necessary hx hsize he
  simp only [checkTwo, hsur, Bool.not_true, Bool.false_or] at hck
  split at hck
  case isFalse =>
    simp only [decide_eq_true_eq] at hck
    exact odd_obstruction hsize he hck.1 hck.2
  rename_i heven
  have hpossible : tailPossible q m x y = true := by
    simp only [tailPossible, Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨hr0,hrp,hcop,hu⟩ := htest
    refine ⟨⟨hsize,hx,hu q hq0 hqr.le,hcop⟩,?_⟩
    · simp only [Bool.or_eq_true]
      by_cases hr1 : r < 200
      · have hmem : r ∈ smallPrimes := List.mem_filter.mpr
          ⟨List.mem_range.mpr hr1, decide_eq_true ⟨hr0,cop_small hrp hr0⟩⟩
        have hbound := hu r (by omega) le_rfl
        exact .inr (List.any_eq_true.mpr
          ⟨r,hmem,by simp [hadm,hqr,hr,hbound]⟩)
      · exact .inl (decide_eq_true (hu 200 (by decide) (by omega)))
  have hhalf : m*x + d/2 = S/2*y := by
    rw [heven, mul_assoc 2, mul_assoc 2] at he
    omega
  exact residue_obstruction hm hsize hhalf hpossible hck

private lemma no_gap {a b z p q r i j d x y : ℕ}
    (ha : 2 ≤ a) (ha' : a < 13) (hb : 1 ≤ b) (hb' : b < 6)
    (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (htest : TailTest r x y)
    (hz0 : 41 ≤ z) (hzp : z < p) (hpq : p < q) (hqr : q < r)
    (hz1 : z < 93) (hp1 : p < 125) (hq1 : q < 257)
    (hi : 1 ≤ i) (hi' : i < 6) (hj : 1 ≤ j) (hj' : j < 6)
    (hr : r^3 ≤ x) (hadm : admissible x y r = true)
    (hsize : 729 * 5^a * z^b * (p^i*q^j*x) < 10^21)
    (he : 2 * (729 * 5^a * z^b * (p^i*q^j*x)) + d =
      1093 * sigmaPE 5 a * sigmaPE z b * (sigmaPE p i * sigmaPE q j * y))
    (hd : d ∈ gaps) : False := by
  have hxp : 41^5 ≤ p^i*q^j*x := by
    rw [show 41^5 = 41^1*41^1*41^3 by decide]
    apply Nat.mul_le_mul _ ((Nat.pow_le_pow_left (by omega : 41 ≤ r) 3).trans hr)
    gcongr <;> omega
  have hxz : 41^6 ≤ z^b*(p^i*q^j*x) := by
    rw [show 41^6 = 41^1*41^5 by decide]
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
  simp only [hpq.not_ge, decide_false, Bool.false_or] at h''
  have hq' := List.all_eq_true.mp h'' j
    (List.mem_map.mpr ⟨j-1, List.mem_range.mpr (by omega), by omega⟩)
  rw [← mul_assoc _ (q^j)] at hsize
  rw [← mul_assoc _ (q^j), mul_assoc 2 _ (q^j), ← mul_assoc _ (sigmaPE q j)] at he
  exact no_two (by have := hz.pos; have := hp.pos; have := hq.pos; positivity) hqr (by omega) htest hr hsize he hadm hq'


private lemma proper_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdm,hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdm.trans h, hdlt.trans_le (Nat.le_of_dvd hn h)⟩

set_option maxHeartbeats 1000000 in
private lemma excludes_six {n a b z p q r s t i j k l h : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hz0 : 41 ≤ z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hn : n = 729 * 5^a * z^b * (p^i*q^j*r^k*s^l*t^h))
    (hsig : ∑ d ∈ n.divisors, d = 1093 * sigmaPE 5 a * sigmaPE z b *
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
  have hnmin : 18225 ≤ n := by
    rw [hn]
    have hprefix : 18225 ≤ 729 * 5^a :=
      Nat.mul_le_mul_left 729 (Nat.pow_le_pow_right (by decide : 0 < 5) ha)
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
  obtain ⟨ha',hb',hsmax,htmax,hi',hj',hr1⟩ :=
    end_bounds ha hb hz0 hzp hpq hqr hrs hst hi hj hk hl hh hbound
  obtain ⟨hc,hsmall⟩ := base_cover ha ha'
  have hAb' := hAb
  rw [hsig, hn] at hAb'
  obtain ⟨hz1,hp1,hq1⟩ :=
    prime_limits (a := a) (b := b) (i := i) (j := j) (k := k) (l := l) (h := h)
      hz0 hzp hpq hqr hrs hst hAb'
  by_cases hlow : d < 23
  · have hdm : 729 * 5^a ∣ n := by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    suffices d ∉ gaps by
      obtain ⟨T,hT,hS⟩ := hsmall d hlow this
      exact ⟨T, hT.trans (proper_mono hdm hnpos), hS⟩
    intro hgap
    rw [hsig, hn] at hd
    rw [mul_assoc _ (s^l), mul_assoc _ (r^k)] at hbound hd
    rw [mul_assoc _ (sigmaPE s l), mul_assoc _ (sigmaPE r k)] at hd
    refine no_gap (x := r^k*(s^l*t^h)) (y := sigmaPE r k * (sigmaPE s l * sigmaPE t h))
      ha ha' hb hb' hz hp hq ?_ hz0 hzp hpq hqr hz1 hp1 hq1 hi hi' hj hj' ?_ ?_ hbound hd hgap
    · simpa only [mul_assoc] using (valid_tail (j := k) (k := l) (l := h) hr hs ht (by omega) (by omega) (by omega))
    · rw [show r^3 = r^1*(r^1*r^1) by ring]
      gcongr <;> omega
    · exact is_admissible hk (dvd_mul_right _ _) (dvd_mul_right _ _)
  · have hcov := cover_end i j k l h ha hb hz hz0 hz1 hp1 hzp hp hq hr hs ht hpq hqr hrs hst hsmax htmax hi hj hk hl hc
    rw [← hn] at hcov
    obtain ⟨A,hA,S,_,hsize,hinterval⟩ := hcov
    have hub : 3 * (∑ z ∈ n.divisors, z) ≤ 7*n := by
      rw [hsig, hn]
      exact tail_upper z p q r s t i j k l h a b hz0 (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨T,hT,hS⟩ := hinterval d (by omega) (by omega)
    exact ⟨T,hT.trans hA,by simpa only [one_mul] using hS⟩

-- The case v₅ = 1 has a different starting interval and weight.
private lemma six_ratio (z p q r s t i j k l h b : ℕ) {v C D : ℕ} (hv : 2 ≤ v)
    (hz : v ≤ z) (hp : v ≤ p) (hq : v ≤ q) (hr : v ≤ r) (hs : v ≤ s) (ht : v ≤ t)
    (hc : C*6558*v^6 ≤ D*3645*(v-1)^6) :
    C * (6558 * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h)) ≤
    D * (3645 * z^b * (p^i*q^j*r^k*s^l*t^h)) := by
  let x := z^b * (p^i*q^j*r^k*s^l*t^h)
  let y := sigmaPE z b *
    (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h)
  have h0 := Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le hv hz b).le
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (sigmaPE_mul_sub_lt_of_le hv hp i).le (sigmaPE_mul_sub_lt_of_le hv hq j).le)
      (sigmaPE_mul_sub_lt_of_le hv hr k).le) (sigmaPE_mul_sub_lt_of_le hv hs l).le)
      (sigmaPE_mul_sub_lt_of_le hv ht h).le)
  have h1 : (v-1)^6*y ≤ v^6*x := by
    dsimp only [x,y]
    convert h0 using 1 <;> ring
  have h2 := Nat.mul_le_mul_left (C*6558) h1
  rw [← mul_assoc _ (v^6)] at h2
  have h3 := h2.trans (Nat.mul_le_mul_right x hc)
  have h4 : 0 < (v-1)^6 := pow_pos (by omega) _
  refine Nat.le_of_mul_le_mul_left ?_ h4
  dsimp only [x,y] at h3
  convert h3 using 1 <;> first | rfl | ring


private lemma six_bounds {b z p q r s t i j k l h : ℕ}
    (hb : 1 ≤ b)
    (hz : 29 ≤ z) (hq : p < q) (hr : q < r) (hs : r < s) (ht : s < t)
    (hp0 : 31 ≤ p) (hq0 : 37 ≤ q) (hr0 : 41 ≤ r) (hs0 : 43 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hn : 3645 * z^b * (p^i*q^j*r^k*s^l*t^h) < 10^21) :
    p ≤ 2000 ∧ q ≤ 5600 ∧ r ≤ 30000 ∧ s ≤ 800000 ∧ t ≤ 14100000000 := by
  have h1 : p ≤ p^i := Nat.le_self_pow (by omega) _
  have h2 : q ≤ q^j := Nat.le_self_pow (by omega) _
  have h3 : r ≤ r^k := Nat.le_self_pow (by omega) _
  have h4 : s ≤ s^l := Nat.le_self_pow (by omega) _
  have h5 : t ≤ t^h := Nat.le_self_pow (by omega) _
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! h'
    suffices 3645 * 29^1 * (2000*2000*2000*2000*2000) ≤ 3645 * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 3645 * 29^1 * (31*5600*5600*5600*5600) ≤ 3645 * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 3645 * 29^1 * (31*37*30000*30000*30000) ≤ 3645 * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 3645 * 29^1 * (31*37*41*800000*800000) ≤ 3645 * z^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 3645 * 29^1 * (31*37*41*43*14100000000) ≤ 3645 * z^b * (p*q*r*s*t) by omega
    gcongr
    omega

private lemma six_cover {b z p q r s t : ℕ} (i j k l h : ℕ)
    (hb : 1 ≤ b)
    (hz : z.Prime) (hz0 : 29 ≤ z) (hz1 : z < 60) (hzp : z < p)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hp0 : 31 ≤ p) (hq0 : 37 ≤ q) (hr0 : 41 ≤ r) (hs0 : 43 ≤ s)
    (hpmax : p ≤ 2000) (hqmax : q ≤ 5600) (hrmax : r ≤ 30000)
    (hsmax : s ≤ 800000) (htmax : t ≤ 14100000000)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    : Cover 3 4 1 (3645 * z^b * (p^i*q^j*r^k*s^l*t^h)) := by
  have hcop {u : ℕ} (hu : u.Prime) (hu0 : z ≤ u) : ¬u ∣ 3645 := by
    change ¬u ∣ 729 * 5^1
    apply not_dvd_extend 1 hu _ (by decide) (by omega)
    change ¬u ∣ 3^6
    exact fun hd => show False from (show 3 < u by omega).not_ge
      (Nat.le_of_dvd (by decide) (hu.dvd_of_dvd_pow hd))
  have c0 := lift_cover b scaled_base hz (hcop hz le_rfl) (by omega)
  have hm0 : 105705 ≤ 3645 * z^b :=
    Nat.mul_le_mul_left 3645 (hz0.trans (Nat.le_self_pow (by omega : b ≠ 0) z))
  have cop1 {u : ℕ} (hu : u.Prime) (hu0 : z < u) : ¬u ∣ 3645 * z^b :=
    not_dvd_extend b hu (hcop hu (by omega)) (by omega) hu0
  have c1 := lift_cover i c0 hp (cop1 hp (by omega)) (by omega)
  have hm1 : 3276855 ≤ 3645 * z^b * p^i :=
    Nat.mul_le_mul hm0 (hp0.trans (Nat.le_self_pow (by omega) _))
  have cop2 {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ 3645 * z^b * p^i :=
    not_dvd_extend i hu (cop1 hu (by omega)) (by omega) hu0
  have c2 := lift_cover j c1 hq (cop2 hq (by omega)) (by omega)
  have hm2 : 121243635 ≤ 3645 * z^b * p^i * q^j :=
    Nat.mul_le_mul hm1 (hq0.trans (Nat.le_self_pow (by omega) _))
  have cop3 {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬u ∣ 3645 * z^b * p^i * q^j :=
    not_dvd_extend j hu (cop2 hu (by omega)) (by omega) hu0
  have c3 := lift_cover k c2 hr (cop3 hr (by omega)) (by omega)
  have hm3 : 4970989035 ≤ 3645 * z^b * p^i * q^j * r^k :=
    Nat.mul_le_mul hm2 (hr0.trans (Nat.le_self_pow (by omega) _))
  have cop4 {u : ℕ} (hu : u.Prime) (hu0 : r < u) : ¬u ∣ 3645 * z^b * p^i * q^j * r^k :=
    not_dvd_extend k hu (cop3 hu (by omega)) (by omega) hu0
  have c4 := lift_cover l c3 hs (cop4 hs (by omega)) (by omega)
  have hm4 : 213752528505 ≤ 3645 * z^b * p^i * q^j * r^k * s^l :=
    Nat.mul_le_mul hm3 (hs0.trans (Nat.le_self_pow (by omega) _))
  have cop5 {u : ℕ} (hu : u.Prime) (hu0 : s < u) : ¬u ∣ 3645 * z^b * p^i * q^j * r^k * s^l :=
    not_dvd_extend l hu (cop4 hu (by omega)) (by omega) hu0
  have c5 := lift_cover h c4 ht (cop5 ht (by omega)) (by omega)
  simpa only [mul_assoc] using c5
set_option maxHeartbeats 1000000 in
private lemma excludes_one {n b z p q r s t i j k l h : ℕ}
    (hb : 1 ≤ b)
    (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hz0 : 29 ≤ z) (hzp : z+2 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s) (hst : s+2 ≤ t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hn : n = 3645 * z^b * (p^i*q^j*r^k*s^l*t^h))
    (hsig : ∑ d ∈ n.divisors, d = 6558 * sigmaPE z b *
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
  have hp0 : 31 ≤ p := by omega
  have hq0 : 37 ≤ q := by
    by_contra! hc
    have hq1 : 33 ≤ q := by omega
    interval_cases q <;> revert hq <;> decide
  have hr0 : 41 ≤ r := by
    by_contra! hc
    have hr1 : 39 ≤ r := by omega
    interval_cases r <;> revert hr <;> decide
  have hs0 : 43 ≤ s := by omega
  have hz1 : z < 60 := by
    by_contra! h60
    have hbnd := six_ratio (C := 1) (D := 2) z p q r s t i j k l h b (by decide) h60
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    rw [one_mul,← hsig,← hn] at hbnd
    exact hAb.not_ge hbnd
  obtain ⟨hpm,hqm,hrm,hsm,htm⟩ := six_bounds hb hz0 (by omega) (by omega) (by omega)
    (by omega) hp0 hq0 hr0 hs0 hi hj hk hl hh hbound
  have hcover := six_cover i j k l h hb hz hz0 hz1 (by omega) hp hq hr hs ht
    (by omega) (by omega) (by omega) (by omega) hp0 hq0 hr0 hs0 hpm hqm hrm hsm htm hi hj hk hl
  rw [← hn] at hcover
  obtain ⟨A,hA,S,_,hsize,hinterval⟩ := hcover
  have hub := six_ratio (C := 4) (D := 9) z p q r s t i j k l h b (by decide) hz0
    (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  rw [← hsig,← hn] at hub
  have hd3 : 3 ∣ d := by
    have he := hd
    rw [hsig,hn] at he
    simp only [mul_assoc] at he
    omega
  obtain ⟨u,hu⟩ := hd3
  rw [hu] at hd ⊢
  obtain ⟨T,hT,hS⟩ := hinterval u (by omega) (by omega)
  exact ⟨T,hT.trans hA,hS⟩

end OddSixCutoffTwentyFive

open OddSixCutoffTwentyFive
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro hcases xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hw hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', a⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, ha, _⟩
  have he3 : e3 = 6 := (he3_eq rfl).symm
  subst e3
  rcases ys with _ | ⟨⟨u,e⟩,rest⟩
  · simp at hlen
  rcases hys with ⟨hu0,hu2,hu,huo,he,hrest⟩
  have hu29 : 29 ≤ u := by
    by_contra! hc
    change 25 ≤ u at hu0
    change Nat.Prime u at hu
    interval_cases u <;> revert hu <;> decide
  by_cases ha2 : 2 ≤ a
  · rcases hcases with ⟨h29,h31,h37,_⟩
    have hslot : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,6,true),(5,2,false),(u,1,false)] [(3,6),(5,a),(u,e)] :=
      .cons (by decide) (.cons ⟨(by decide : Nat.Prime 5),rfl,ha2,by simp⟩
        (.cons ⟨hu,rfl,he,by simp⟩ .nil))
    have hlen5 : rest.length = 5 := by simp only [List.length_cons] at hlen; omega
    by_cases hlu : 41 ≤ u
    · rcases rest with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨⟨t,h⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
      simp only [List.foldr] at hrest
      rcases hrest with ⟨hup,_,hp,_,hi,hpq,_,hq,_,hj,hqr,_,hr,_,hk,hrs,_,hs,_,hl,hst,_,ht,_,hh,_⟩
      have hn : n = 729 * 5^a * u^e * (p^i*q^j*r^k*s^l*t^h) := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil]
        ring
      have hsig : ∑ d ∈ n.divisors, d = 1093 * sigmaPE 5 a * sigmaPE u e *
          (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h) := by
        have hs' := sum_divisors_eq_prod_sigmaPE _ hgood.1 hgood.2
        dsimp only [n]
        rw [hs']
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, show sigmaPE 3 6 = 1093 by decide]
        ring
      exact excludes_six ha2 he hu hp hq hr hs ht hlu (by omega) (by omega) (by omega)
        (by omega) (by omega) hi hj hk hl hh hn hsig hnmax hw
    have hclass : u = 29 ∨ u = 31 ∨ u = 37 := by
      have huhi : u < 41 := by omega
      change Nat.Prime u at hu
      interval_cases u <;> revert hu <;> decide
    rcases hclass with rfl|rfl|rfl
    · exact h29 _ _ ⟨hslot,hrest,hlen5⟩ hgood hnmax hw hdef
    · exact h31 _ _ ⟨hslot,hrest,hlen5⟩ hgood hnmax hw hdef
    · exact h37 _ _ ⟨hslot,hrest,hlen5⟩ hgood hnmax hw hdef
  · have ha1 : a = 1 := by change 1 ≤ a at ha; omega
    subst a
    rcases rest with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨⟨t,h⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr] at hrest
    rcases hrest with ⟨hup,_,hp,_,hi,hpq,_,hq,_,hj,hqr,_,hr,_,hk,hrs,_,hs,_,hl,hst,_,ht,_,hh,_⟩
    have hn : n = 3645 * u^e * (p^i*q^j*r^k*s^l*t^h) := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]
      ring
    have hsig : ∑ d ∈ n.divisors, d = 6558 * sigmaPE u e *
        (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h) := by
      have hs' := sum_divisors_eq_prod_sigmaPE _ hgood.1 hgood.2
      dsimp only [n]
      rw [hs']
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, show sigmaPE 3 6 = 1093 by decide,
        show sigmaPE 5 1 = 6 by decide]
      ring
    exact excludes_one he hu hp hq hr hs ht hu29 hup hpq hqr hrs hst hi hj hk hl hh hn hsig hnmax hw


