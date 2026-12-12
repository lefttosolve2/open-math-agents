import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 2, true), (5, 1, true), (7, 1, true), (331, 1, false)] 333 4 (10 ^ 21)

-- Abundance forces the next two primes z,p below 612 and 849.
-- A short seed of proper divisors grows to cover a central interval
-- starting at 996, plus [3,306], [318,643], [649,974]. The excess is
-- 6 modulo 12. For 978 and 990 subtract p or q, or certify the few
-- remaining pairs using a modular inverse after adjoining both.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddThreeThirtyOne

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

private def seed (z : ℕ) : List ℕ :=
  [1655, 3*z, 993, z, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1]

private def grow : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, S => decide (d + 1991 ≤ S) && grow ds (S+d)

private def expand (z a b : ℕ) : List ℕ :=
  [5*z] ++ ([7,9,15,21,35,45,63,105,315].flatMap fun d => [331*d,z*d]) ++
  ((List.range (a+b-1)).flatMap fun k =>
    let w := k+2
    let ds := if w = a+b then [1,3,5,7,9,15,21,35,45,63,105]
              else [1,3,5,7,9,15,21,35,45,63,105,315]
    ds.flatMap fun d => (List.range (w+1)).filterMap fun v =>
      if w-v ≤ a ∧ v ≤ b then some (d*331^(w-v)*z^v) else none)

private def checkBase (z a b : ℕ) : Bool :=
  let L := expand z a b
  let M := L ++ seed z
  let m := 315 * 331^a * z^b
  nodupBool M && M.all (fun d => decide (m % d = 0 ∧ d < m)) &&
    decide (m ≤ 2 * M.sum) && grow L (seed z).sum

private def checkZ (z : ℕ) : Bool :=
  let I := subsetSumIvs (seed z)
  I.any (fun j => decide (j.1 ≤ 996 ∧ (seed z).sum - 996 ≤ j.2)) &&
    I.any (fun j => decide (j.1 ≤ 3 ∧ 306 ≤ j.2)) &&
    I.any (fun j => decide (j.1 ≤ 318 ∧ 643 ≤ j.2)) &&
    I.any (fun j => decide (j.1 ≤ 649 ∧ 974 ≤ j.2)) &&
    ((List.range 3).map (· + 1)).all (fun a =>
      ((List.range (4-a)).map (· + 1)).all (checkBase z a))

set_option maxHeartbeats 4000000 in
private lemma base_ok : ((List.range 275).map (· + 337)).all
    (fun z => !(decide z.Prime) || checkZ z) = true := by
  decide +kernel

private lemma grow_valid (ds : List ℕ) (ys : List ℕ) (hnd : (ds ++ ys).Nodup)
    (hg : grow ds ys.sum = true)
    (hy : ∀ t, 996 ≤ t → t ≤ ys.sum - 996 → ∃ T ⊆ ys.toFinset, ∑ d ∈ T, d = t) :
    ∀ t, 996 ≤ t → t ≤ (ds ++ ys).sum - 996 →
      ∃ T ⊆ (ds ++ ys).toFinset, ∑ d ∈ T, d = t := by
  induction ds generalizing ys with
  | nil => simpa using hy
  | cons d ds ih =>
    simp only [grow, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hmove : (d :: ds ++ ys).Perm (ds ++ d :: ys) := by
      rw [List.cons_append]
      exact (List.perm_middle).symm
    have hnd' := hmove.nodup_iff.mp hnd
    have hdn : d ∉ ys.toFinset := by
      have hh := (List.nodup_append.mp hnd').2.1
      simpa using (List.nodup_cons.mp hh).1
    have hnext : grow ds (d :: ys).sum = true := by
      rw [List.sum_cons, add_comm]; exact hg.2
    have hsets : (d :: ds ++ ys).toFinset = (ds ++ d :: ys).toFinset := by
      ext x
      rw [List.mem_toFinset, List.mem_toFinset]
      exact hmove.mem_iff
    rw [hmove.sum_eq, hsets]
    apply ih _ hnd' hnext
    intro t ht ht'
    rw [List.sum_cons] at ht'
    rw [List.toFinset_cons]
    by_cases hle : t ≤ ys.sum - 996
    · obtain ⟨T,hT,hs⟩ := hy t ht hle
      exact ⟨T,hT.trans (Finset.subset_insert _ _),hs⟩
    · obtain ⟨T,hT,hs⟩ := hy (t-d) (by omega) (by omega)
      refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
      rw [Finset.sum_insert (fun h => hdn (hT h)),hs]; omega


private def Cover (m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, m ≤ 2 * (∑ d ∈ A, d) ∧
    ∀ t, 996 ≤ t → t ≤ (∑ d ∈ A, d) - 996 → ∃ T ⊆ A, ∑ d ∈ T, d = t


private lemma base_cover {z a b : ℕ} (hz : z.Prime) (hz0 : 337 ≤ z) (hz1 : z < 612) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ 4) :
    Cover (315 * 331^a * z^b) ∧
    ∀ t, (3 ≤ t ∧ t ≤ 306) ∨ (318 ≤ t ∧ t ≤ 643) ∨ (649 ≤ t ∧ t ≤ 974) →
      ∃ T ⊆ (315 * 331^a * z^b).properDivisors, ∑ d ∈ T, d = t := by
  have ckz := List.all_eq_true.mp base_ok z
    (List.mem_map.mpr ⟨z-337, List.mem_range.mpr (by omega), by omega⟩)
  simp only [hz, decide_true, Bool.not_true, Bool.false_or, checkZ] at ckz
  simp only [Bool.and_eq_true] at ckz
  obtain ⟨⟨⟨⟨hi,hl⟩,hu⟩,hv2⟩,hbase⟩ := ckz
  have ck := List.all_eq_true.mp hbase a
    (List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by omega⟩)
  have ck' := List.all_eq_true.mp ck b
    (List.mem_map.mpr ⟨b-1, List.mem_range.mpr (by omega), by omega⟩)
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq] at ck'
  obtain ⟨⟨⟨hn,hd⟩,hs⟩,hg⟩ := ck'
  have hnodup := nodup_of_nodupBool hn
  let L := expand z a b ++ seed z
  have hsum : (∑ d ∈ L.toFinset, d) = L.sum := by
    rw [List.sum_toFinset _ hnodup]; simp [L]
  have hsub : L.toFinset ⊆ (315 * 331^a * z^b).properDivisors := by
    intro d hd'
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have hseed : (seed z).toFinset ⊆ (315 * 331^a * z^b).properDivisors := by
    intro d hd'
    exact hsub (List.mem_toFinset.mpr (List.mem_append.mpr (.inr (List.mem_toFinset.mp hd'))))
  have hv := validIvs_subsetSumIvs (seed z) (List.nodup_append.mp hnodup).2.1
  constructor
  · refine ⟨_, hsub, hsum ▸ hs, ?_⟩
    rw [hsum]
    apply grow_valid _ _ hnodup hg
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hi
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    intro t ht ht'
    exact hv j hj t (by omega) (by omega)
  · intro t ht
    have hx : (subsetSumIvs (seed z)).any (fun j => decide (j.1 ≤ t ∧ t ≤ j.2)) = true := by
      rcases ht with hl'|hu'|hv'
      · obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hl
        obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
        exact List.any_eq_true.mpr ⟨j,hj,decide_eq_true (by omega)⟩
      · obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hu
        obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
        exact List.any_eq_true.mpr ⟨j,hj,decide_eq_true (by omega)⟩
      · obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hv2
        obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
        exact List.any_eq_true.mpr ⟨j,hj,decide_eq_true (by omega)⟩
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hx
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    obtain ⟨T,hT,hv⟩ := hv j hj t h1 h2
    exact ⟨T,hT.trans hseed,hv⟩

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 2 * (1992 + p * 996) ≤ m) : Cover (m * p^a) := by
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

private lemma tail_upper (z p q r i j k a b : ℕ) (hz : 337 ≤ z)
    (hp : 339 ≤ p) (hq : 339 ≤ q) (hr : 339 ≤ r) :
    3 * (624 * sigmaPE 331 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) ≤
    7 * (315 * 331^a * z^b * (p^i*q^j*r^k)) := by
  have h1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 331) (le_refl 331) a).le
  have h2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 337) hz b).le
  have h3 := (sigmaPE_mul_sub_lt_of_le (by decide) hp i).le
  have h4 := (sigmaPE_mul_sub_lt_of_le (by decide) hq j).le
  have h5 := (sigmaPE_mul_sub_lt_of_le (by decide) hr k).le
  have h8 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2)
    (Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5)
  norm_num at h8
  linarith only [h8, Nat.zero_le (331^a*z^b*(p^i*q^j*r^k))]
private lemma p_upper (z p q r i j k a b : ℕ) (hz : 337 ≤ z)
    (hp : 849 ≤ p) (hq : 849 ≤ q) (hr : 849 ≤ r) :
    (624 * sigmaPE 331 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) ≤
    2 * (315 * 331^a * z^b * (p^i*q^j*r^k)) := by
  have h1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 331) (le_refl 331) a).le
  have h2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 337) hz b).le
  have h3 := (sigmaPE_mul_sub_lt_of_le (by decide) hp i).le
  have h4 := (sigmaPE_mul_sub_lt_of_le (by decide) hq j).le
  have h5 := (sigmaPE_mul_sub_lt_of_le (by decide) hr k).le
  have h8 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2)
    (Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5)
  norm_num at h8
  linarith only [h8, Nat.zero_le (331^a*z^b*(p^i*q^j*r^k))]
private lemma q_upper (z p q r i j k a b : ℕ) (hz : 337 ≤ z)
    (hp : 661 ≤ p) (hq : 975 ≤ q) (hr : 975 ≤ r) :
    (624 * sigmaPE 331 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) ≤
    2 * (315 * 331^a * z^b * (p^i*q^j*r^k)) := by
  have h1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 331) (le_refl 331) a).le
  have h2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 337) hz b).le
  have h3 := (sigmaPE_mul_sub_lt_of_le (by decide) hp i).le
  have h4 := (sigmaPE_mul_sub_lt_of_le (by decide) hq j).le
  have h5 := (sigmaPE_mul_sub_lt_of_le (by decide) hr k).le
  have h8 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2)
    (Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5)
  norm_num at h8
  linarith only [h8, Nat.zero_le (331^a*z^b*(p^i*q^j*r^k))]
private lemma z_upper (z p q r i j k a b : ℕ) (hz : 612 ≤ z)
    (hp : 612 ≤ p) (hq : 612 ≤ q) (hr : 612 ≤ r) :
    (624 * sigmaPE 331 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) ≤
    2 * (315 * 331^a * z^b * (p^i*q^j*r^k)) := by
  have h1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 331) (le_refl 331) a).le
  have h2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 612) hz b).le
  have h3 := (sigmaPE_mul_sub_lt_of_le (by decide) hp i).le
  have h4 := (sigmaPE_mul_sub_lt_of_le (by decide) hq j).le
  have h5 := (sigmaPE_mul_sub_lt_of_le (by decide) hr k).le
  have h8 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2)
    (Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5)
  norm_num at h8
  linarith only [h8, Nat.zero_le (331^a*z^b*(p^i*q^j*r^k))]

private lemma end_bounds {a b z p q r i j k : ℕ} (hz0 : 337 ≤ z)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : 339 ≤ p) (hq : p < q) (hr : q < r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 315 * 331^a * z^b * (p^i*q^j*r^k) < 10^21) :
    a+b ≤ 4 ∧ q ≤ 295000 ∧ r ≤ 257000000 := by
  have h1 : p ≤ p^i := Nat.le_self_pow (by omega) _
  have h2 : q ≤ q^j := Nat.le_self_pow (by omega) _
  have h3 : r ≤ r^k := Nat.le_self_pow (by omega) _
  have hx := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hn
  refine ⟨?_,?_,?_⟩
  · by_contra! h'
    have hm : 331^5 ≤ 331^a * z^b := by
      apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 331) (by omega : 5 ≤ a+b))
      rw [pow_add]
      gcongr; omega
    suffices 315 * 331^5 * (339 * 339 * 339) ≤ 315 * 331^a * z^b * (p*q*r) by omega
    rw [mul_assoc 315 (331^a)]
    gcongr <;> omega
  · by_contra! h'
    suffices 315 * 331^1 * 337^1 * (339*295000*295000) ≤
        315 * 331^a * z^b * (p*q*r) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 315 * 331^1 * 337^1 * (339*339*257000000) ≤
        315 * 331^a * z^b * (p*q*r) by omega
    gcongr <;> omega

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬p ∣ m*q^e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

private lemma cop_base {u z : ℕ} (a b : ℕ) (hu : u.Prime) (hz0 : 337 ≤ z) (hu0 : z < u) :
    ¬u ∣ 315*331^a*z^b := by
  apply not_dvd_extend b hu _ (by omega) (by omega)
  apply not_dvd_extend a hu _ (by decide) (by omega)
  exact fun h => (show 315 < u by omega).not_ge (Nat.le_of_dvd (by decide) h)

private lemma cover_end {a b z p q r : ℕ} (hz0 : 337 ≤ z) (hzp : z < p) (i j k : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp0 : 339 ≤ p) (hpq : p < q) (hqr : q < r)
    (hpmax : p < 849) (hqmax : q ≤ 295000) (hrmax : r ≤ 257000000)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hc : Cover (315 * 331^a * z^b)) :
    Cover (315 * 331^a * z^b * (p^i*q^j*r^k)) := by
  have hm1 : 35137305 ≤ 315 * 331^a * z^b :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.le_self_pow (by omega : a ≠ 0) 331))
      (hz0.trans (Nat.le_self_pow (by omega : b ≠ 0) z))
  have c2 := lift_cover i hc hp (cop_base a b hp hz0 hzp) (by omega)
  have hm2 : 11911546395 ≤ 315 * 331^a * z^b * p^i :=
    Nat.mul_le_mul hm1 (hp0.trans (Nat.le_self_pow (by omega) _))
  have cop3 {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ 315 * 331^a * z^b * p^i :=
    not_dvd_extend i hu (cop_base a b hu hz0 (by omega)) (by omega) hu0
  have c3 := lift_cover j c2 hq (cop3 hq hpq) (by omega)
  have hm3 : 4038014227905 ≤ 315 * 331^a * z^b * p^i * q^j :=
    Nat.mul_le_mul hm2 ((by omega : 339 ≤ q).trans (Nat.le_self_pow (by omega) _))
  have cop4 : ¬r ∣ 315 * 331^a * z^b * p^i * q^j :=
    not_dvd_extend j hr (cop3 hr (by omega)) (by omega) hqr
  have c4 := lift_cover k c3 hr cop4 (by omega)
  simpa only [mul_assoc] using c4
private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

-- In the equation 2*m*x+d=S*y the least possible g*x is at least
-- (w*d)%S, where g=gcd(2*m,S) and 2*m*w+g is a multiple of S.
private def reject (m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (10^21 ≤ m*661 ∨ d % g ≠ 0 ∨
    (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d) % S)))

private def possible := [661,673,677,683]
private def exps := [1,2,3]

set_option maxHeartbeats 3000000 in
private lemma gaps_ok : ((List.range 275).map (· + 337)).all (fun z =>
    !(decide z.Prime) || possible.all (fun p => possible.all (fun q =>
      decide (q ≤ p) || exps.all (fun a => exps.all (fun b =>
        [1,2].all (fun i => [1,2].all (fun j => [978,990].all fun d =>
          reject (315 * 331^a * z^b * p^i * q^j)
            (624 * sigmaPE 331 a * sigmaPE z b * sigmaPE p i * sigmaPE q j) d))))))) = true := by
  decide +kernel

private lemma reject_sound {m S d x y : ℕ} (hx : 661 ≤ x)
    (hsize : m*x < 10^21) (he : 2*m*x + d = S*y)
    (hck : reject m S d = true) : False := by
  have hm : m*661 < 10^21 := (Nat.mul_le_mul_left m hx).trans_lt hsize
  have hmod := congrArg (· % Nat.gcd (2*m) S) he
  rw [Nat.mul_mod _ y, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), zero_mul,
    Nat.zero_mod, Nat.add_mod, Nat.mul_mod _ x, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
    zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at hmod
  simp only [reject, decide_eq_true_eq] at hck
  obtain ⟨hg,hmod,hbad⟩ := (hck.resolve_left hm.not_ge).resolve_left (not_not.mpr hmod)
  let g := Nat.gcd (2*m) S
  let w := euclid S 128 S (2*m) 0 (S-1)
  let t := (w*d) % S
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
  apply hlt.not_ge
  exact hbad.trans (Nat.mul_le_mul_left _ (hr ▸ Nat.mod_le (g*x) S : t ≤ g*x))

private lemma in_possible {p : ℕ} (hp : p.Prime) (hl : 661 ≤ p) (hu : p ≤ 683) :
    p ∈ possible := by
  interval_cases p <;> revert hp <;> decide +kernel

private lemma no_gap {a b z p q r i j k d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a+b ≤ 4)
    (hz : z.Prime) (hz0 : 337 ≤ z) (hz1 : z < 612) (hp : p.Prime) (hq : q.Prime)
    (hp0 : 661 ≤ p) (hpq : p < q) (hq1 : q ≤ 683) (hqr : q < r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hbnd : 315 * 331^a * z^b * (p^i*q^j*r^k) < 10^21)
    (he : 2 * (315 * 331^a * z^b * (p^i*q^j*r^k)) + d =
      624 * sigmaPE 331 a * sigmaPE z b * (sigmaPE p i * sigmaPE q j * sigmaPE r k))
    (hd : d = 978 ∨ d = 990) : False := by
  have hij : i+j ≤ 3 := by
    by_contra! hx
    have h1 : 661^4 ≤ p^i*q^j := by
      apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 661) (by omega : 4 ≤ i+j))
      rw [pow_add]; gcongr <;> omega
    suffices 315 * 331^1 * 337^1 * (661^4*661^1) ≤
        315 * 331^a * z^b * (p^i*q^j*r^k) by omega
    gcongr <;> omega
  have h1 := List.all_eq_true.mp gaps_ok z
    (List.mem_map.mpr ⟨z-337, List.mem_range.mpr (by omega), by omega⟩)
  simp only [hz, decide_true, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 p (in_possible hp hp0 (by omega))
  have h3 := List.all_eq_true.mp h2 q (in_possible hq (by omega) hq1)
  simp only [hpq.not_ge, decide_false, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 a (by simp [exps]; omega)
  have h5 := List.all_eq_true.mp h4 b (by simp [exps]; omega)
  have h6 := List.all_eq_true.mp h5 i (by simp; omega)
  have h7 := List.all_eq_true.mp h6 j (by simp; omega)
  have h8 := List.all_eq_true.mp h7 d (by simpa)
  apply reject_sound (x := r^k) (y := sigmaPE r k) _ _ _ h8
  · exact (show 661 ≤ r by omega).trans (Nat.le_self_pow (by omega : k ≠ 0) _)
  · simpa only [mul_assoc] using hbnd
  · simpa only [mul_assoc] using he


private lemma proper_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdm,hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdm.trans h, hdlt.trans_le (Nat.le_of_dvd hn h)⟩

set_option maxHeartbeats 1000000 in
private lemma excludes_331 {n a b z p q r i j k : ℕ} (hz : z.Prime) (hz0 : 337 ≤ z) (hzp : z < p)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp0 : 339 ≤ p) (hpq : p < q) (hqr : q < r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : n = 315 * 331^a * z^b * (p^i*q^j*r^k))
    (hsig : ∑ d ∈ n.divisors, d = 624 * sigmaPE 331 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k))
    (hnmax : n < 10^21) (hodd : Odd n) (hw : n.Weird) : False := by
  have hnmin : 35137305 ≤ n := by
    rw [hn]
    change 315 * 331^1 * 337^1 * (1*1*1) ≤ _
    gcongr <;> first | omega | exact Nat.one_le_pow _ _ (by omega)
  have hnpos : 0 < n := by omega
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
  obtain ⟨hab,hqmax,hrmax⟩ := end_bounds hz0 ha hb hp0 hpq hqr hi hj hk hbound
  have hz1 : z < 612 := by
    by_contra! h
    apply hAb.not_ge
    rw [hsig, hn]
    exact z_upper z p q r i j k a b h (by omega) (by omega) (by omega)
  have hpmax : p < 849 := by
    by_contra! h
    apply hAb.not_ge
    rw [hsig, hn]
    exact p_upper z p q r i j k a b hz0 h (by omega) (by omega)
  obtain ⟨hc,hsmall⟩ := base_cover hz hz0 hz1 ha hb hab
  by_cases hlow : d < 996
  · have hdm : 315 * 331^a * z^b ∣ n := by rw [hn]; exact dvd_mul_right _ _
    have hd6 : d % 12 = 6 := by
      have h3 : 3 ∣ n := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _).trans hdm
      have h12 : 12 ∣ ∑ z ∈ n.divisors, z := by
        rw [hsig]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (by decide : 12 ∣ 624) _) _) _
      obtain ⟨u,hu⟩ := hodd
      omega
    by_cases hx : d = 978 ∨ d = 990
    · have add_one (u : ℕ) (hu : u.Prime) (hu0 : z < u) (hud : u ∣ n)
          (hui : (3 ≤ d-u ∧ d-u ≤ 306) ∨ (318 ≤ d-u ∧ d-u ≤ 643) ∨ (649 ≤ d-u ∧ d-u ≤ 974)) :
          ∃ T ⊆ n.properDivisors, ∑ z ∈ T, z = d := by
        obtain ⟨T,hT,hs⟩ := hsmall (d-u) hui
        have hnu : u ∉ T := fun h => cop_base a b hu hz0 hu0 (Nat.mem_properDivisors.mp (hT h)).1
        refine ⟨insert u T, Finset.insert_subset (Nat.mem_properDivisors.mpr ⟨hud,by omega⟩)
          (hT.trans (proper_mono hdm hnpos)), ?_⟩
        rw [Finset.sum_insert hnu,hs]; omega
      by_cases hm : p ≤ 660
      · have hp' : p ≤ 341 ∨ 347 ≤ p := by
          by_contra! hh
          obtain ⟨h1,h2⟩ := hh
          have h3 : 342 ≤ p := by omega
          have h4 : p ≤ 346 := by omega
          interval_cases p <;> revert hp <;> decide +kernel
        apply add_one p hp hzp _ (by omega)
        rw [hn]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_pow_self _ (by omega : i ≠ 0)) _) _) _
      · have hq' : q < 975 := by
          by_contra! h
          apply hAb.not_ge
          rw [hsig, hn]
          exact q_upper z p q r i j k a b hz0 (by omega) h (by omega)
        by_cases hq'' : q ≤ 683
        · exfalso
          rw [hsig,hn] at hd
          exact no_gap ha hb hab hz hz0 hz1 hp hq (by omega) hpq hq'' hqr hi hj hk hbound hd hx
        apply add_one q hq (by omega) _ (by omega)
        rw [hn]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (dvd_pow_self _ (by omega : j ≠ 0)) _) _) _
    · obtain ⟨T,hT,hS⟩ := hsmall d (by omega)
      exact ⟨T,hT.trans (proper_mono hdm hnpos),hS⟩
  · have hcov := cover_end hz0 hzp i j k ha hb hp hq hr hp0 hpq hqr hpmax hqmax hrmax hi hj hc
    rw [← hn] at hcov
    obtain ⟨A,hA,hsize,hinterval⟩ := hcov
    have hub : 3 * (∑ z ∈ n.divisors, z) ≤ 7*n := by
      rw [hsig, hn]
      exact tail_upper z p q r i j k a b hz0 hp0 (by omega) (by omega)
    obtain ⟨T,hT,hS⟩ := hinterval d (by omega) (by omega)
    exact ⟨T,hT.trans hA,hS⟩

end OddThreeThirtyOne

open OddThreeThirtyOne

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hw _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs7, h7, hxs7, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs7 with ⟨⟨p11', a⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, ha, _⟩
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  subst e3 e5 e7
  rcases ys with _ | ⟨⟨z,b⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hzmin,_,hz,hoz,hb,hzp,_,hp,hop,hi,hpq,_,hq,hoq,hj,hqr,_,hr,hor,hk,_⟩
  have hz0 : 337 ≤ z := by
    by_contra! h
    interval_cases z <;> revert hz <;> decide +kernel
  have hn : n = 315 * 331^a * z^b * (p^i*q^j*r^k) := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hsig : ∑ d ∈ n.divisors, d = 624 * sigmaPE 331 a * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k) := by
    have hs' := sum_divisors_eq_prod_sigmaPE _ hgood.1 hgood.2
    dsimp only [n]
    rw [hs']
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, show sigmaPE 3 2 = 13 by decide,
      show sigmaPE 5 1 = 6 by decide, show sigmaPE 7 1 = 8 by decide]
    ring
  have hodd : Odd n := by
    rw [hn]
    exact (((by decide : Odd 315).mul ((by decide : Odd 331).pow)).mul
      (hoz.pow)).mul (((hop.pow).mul (hoq.pow)).mul (hor.pow))
  exact excludes_331 hz hz0 (by omega) ha hb hp hq hr (by omega) (by omega) (by omega)
    hi hj hk hn hsig hnmax hodd hw


