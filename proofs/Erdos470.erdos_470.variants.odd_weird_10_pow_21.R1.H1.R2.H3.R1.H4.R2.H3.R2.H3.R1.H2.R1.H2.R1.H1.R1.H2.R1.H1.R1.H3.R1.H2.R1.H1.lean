import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 29. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 50, small sums other than 2, 7, 10, 11, 12, 26, 30, 46, 49 come from divisors of 3705) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 78 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). -/
namespace Erdos470S210A101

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

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]


private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 50) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 50 ≤ t → t + 50 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 7, 10, 11, 12, 26, 30, 46, 49]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | 8 => [3, 5]
  | 9 => [1, 3, 5]
  | 13 => [13]
  | 14 => [1, 13]
  | 15 => [15]
  | 16 => [1, 15]
  | 17 => [1, 3, 13]
  | 18 => [3, 15]
  | 19 => [19]
  | 20 => [1, 19]
  | 21 => [1, 5, 15]
  | 22 => [3, 19]
  | 23 => [1, 3, 19]
  | 24 => [5, 19]
  | 25 => [1, 5, 19]
  | 27 => [3, 5, 19]
  | 28 => [13, 15]
  | 29 => [1, 13, 15]
  | 31 => [3, 13, 15]
  | 32 => [13, 19]
  | 33 => [1, 13, 19]
  | 34 => [15, 19]
  | 35 => [1, 15, 19]
  | 36 => [1, 3, 13, 19]
  | 37 => [3, 15, 19]
  | 38 => [1, 3, 15, 19]
  | 39 => [39]
  | 40 => [1, 39]
  | 41 => [1, 3, 5, 13, 19]
  | 42 => [3, 39]
  | 43 => [1, 3, 39]
  | 44 => [5, 39]
  | 45 => [1, 5, 39]
  | 47 => [3, 5, 39]
  | 48 => [1, 3, 5, 39]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 7 => 1
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | 26 => 1
  | 30 => 1
  | 46 => 1
  | 49 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 50 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 3705 % x = 0 ∧ x < 3705 := by decide

private lemma shift_ok : ∀ b, b < 50 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 3 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 3705 ∣ B) (hB : 3705 ≤ B) (hb : b < 50) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 3705 ≤ A) (hP0 : 3705 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 4 * q + 99 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 100 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 50 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 50) q
  have hml := Nat.mod_lt (t - 50) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 50 ≤ a ∧ a ≤ 4 * q + 49 ∧
      (b < 50 → bad b = false) ∧ q * b + 50 ≤ t := by
    by_cases hbad : (t - 50) / q < 50 ∧ bad ((t - 50) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 50) / q) ≤ q * 3 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 50) / q) ≤ q * ((t - 50) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 50) / q - shf ((t - 50) / q)) =
          q * ((t - 50) / q) - q * shf ((t - 50) / q) := Nat.mul_sub _ _ _
      exact ⟨50 + (t - 50) % q + q * shf ((t - 50) / q), (t - 50) / q - shf ((t - 50) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨50 + (t - 50) % q, (t - 50) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 50) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 50 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 50 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 3705 ≤ A) (hP0 : 3705 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 4 * q + 99 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 100 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        Nat.mul_le_mul_left _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        Nat.mul_le_mul_left _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := Nat.mul_le_mul_right _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1813/1000 -/

private lemma grow' {A q : ℕ} (hA : 3705 ≤ A) (hP0 : 3705 ∣ A) (hP : PP A)
    (hr : 1813 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q)
    (h1 : 4 * q + 99 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1813 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 100 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1813 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 29 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 3705 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1813 * A) = 1813 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1813 * (A * q ^ e) = (1813 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 3705 ≤ A) (hP0 : 3705 ∣ A) (hP : PP A)
    (hr : 1813 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q) (hs : 5 * q + 122 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1813 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 5 * QB + 122 ≤ M + 5) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 5 * q + 122 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 3705 ≤ A) (hP0 : 3705 ∣ A) (hP : PP A)
    (hr0 : 1813 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 37 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 78 ≤ g) (hho : holesOK g = true)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := Nat.one_le_pow _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := Nat.mul_pos hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact Nat.mul_pos hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [Nat.mem_properDivisors, hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := Nat.mul_le_mul_right (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold Nat.Deficient at hBdef
  unfold Nat.Abundant at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : g ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.dvd_sub gB.2 gB.1
  have hDg : g ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.le_of_dvd (by omega) gD
  have gG : g ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := Nat.dvd_sub gN.1 gN.2
  have hGg : g ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    Nat.le_of_dvd (by omega) gG
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := Nat.mul_le_mul_left r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← Nat.mul_add]; congr 1; omega
  have k3 : r * 78 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 4 * r + 99 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 3705 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 3705 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 50 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad hho gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

/- ### Base boxes: subset sums of the proper divisors by intervals -/

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, Bool.and_eq_true] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 100) ||
    containedB [(50, S - P - 50)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1813 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1813 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) : smallDiv q = false := by
  unfold smallDiv
  rw [List.any_eq_false]
  intro d _ hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hd2, hdq'⟩, hm⟩ := hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/- ### s199: small-gcd cases by a tree over the middle primes and a direct check on the last prime -/

private def sv (q : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => decide (d < q) && q % d == 0)

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  unfold sv
  rw [List.any_eq_false]
  intro d hd hc
  have h2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hdq', hm⟩ := hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private def gtest (num den : ℕ) : Bool :=
  decide (2 * den ≤ num) || (decide (78 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (4 * min cap ((2 * A - 1) / d) + 99 + A ≤ S) &&
    holes.all (fun h => decide (S ≤ h) || (S - h) % d != 0 || decide ((S - h) / d < lo) ||
      decide (cap < (S - h) / d)) &&
    (S % d == 0 || decide (S / d + 1 < lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw * q ^ j) ||
      ((gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) &&
        eloop rec j q cap num den n (pw * q) (1 + q * s))

private def tN : ℕ → ℕ → ℕ
  | q, 0 => q
  | q, k + 1 => q * tN (q + 2) k

private def tD : ℕ → ℕ → ℕ
  | q, 0 => q - 1
  | q, k + 1 => (q - 1) * tD (q + 2) k

private def qloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, q, cap, num, den => decide (cap < q ^ (j + 1)) || decide (num * tN q j ≤ 2 * den * tD q j) ||
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => qloop (gBB k) (k + 1) 100000 lo cap num den

private def segQ (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q => (sv q || eloop rec j q cap num den 100 q (q + 1)) && segQ rec j cap num den n (q + 2)

private lemma qloop_seg (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) :
    ∀ n m q, segQ rec j cap num den n q = true →
      qloop rec j m (q + 2 * n) cap num den = true → qloop rec j (m + n) q cap num den = true
  | 0, m, q, _, h => by simpa using h
  | n + 1, m, q, hs, h => by
    simp only [segQ, Bool.and_eq_true] at hs
    have h' := qloop_seg rec j cap num den n m (q + 2) hs.2
      (by rwa [show q + 2 + 2 * n = q + 2 * (n + 1) by ring])
    rw [show m + (n + 1) = (m + n) + 1 by ring, qloop, h', hs.1]
    simp

private lemma seg_one1 {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den q : ℕ}
    (h : eloop rec j q cap num den 100 q (q + 1) = true) : segQ rec j cap num den 1 q = true := by
  simp [segQ, h]

private lemma eloop_cons {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j q cap num den n pw s : ℕ}
    (h1 : (gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) = true)
    (h2 : eloop rec j q cap num den n (pw * q) (1 + q * s) = true) :
    eloop rec j q cap num den (n + 1) pw s = true := by
  rw [eloop, h1, h2]
  simp

private lemma rec_ok {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]

private lemma gBB_succ {k lo cap num den : ℕ} (h : qloop (gBB k) (k + 1) 100000 lo cap num den = true) :
    gBB (k + 1) lo cap num den = true := by
  rw [gBB]; exact h

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1813 * A ≤ 1000 * ∑ d ∈ A.divisors, d
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailC k (q + 2) (A * q ^ e) N

private lemma tail_low : ∀ (k lo A N : ℕ), tailC k lo A N → ∃ M, N = A * M ∧ lo ^ (k + 1) ≤ M
  | 0, lo, A, N, h => by
    obtain ⟨r, f, rfl, -, hlo, -, hf, -⟩ := h
    refine ⟨r ^ f, rfl, ?_⟩
    calc lo ^ (0 + 1) = lo := by ring
      _ ≤ r := hlo
      _ ≤ r ^ f := Nat.le_self_pow hf.ne' r
  | k + 1, lo, A, N, h => by
    obtain ⟨q, e, -, hlo, -, he, ht⟩ := h
    obtain ⟨M, rfl, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht
    refine ⟨q ^ e * M, by ring, ?_⟩
    have k1 : lo ^ (k + 1) ≤ (q + 2) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    have k2 : lo ≤ q ^ e := hlo.trans (Nat.le_self_pow he.ne' q)
    calc lo ^ (k + 1 + 1) = lo * lo ^ (k + 1) := by ring
      _ ≤ q ^ e * M := Nat.mul_le_mul k2 (k1.trans hM)

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 3705 ≤ A → 3705 ∣ A → 37 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 78 ≤ g → holesOK g = true →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect
  | 0, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hPP, hr0⟩ := h
    exact finish hA hP0 hPP hr0 hr hrA (by omega) hf hg1 hg2 hgm hho hab hdef
  | k + 1, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    have hX : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq.pos
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (le_trans hA (Nat.le_mul_of_pos_right A hX))
      (Dvd.dvd.mul_right hP0 _) (by omega) c.1 c.2 hgm hho hab hdef

private lemma geo_sig (s f : ℕ) : s * sigmaPE (s + 1) f + 1 = (s + 1) * (s + 1) ^ f := by
  induction f with
  | zero => simp [sigmaPE]
  | succ f ih => rw [sigmaPE_succ_eq, pow_succ', ← ih]; ring

private lemma abund_key {A S r f : ℕ} (hr : 2 ≤ r) (hS : S < 2 * A)
    (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) : r * (2 * A - S) < 2 * A := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hg := geo_sig s f
  have hs : 0 < s := by omega
  have k1 : s * (2 * (A * (s + 1) ^ f)) < s * (S * sigmaPE (s + 1) f) := Nat.mul_lt_mul_of_pos_left K1 hs
  have k2 : s * (S * sigmaPE (s + 1) f) ≤ S * ((s + 1) * (s + 1) ^ f) := by
    rw [show s * (S * sigmaPE (s + 1) f) = S * (s * sigmaPE (s + 1) f) by ring]
    exact Nat.mul_le_mul_left S (by omega)
  have k3 : (2 * A * s) * (s + 1) ^ f < (S * (s + 1)) * (s + 1) ^ f := by
    calc (2 * A * s) * (s + 1) ^ f = s * (2 * (A * (s + 1) ^ f)) := by ring
      _ < s * (S * sigmaPE (s + 1) f) := k1
      _ ≤ S * ((s + 1) * (s + 1) ^ f) := k2
      _ = (S * (s + 1)) * (s + 1) ^ f := by ring
  have hkey := Nat.lt_of_mul_lt_mul_right k3
  have e1 : (s + 1) * (2 * A - S) + (s + 1) * S = 2 * A * s + 2 * A := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hS.le]; ring
  have e2 : S * (s + 1) = (s + 1) * S := by ring
  omega

private lemma floop_ok {S A r cap : ℕ} (hr : 1 ≤ r) : ∀ (n f F : ℕ),
    floop S A r cap n (r ^ f) (sigmaPE r f) = true → f ≤ F → r ^ F ≤ cap →
    bad (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, f, F, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have := Nat.pow_le_pow_right hr hfF
      omega
    · rcases Nat.eq_or_lt_of_le hfF with rfl | hlt
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact floop_ok hr n (f + 1) F h2 hlt hF

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    4 * r + 99 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
  unfold leafD at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := Nat.mul_le_mul_left 4 hmin
  refine ⟨by omega, ?_⟩
  have e3 : 2 * (A * r) = r * d + r * S := by
    rw [← Nat.mul_add, show d + S = 2 * A by omega]; ring
  have e4 : S * (r + 1) = r * S + S := by ring
  have hrd0 : 0 < r * d := Nat.mul_pos (by omega) hd0
  rcases Nat.lt_or_ge f 2 with hf1 | hf2
  · obtain rfl : f = 1 := by omega
    rw [pow_one, sigmaPE_one] at K1 ⊢
    rw [pow_one] at hcap
    generalize hg : S * (r + 1) - 2 * (A * r) = gap
    have hgS : gap + r * d = S := by omega
    cases hb : bad gap
    · rfl
    · exfalso
      have hm : gap ∈ holes := List.contains_iff_mem.mp hb
      have h2 := List.all_eq_true.mp hE gap hm
      rw [show S - gap = r * d by omega, Nat.mul_mod_left, Nat.mul_div_cancel r hd0] at h2
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_true_eq_false, or_false] at h2
      rcases h2 with (h | h) | h <;> omega
  · have k2 := K2 hf2
    have hSr : S < r * d := by omega
    have hm := Nat.mod_add_div S d
    have hml := Nat.mod_lt S hd0
    have hlt1 : S / d < r := (Nat.div_lt_iff_lt_mul hd0).mpr hSr
    have hreq : S / d + 1 = r := by
      by_contra hne
      have c1 : S / d + 2 ≤ r := by omega
      have c2 := Nat.mul_le_mul_right d c1
      have c3 : (S / d + 2) * d = d * (S / d) + 2 * d := by ring
      omega
    rcases hF with (hF | hF) | hF
    · have c1 : d * (S / d) < d * r := by rw [Nat.mul_comm d r]; omega
      have c2 : d * r < d * (S / d + 1) := by rw [Nat.mul_comm d r, Nat.mul_add, Nat.mul_one]; omega
      have := Nat.lt_of_mul_lt_mul_left c1
      have := Nat.lt_of_mul_lt_mul_left c2
      omega
    · omega
    · rw [hreq] at hF
      have hs2 : 1 + r * (r + 1) = sigmaPE r 2 := by rw [sigmaPE_succ_eq, sigmaPE_one]
      rw [hs2] at hF
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 3705 ≤ A) (hP0 : 3705 ∣ A) (hP : PP A)
    (hr0 : 1813 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 29 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hok : leafOK lo cap (∑ d ∈ A.divisors, d) A = true)
    (hab : (A * r ^ f).Abundant) (hdef : ∀ d ∈ (A * r ^ f).properDivisors, d.Deficient) :
    (A * r ^ f).Pseudoperfect := by
  have hr2 := hr.two_le
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  have hNpos : 0 < A * r ^ f := Nat.mul_pos hApos (by omega)
  have hAmem : A ∈ (A * r ^ f).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have := Nat.mul_le_mul_left A (show 2 ≤ r ^ f by omega)
    omega
  have hAdef := hdef _ hAmem
  unfold Nat.Deficient at hAdef
  have hsA := sum_div_split hApos
  have hσN := sig_mul_pow hr hrA f
  unfold Nat.Abundant at hab
  have hsN := sum_div_split hNpos
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by omega
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
    intro hf2
    have hBpos : 0 < A * r := Nat.mul_pos hApos (by omega)
    have hBmem : A * r ∈ (A * r ^ f).properDivisors := by
      rw [Nat.mem_properDivisors]
      have k1 : r ^ 2 ≤ r ^ f := Nat.pow_le_pow_right (by omega) hf2
      have k2 : r * 2 ≤ r ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left r hr2
      refine ⟨Nat.mul_dvd_mul_left A (dvd_pow_self r (by omega)), ?_⟩
      have := Nat.mul_le_mul_left A (show r * 2 ≤ r ^ f by omega)
      rw [show A * (r * 2) = A * r * 2 by ring] at this
      omega
    have hBdef := hdef _ hBmem
    unfold Nat.Deficient at hBdef
    have hsB := sum_div_split hBpos
    have hσB := sig_mul_pow hr hrA 1
    rw [pow_one, sigmaPE_one] at hσB
    omega
  rw [hσN] at K1
  obtain ⟨h1, hbad⟩ := leaf_bad hr2 hlo hf hcap (by omega) K1 K2 hok
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 f
  have hP0N : 3705 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 3705 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 50 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma tD_pos : ∀ (k q : ℕ), 2 ≤ q → 0 < tD q k
  | 0, q, h => by simp only [tD]; omega
  | k + 1, q, h => by simp only [tD]; exact Nat.mul_pos (by omega) (tD_pos k (q + 2) (by omega))

private lemma sig_ratio {q l : ℕ} (e : ℕ) (hl : 2 ≤ l) (hlq : l ≤ q) :
    sigmaPE q e * (l - 1) ≤ q ^ e * l := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hg := geo_sig s e
  rw [Nat.add_sub_cancel]
  have hms : m * (s + 1) ≤ (m + 1) * s := by nlinarith
  have k1 : sigmaPE (s + 1) e * m * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := by
    calc sigmaPE (s + 1) e * m * (s + 1) = sigmaPE (s + 1) e * (m * (s + 1)) := by ring
      _ ≤ sigmaPE (s + 1) e * ((m + 1) * s) := Nat.mul_le_mul_left _ hms
      _ = (m + 1) * (s * sigmaPE (s + 1) e) := by ring
  have k2 : (m + 1) * (s * sigmaPE (s + 1) e) < (m + 1) * ((s + 1) * (s + 1) ^ e) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have k3 : (sigmaPE (s + 1) e * m) * (s + 1) < ((s + 1) ^ e * (m + 1)) * (s + 1) := by
    calc (sigmaPE (s + 1) e * m) * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := k1
      _ < (m + 1) * ((s + 1) * (s + 1) ^ e) := k2
      _ = ((s + 1) ^ e * (m + 1)) * (s + 1) := by ring
  exact (Nat.lt_of_mul_lt_mul_right k3).le

private lemma tail_sig : ∀ (k lo A N : ℕ), tailC k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, -, -⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := Nat.mul_le_mul_left _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sig k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := Nat.mul_le_mul_right _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := Nat.mul_le_mul_left _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact Nat.le_of_mul_le_mul_right k1 hpos

private lemma ab_cut {k lo A N : ℕ} (ht : tailC k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have h1 := tail_sig k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold Nat.Abundant at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := Nat.mul_le_mul_left _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hA hD)
  omega

private def tailA : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailA k (q + 2) (A * q ^ e) N

private lemma tail_sigA : ∀ (k lo A N : ℕ), tailA k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := Nat.mul_le_mul_left _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sigA k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := Nat.mul_le_mul_right _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := Nat.mul_le_mul_left _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact Nat.le_of_mul_le_mul_right k1 hpos

private lemma ab_cutA {k lo A N : ℕ} (ht : tailA k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have h1 := tail_sigA k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold Nat.Abundant at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := Nat.mul_le_mul_left _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hA hD)
  omega

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 3705 ≤ A → 3705 ∣ A → 29 ≤ lo → 37 ≤ lo + 2 * k →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [Nat.mul_div_cancel_left _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    have hApos : 0 < A := by omega
    obtain ⟨q, e, hq, hqlo, hqA, he, ht'⟩ := ht
    obtain ⟨M, hNM, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht'
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have hNdiv : N / A = q ^ e * M := by rw [hNM, mul_assoc, Nat.mul_div_cancel_left _ hApos]
    rw [hNdiv] at hcap
    have hqk : q ^ (k + 1) ≤ M := le_trans (Nat.pow_le_pow_left (by omega) _) hM
    have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (Nat.le_self_pow (Nat.succ_ne_zero k) (q + 2)) hM)
    have hσq := sig_mul_pow hq hqA e
    have hdvN : A * q ^ e ∣ N := ⟨M, hNM⟩
    have hltN : A * q ^ e < N := by
      have := Nat.mul_le_mul_left (A * q ^ e) hM2
      have := Nat.mul_pos hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 3705 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
        rcases hg with hg | ⟨hgm, hho⟩
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' hAq (Dvd.dvd.mul_right hP0 _) (by omega)
            (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hgm hho hab hdef
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) (by omega) hab hdef
        rw [hNM, Nat.mul_div_cancel_left _ (Nat.mul_pos hApos hpos), Nat.le_div_iff_mul_le hpos,
          Nat.mul_comm]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) (k + 1) q cap (∑ d ∈ A.divisors, d) A n pw s = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := Nat.pow_le_pow_right hq.pos hee
          have c2 := Nat.mul_le_mul c1 hqk
          omega
        · rcases Nat.eq_or_lt_of_le hee with heq | hlt
          · subst heq
            exact final_e h1
          · exact ihn (e' + 1) _ _ (pow_succ q e').symm (sigmaPE_succ_eq q e').symm (by omega) hlt h2
    have keyQ : ∀ (n q' : ℕ), q' % 2 = 1 → lo ≤ q' → q' ≤ q →
        qloop (gBB k) (k + 1) n q' cap (∑ d ∈ A.divisors, d) A = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro q' _ _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q' hq'o hlq' hq'q h
        simp only [qloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with (h | hc) | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_left hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact Nat.mul_le_mul (Nat.le_self_pow he.ne' q) hqk
          omega
        · exact (ab_cut (k := k + 1) (lo := q') ⟨q, e, hq, hq'q, hqA, he, ht'⟩ hApos (by omega) hc hab).elim
        · rcases Nat.eq_or_lt_of_le hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) (by omega) h2
    rw [gBB] at h
    exact keyQ 100000 lo hodd le_rfl hqlo h

/- The link: n = 3^1 * 5^1 * 13^e * 19^e times 5 further primes, the first at least 29. -/

private def PF (b2 b3 : ℕ) : ℕ := 3 ^ 1 * 5 ^ 1 * 13 ^ b2 * 19 ^ b3

private def SF (b2 b3 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 13 b2 * sigmaPE 19 b3

private lemma sigPF (b2 b3 : ℕ) : ∑ d ∈ (PF b2 b3).divisors, d = SF b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 5 ^ 1 * 13 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 5 ^ 1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 1) (q := 5) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) 1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b2 b3 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 3705 ≤ PF b2 b3 := by
  unfold PF
  calc (3705 : ℕ) = 3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 19 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 5 ^ 1 * 13 ^ b2 * 19 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 3705 ∣ PF b2 b3 := by
  unfold PF
  rw [show (3705 : ℕ) = 3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 19 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (dvd_refl _)) (pow_dvd_pow 13 hb2)) (pow_dvd_pow 19 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b2 _b3 q : ℕ) : Bool :=
  (q == 37)

private def caseOK (b2 b3 q e : ℕ) : Bool :=
  !decide (PF b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b2 b3 q ||
  decide (SF b2 b3 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b2 b3 * q ^ e) * tD (q + 2) 3) ||
  (decide (5 * q + 122 ≤ PF b2 b3) && (
  (decide (78 ≤ Nat.gcd (SF b2 b3 * sigmaPE q e) (2 * (PF b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b2 b3 * sigmaPE q e) (2 * (PF b2 b3 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b2 b3 * q ^ e)) (SF b2 b3 * sigmaPE q e) (PF b2 b3 * q ^ e)))

private def qsR (b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 7).all (fun e => caseOK b2 b3 q e))

private def qsOK (b2 b3 : ℕ) : Bool := qsR b2 b3 29 1516

private def boxOK (b2 b3 : ℕ) : Bool :=
  !decide (PF b2 b3 * 38418765 < 10 ^ 21) || decide (2 * PF b2 b3 ≤ SF b2 b3) ||
    (baseOK (PF b2 b3) (SF b2 b3) [(3, 1), (5, 1), (13, b2), (19, b3)] && qsOK b2 b3)

private lemma qs_cut {b2 b3 : ℕ} (c : ℕ) (h1 : qsR b2 b3 29 c = true)
    (hout : 10 ^ 21 ≤ PF b2 b3 * (29 + 2 * c) * RQ (29 + 2 * c)) : qsOK b2 b3 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 29 + 2 * c ≤ 29 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 29 + 2 * i ≤ (29 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b2 b3 * (29 + 2 * c) * RQ (29 + 2 * c) ≤ PF b2 b3 * (29 + 2 * i) ^ e * RQ (29 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b2 b3 * (29 + 2 * i) ^ e * RQ (29 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private def baseB (b2 b3 : ℕ) : Bool := baseOK (PF b2 b3) (SF b2 b3) [(3, 1), (5, 1), (13, b2), (19, b3)]

private lemma box_of {b2 b3 : ℕ} (hb : baseB b2 b3 = true) (hq : qsOK b2 b3 = true) : boxOK b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b2 b3 lo a = true) (h2 : qsR b2 b3 (lo + 2 * a) c = true) : qsR b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b2 b3 q e : ℕ} (hk : 5 * q + 122 ≤ PF b2 b3) (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b2 b3 * q ^ e)) (SF b2 b3 * sigmaPE q e) (PF b2 b3 * q ^ e) = true) : caseOK b2 b3 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def XB1 : PLift (baseB 1 1 = true) := ⟨by decide +kernel⟩
private def T2 : PLift (qloop (gBB 1) 2 99970 93 300228624097250 6451200 3330795 = true) := ⟨by decide +kernel⟩
private def S3 : PLift (segQ (gBB 1) 2 300228624097250 6451200 3330795 13 67 = true) := ⟨by decide +kernel⟩
private def S4 : PLift (segQ (gBB 1) 2 300228624097250 6451200 3330795 12 43 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 1) 2 300228624097250 6451200 3330795 5 33 = true) := ⟨by decide +kernel⟩
private lemma O6 : gBB 2 33 300228624097250 6451200 3330795 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 300228624097250 6451200 3330795 5 99995 33 S5.down (qloop_seg (gBB 1) 2 300228624097250 6451200 3330795 12 99983 43 S4.down (qloop_seg (gBB 1) 2 300228624097250 6451200 3330795 13 99970 67 S3.down T2.down)))

private def T7 : PLift (qloop (gBB 1) 2 99968 97 9684794325717 200188800 103254645 = true) := ⟨by decide +kernel⟩
private def S8 : PLift (segQ (gBB 1) 2 9684794325717 200188800 103254645 25 47 = true) := ⟨by decide +kernel⟩
private def S9 : PLift (segQ (gBB 1) 2 9684794325717 200188800 103254645 7 33 = true) := ⟨by decide +kernel⟩
private lemma O10 : gBB 2 33 9684794325717 200188800 103254645 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 9684794325717 200188800 103254645 7 99993 33 S9.down (qloop_seg (gBB 1) 2 9684794325717 200188800 103254645 25 99968 47 S8.down T7.down))

private def H11 : PLift ((gtest 6206054400 3200893995 || gBB 2 33 312412720184 6206054400 3200893995) = true) := ⟨by decide +kernel⟩
private def H12 : PLift ((gtest 192387888000 99227713845 || gBB 2 33 10077829683 192387888000 99227713845) = true) := ⟨by decide +kernel⟩
private def H13 : PLift ((gtest 5964024729600 3076059129195 || gBB 2 33 325091280 5964024729600 3076059129195) = true) := ⟨by decide +kernel⟩
private def H14 : PLift ((gtest 184884766819200 95357833005045 || gBB 2 33 10486815 184884766819200 95357833005045) = true) := ⟨by decide +kernel⟩
private def H15 : PLift ((gtest 5731427771596800 2956092823156395 || gBB 2 33 338284 5731427771596800 2956092823156395) = true) := ⟨by decide +kernel⟩
private def E16 : PLift (eloop (gBB 2) 3 31 9307087347014751 201600 107445 93 852891037441 881320738689 = true) := ⟨by decide +kernel⟩
private def H17 : PLift ((gtest 7660800 3975465 || gBB 2 39 251542901270668 7660800 3975465) = true) := ⟨by decide +kernel⟩
private def H18 : PLift ((gtest 283651200 147092205 || gBB 2 39 6798456791099 283651200 147092205) = true) := ⟨by decide +kernel⟩
private def H19 : PLift ((gtest 10495296000 5442411585 || gBB 2 39 183742075435 10495296000 5442411585) = true) := ⟨by decide +kernel⟩
private def H20 : PLift ((gtest 388326153600 201369228645 || gBB 2 39 4966002038 388326153600 201369228645) = true) := ⟨by decide +kernel⟩
private def H21 : PLift ((gtest 14368067884800 7450661459865 || gBB 2 39 134216271 14368067884800 7450661459865) = true) := ⟨by decide +kernel⟩
private def H22 : PLift ((gtest 531618511939200 275674474015005 || gBB 2 39 3627466 531618511939200 275674474015005) = true) := ⟨by decide +kernel⟩
private def H23 : PLift ((gtest 19669884941952000 10199955538555185 || gBB 2 39 98039 19669884941952000 10199955538555185) = true) := ⟨by decide +kernel⟩
private def E24 : PLift (eloop (gBB 2) 3 37 9307087347014751 201600 107445 93 3512479453921 3610048327641 = true) := ⟨by decide +kernel⟩
private def H25 : PLift ((gtest 8467200 4405245 || gBB 2 43 227002130414993 8467200 4405245) = true) := ⟨by decide +kernel⟩
private def H26 : PLift ((gtest 347356800 180615045 || gBB 2 43 5536637327194 347356800 180615045) = true) := ⟨by decide +kernel⟩
private def H27 : PLift ((gtest 14241830400 7405216845 || gBB 2 43 135039934809 14241830400 7405216845) = true) := ⟨by decide +kernel⟩
private def H28 : PLift ((gtest 583915248000 303613890645 || gBB 2 43 3293656946 583915248000 303613890645) = true) := ⟨by decide +kernel⟩
private def H29 : PLift ((gtest 23940525369600 12448169516445 || gBB 2 43 80333096 23940525369600 12448169516445) = true) := ⟨by decide +kernel⟩
private def H30 : PLift ((gtest 981561540355200 510374950174245 || gBB 2 43 1959343 981561540355200 510374950174245) = true) := ⟨by decide +kernel⟩
private def E31 : PLift (eloop (gBB 2) 3 41 9307087347014751 201600 107445 94 194754273881 199623130728 = true) := ⟨by decide +kernel⟩
private def H32 : PLift ((gtest 8870400 4620135 || gBB 2 45 216443891791040 8870400 4620135) = true) := ⟨by decide +kernel⟩
private def H33 : PLift ((gtest 381628800 198665805 || gBB 2 45 5033578878861 381628800 198665805) = true) := ⟨by decide +kernel⟩
private def H34 : PLift ((gtest 16410240000 8542629615 || gBB 2 45 117059973927 16410240000 8542629615) = true) := ⟨by decide +kernel⟩
private def H35 : PLift ((gtest 705640521600 367333073445 || gBB 2 45 2722324975 705640521600 367333073445) = true) := ⟨by decide +kernel⟩
private def H36 : PLift ((gtest 30342542630400 15795322158135 || gBB 2 45 63309883 30342542630400 15795322158135) = true) := ⟨by decide +kernel⟩
private def H37 : PLift ((gtest 1304729333308800 679198852799805 || gBB 2 45 1472322 1304729333308800 679198852799805) = true) := ⟨by decide +kernel⟩
private def E38 : PLift (eloop (gBB 2) 3 43 9307087347014751 201600 107445 94 271818611107 278290482800 = true) := ⟨by decide +kernel⟩
private def T39 : PLift (qloop (gBB 2) 3 99985 61 9307087347014751 201600 107445 = true) := ⟨by decide +kernel⟩
private def S40 : PLift (segQ (gBB 2) 3 9307087347014751 201600 107445 8 45 = true) := ⟨by decide +kernel⟩
private def S41 : PLift (segQ (gBB 2) 3 9307087347014751 201600 107445 1 39 = true) := ⟨by decide +kernel⟩
private def S42 : PLift (segQ (gBB 2) 3 9307087347014751 201600 107445 2 33 = true) := ⟨by decide +kernel⟩
private lemma O43 : gBB 3 31 9307087347014751 201600 107445 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 9307087347014751 201600 107445 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 9307087347014751) (num := 201600) (den := 107445) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 6451200 3330795) O6) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 200188800 103254645) O10) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 97) (pw := 29791) (s := 30784) H11.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 96) (pw := 923521) (s := 954305) H12.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 95) (pw := 28629151) (s := 29583456) H13.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 94) (pw := 887503681) (s := 917087137) H14.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 93) (pw := 27512614111) (s := 28429701248) H15.down E16.down)))))))) (qloop_seg (gBB 2) 3 9307087347014751 201600 107445 2 99997 33 S42.down (qloop_seg (gBB 2) 3 9307087347014751 201600 107445 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 9307087347014751) (num := 201600) (den := 107445) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 99) (pw := 37) (s := 38) H17.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 98) (pw := 1369) (s := 1407) H18.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 97) (pw := 50653) (s := 52060) H19.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 96) (pw := 1874161) (s := 1926221) H20.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 95) (pw := 69343957) (s := 71270178) H21.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 94) (pw := 2565726409) (s := 2636996587) H22.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 93) (pw := 94931877133) (s := 97568873720) H23.down E24.down)))))))) (qloop_seg (gBB 2) 3 9307087347014751 201600 107445 1 99995 39 S41.down (qloop_seg (gBB 2) 3 9307087347014751 201600 107445 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 9307087347014751) (num := 201600) (den := 107445) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 99) (pw := 41) (s := 42) H25.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 98) (pw := 1681) (s := 1723) H26.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 97) (pw := 68921) (s := 70644) H27.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 96) (pw := 2825761) (s := 2896405) H28.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 95) (pw := 115856201) (s := 118752606) H29.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 94) (pw := 4750104241) (s := 4868856847) H30.down E31.down))))))) (qloop_seg (gBB 2) 3 9307087347014751 201600 107445 1 99993 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 9307087347014751) (num := 201600) (den := 107445) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 99) (pw := 43) (s := 44) H32.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 98) (pw := 1849) (s := 1893) H33.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 97) (pw := 79507) (s := 81400) H34.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 96) (pw := 3418801) (s := 3500201) H35.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 95) (pw := 147008443) (s := 150508644) H36.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 9307087347014751) (num := 201600) (den := 107445) (n := 94) (pw := 6321363049) (s := 6471871693) H37.down E38.down))))))) (qloop_seg (gBB 2) 3 9307087347014751 201600 107445 8 99985 45 S40.down T39.down)))))))

private def C44 : PLift (caseOK 1 1 29 2 = true) := ⟨by decide +kernel⟩
private def T45 : PLift (qloop (gBB 1) 2 99968 97 356990040543 5431910400 2801198595 = true) := ⟨by decide +kernel⟩
private def S46 : PLift (segQ (gBB 1) 2 356990040543 5431910400 2801198595 22 53 = true) := ⟨by decide +kernel⟩
private def S47 : PLift (segQ (gBB 1) 2 356990040543 5431910400 2801198595 10 33 = true) := ⟨by decide +kernel⟩
private lemma O48 : gBB 2 33 356990040543 5431910400 2801198595 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 356990040543 5431910400 2801198595 10 99990 33 S47.down (qloop_seg (gBB 1) 2 356990040543 5431910400 2801198595 22 99968 53 S46.down T45.down))

private def T49 : PLift (qloop (gBB 1) 2 99967 99 11515807759 168558969600 86837156445 = true) := ⟨by decide +kernel⟩
private def S50 : PLift (segQ (gBB 1) 2 11515807759 168558969600 86837156445 14 71 = true) := ⟨by decide +kernel⟩
private def S51 : PLift (segQ (gBB 1) 2 11515807759 168558969600 86837156445 19 33 = true) := ⟨by decide +kernel⟩
private lemma O52 : gBB 2 33 11515807759 168558969600 86837156445 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 11515807759 168558969600 86837156445 19 99981 33 S51.down (qloop_seg (gBB 1) 2 11515807759 168558969600 86837156445 14 99967 71 S50.down T49.down))

private def H53 : PLift ((gtest 5225497804800 2691951849795 || gBB 2 33 371477669 5225497804800 2691951849795) = true) := ⟨by decide +kernel⟩
private def H54 : PLift ((gtest 161990601696000 83450507343645 || gBB 2 33 11983150 161990601696000 83450507343645) = true) := ⟨by decide +kernel⟩
private def H55 : PLift ((gtest 5021708822323200 2586965727652995 || gBB 2 33 386553 5021708822323200 2586965727652995) = true) := ⟨by decide +kernel⟩
private def E56 : PLift (eloop (gBB 2) 3 31 11066691256854 169747200 90361245 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T57 : PLift (qloop (gBB 2) 3 99984 63 11066691256854 169747200 90361245 = true) := ⟨by decide +kernel⟩
private def S58 : PLift (segQ (gBB 2) 3 11066691256854 169747200 90361245 5 53 = true) := ⟨by decide +kernel⟩
private def S59 : PLift (segQ (gBB 2) 3 11066691256854 169747200 90361245 5 43 = true) := ⟨by decide +kernel⟩
private def S60 : PLift (segQ (gBB 2) 3 11066691256854 169747200 90361245 1 41 = true) := ⟨by decide +kernel⟩
private def S61 : PLift (segQ (gBB 2) 3 11066691256854 169747200 90361245 4 33 = true) := ⟨by decide +kernel⟩
private lemma O62 : gBB 3 31 11066691256854 169747200 90361245 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 11066691256854 169747200 90361245 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 11066691256854) (num := 169747200) (den := 90361245) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 11066691256854) (num := 169747200) (den := 90361245) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 5431910400 2801198595) O48) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 11066691256854) (num := 169747200) (den := 90361245) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 168558969600 86837156445) O52) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 11066691256854) (num := 169747200) (den := 90361245) (n := 97) (pw := 29791) (s := 30784) H53.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 11066691256854) (num := 169747200) (den := 90361245) (n := 96) (pw := 923521) (s := 954305) H54.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 11066691256854) (num := 169747200) (den := 90361245) (n := 95) (pw := 28629151) (s := 29583456) H55.down E56.down)))))) (qloop_seg (gBB 2) 3 11066691256854 169747200 90361245 4 99995 33 S61.down (qloop_seg (gBB 2) 3 11066691256854 169747200 90361245 1 99994 41 S60.down (qloop_seg (gBB 2) 3 11066691256854 169747200 90361245 5 99989 43 S59.down (qloop_seg (gBB 2) 3 11066691256854 169747200 90361245 5 99984 53 S58.down T57.down)))))

private def H63 : PLift ((gtest 157525616640 81234759255 || gBB 2 33 12310001398 157525616640 81234759255) = true) := ⟨by decide +kernel⟩
private def H64 : PLift ((gtest 4888216791360 2518277536905 || gBB 2 33 397096819 4888216791360 2518277536905) = true) := ⟨by decide +kernel⟩
private def H65 : PLift ((gtest 151539643207680 78066603644055 || gBB 2 33 12809574 151539643207680 78066603644055) = true) := ⟨by decide +kernel⟩
private def H66 : PLift ((gtest 4697733862113600 2420064712965705 || gBB 2 33 413212 4697733862113600 2420064712965705) = true) := ⟨by decide +kernel⟩
private def E67 : PLift (eloop (gBB 2) 3 31 381610043339 4922675520 2620476105 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T68 : PLift (qloop (gBB 2) 3 99984 63 381610043339 4922675520 2620476105 = true) := ⟨by decide +kernel⟩
private def S69 : PLift (segQ (gBB 2) 3 381610043339 4922675520 2620476105 10 43 = true) := ⟨by decide +kernel⟩
private def S70 : PLift (segQ (gBB 2) 3 381610043339 4922675520 2620476105 5 33 = true) := ⟨by decide +kernel⟩
private lemma O71 : gBB 3 31 381610043339 4922675520 2620476105 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 381610043339 4922675520 2620476105 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 381610043339) (num := 4922675520) (den := 2620476105) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 381610043339) (num := 4922675520) (den := 2620476105) (n := 99) (pw := 31) (s := 32) H63.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 381610043339) (num := 4922675520) (den := 2620476105) (n := 98) (pw := 961) (s := 993) H64.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 381610043339) (num := 4922675520) (den := 2620476105) (n := 97) (pw := 29791) (s := 30784) H65.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 381610043339) (num := 4922675520) (den := 2620476105) (n := 96) (pw := 923521) (s := 954305) H66.down E67.down))))) (qloop_seg (gBB 2) 3 381610043339 4922675520 2620476105 5 99994 33 S70.down (qloop_seg (gBB 2) 3 381610043339 4922675520 2620476105 10 99984 43 S69.down T68.down)))

private def C72 : PLift (caseOK 1 1 29 5 = true) := ⟨by decide +kernel⟩
private def C73 : PLift (caseOK 1 1 29 6 = true) := ⟨by decide +kernel⟩
private def C74 : PLift (caseOK 1 1 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH75 : qsR 1 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O43)
    · exact C44.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O62)
    · exact (caseOK_of (q := 29) (e := 4) (by norm_num [PF]) O71)
    · exact C72.down
    · exact C73.down
    · exact C74.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 1 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H76 : PLift ((gtest 9031680 4709055 || gBB 2 43 212356831678542 9031680 4709055) = true) := ⟨by decide +kernel⟩
private def H77 : PLift ((gtest 370513920 193071255 || gBB 2 43 5179434918988 370513920 193071255) = true) := ⟨by decide +kernel⟩
private def H78 : PLift ((gtest 15191285760 7915921455 || gBB 2 43 126327680950 15191285760 7915921455) = true) := ⟨by decide +kernel⟩
private def H79 : PLift ((gtest 622842931200 324552779655 || gBB 2 43 3081162950 622842931200 324552779655) = true) := ⟨by decide +kernel⟩
private def H80 : PLift ((gtest 25536560394240 13306663965855 || gBB 2 43 75150315 25536560394240 13306663965855) = true) := ⟨by decide +kernel⟩
private def H81 : PLift ((gtest 1046998976378880 545573222600055 || gBB 2 43 1832934 1046998976378880 545573222600055) = true) := ⟨by decide +kernel⟩
private def E82 : PLift (eloop (gBB 2) 3 41 8706630098820251 215040 114855 94 194754273881 199623130728 = true) := ⟨by decide +kernel⟩
private def T83 : PLift (qloop (gBB 2) 3 99987 59 8706630098820251 215040 114855 = true) := ⟨by decide +kernel⟩
private def S84 : PLift (segQ (gBB 2) 3 8706630098820251 215040 114855 8 43 = true) := ⟨by decide +kernel⟩
private def S85 : PLift (segQ (gBB 2) 3 8706630098820251 215040 114855 4 33 = true) := ⟨by decide +kernel⟩
private lemma O86 : gBB 3 33 8706630098820251 215040 114855 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 8706630098820251 215040 114855 4 99996 33 S85.down (qloop_seg (gBB 2) 3 8706630098820251 215040 114855 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 8706630098820251) (num := 215040) (den := 114855) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 8706630098820251) (num := 215040) (den := 114855) (n := 99) (pw := 41) (s := 42) H76.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 8706630098820251) (num := 215040) (den := 114855) (n := 98) (pw := 1681) (s := 1723) H77.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 8706630098820251) (num := 215040) (den := 114855) (n := 97) (pw := 68921) (s := 70644) H78.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 8706630098820251) (num := 215040) (den := 114855) (n := 96) (pw := 2825761) (s := 2896405) H79.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 8706630098820251) (num := 215040) (den := 114855) (n := 95) (pw := 115856201) (s := 118752606) H80.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 8706630098820251) (num := 215040) (den := 114855) (n := 94) (pw := 4750104241) (s := 4868856847) H81.down E82.down))))))) (qloop_seg (gBB 2) 3 8706630098820251 215040 114855 8 99987 43 S84.down T83.down)))

private def H87 : PLift ((gtest 280264320 145980705 || gBB 2 43 6850220376727 280264320 145980705) = true) := ⟨by decide +kernel⟩
private def H88 : PLift ((gtest 11497510080 5985208905 || gBB 2 43 167078545773 11497510080 5985208905) = true) := ⟨by decide +kernel⟩
private def H89 : PLift ((gtest 471404586240 245393565105 || gBB 2 43 4075086482 471404586240 245393565105) = true) := ⟨by decide +kernel⟩
private def H90 : PLift ((gtest 19327594708800 10061136169305 || gBB 2 43 99392353 19327594708800 10061136169305) = true) := ⟨by decide +kernel⟩
private def H91 : PLift ((gtest 792431389733760 412506582941505 || gBB 2 43 2424203 792431389733760 412506582941505) = true) := ⟨by decide +kernel⟩
private def E92 : PLift (eloop (gBB 2) 3 41 280859035445814 6672960 3560505 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def T93 : PLift (qloop (gBB 2) 3 99986 61 280859035445814 6672960 3560505 = true) := ⟨by decide +kernel⟩
private def S94 : PLift (segQ (gBB 2) 3 280859035445814 6672960 3560505 9 43 = true) := ⟨by decide +kernel⟩
private def S95 : PLift (segQ (gBB 2) 3 280859035445814 6672960 3560505 4 33 = true) := ⟨by decide +kernel⟩
private lemma O96 : gBB 3 33 280859035445814 6672960 3560505 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 280859035445814 6672960 3560505 4 99996 33 S95.down (qloop_seg (gBB 2) 3 280859035445814 6672960 3560505 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 280859035445814) (num := 6672960) (den := 3560505) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 280859035445814) (num := 6672960) (den := 3560505) (n := 99) (pw := 41) (s := 42) H87.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 280859035445814) (num := 6672960) (den := 3560505) (n := 98) (pw := 1681) (s := 1723) H88.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 280859035445814) (num := 6672960) (den := 3560505) (n := 97) (pw := 68921) (s := 70644) H89.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 280859035445814) (num := 6672960) (den := 3560505) (n := 96) (pw := 2825761) (s := 2896405) H90.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 280859035445814) (num := 6672960) (den := 3560505) (n := 95) (pw := 115856201) (s := 118752606) H91.down E92.down)))))) (qloop_seg (gBB 2) 3 280859035445814 6672960 3560505 9 99986 43 S94.down T93.down)))

private def C97 : PLift (caseOK 1 1 31 3 = true) := ⟨by decide +kernel⟩
private def T98 : PLift (qloop (gBB 2) 3 99986 61 292257060817 6412929600 3421645305 = true) := ⟨by decide +kernel⟩
private def S99 : PLift (segQ (gBB 2) 3 292257060817 6412929600 3421645305 4 53 = true) := ⟨by decide +kernel⟩
private def S100 : PLift (segQ (gBB 2) 3 292257060817 6412929600 3421645305 10 33 = true) := ⟨by decide +kernel⟩
private lemma O101 : gBB 3 33 292257060817 6412929600 3421645305 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 292257060817 6412929600 3421645305 10 99990 33 S100.down (qloop_seg (gBB 2) 3 292257060817 6412929600 3421645305 4 99986 53 S99.down T98.down))

private def C102 : PLift (caseOK 1 1 31 5 = true) := ⟨by decide +kernel⟩
private def C103 : PLift (caseOK 1 1 31 6 = true) := ⟨by decide +kernel⟩
private def C104 : PLift (caseOK 1 1 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH105 : qsR 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O86)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O96)
    · exact C97.down
    · exact (caseOK_of (q := 31) (e := 4) (by norm_num [PF]) O101)
    · exact C102.down
    · exact C103.down
    · exact C104.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS106 : PLift (qsR 1 1 33 51 = true) := ⟨by decide +kernel⟩
private def QS107 : PLift (qsR 1 1 135 500 = true) := ⟨by decide +kernel⟩
private def QS108 : PLift (qsR 1 1 1135 500 = true) := ⟨by decide +kernel⟩
private def QS109 : PLift (qsR 1 1 2135 463 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 1 1 = true) := ⟨box_of XB1.down (qs_split 29 1 1515 QH75 (qs_split 31 1 1514 QH105 (qs_split 33 51 1463 QS106.down (qs_split 135 500 963 QS107.down (qs_split 1135 500 463 QS108.down QS109.down)))))⟩

private def XB110 : PLift (baseB 1 2 = true) := ⟨by decide +kernel⟩
private def T111 : PLift (qloop (gBB 1) 2 99966 101 15801506531434 122895360 63285105 = true) := ⟨by decide +kernel⟩
private def S112 : PLift (segQ (gBB 1) 2 15801506531434 122895360 63285105 21 59 = true) := ⟨by decide +kernel⟩
private def S113 : PLift (segQ (gBB 1) 2 15801506531434 122895360 63285105 8 43 = true) := ⟨by decide +kernel⟩
private def S114 : PLift (segQ (gBB 1) 2 15801506531434 122895360 63285105 5 33 = true) := ⟨by decide +kernel⟩
private lemma O115 : gBB 2 33 15801506531434 122895360 63285105 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 15801506531434 122895360 63285105 5 99995 33 S114.down (qloop_seg (gBB 1) 2 15801506531434 122895360 63285105 8 99987 43 S113.down (qloop_seg (gBB 1) 2 15801506531434 122895360 63285105 21 99966 59 S112.down T111.down)))

private def T116 : PLift (qloop (gBB 1) 2 99964 105 509726017143 3813596640 1961838255 = true) := ⟨by decide +kernel⟩
private def S117 : PLift (segQ (gBB 1) 2 509726017143 3813596640 1961838255 19 67 = true) := ⟨by decide +kernel⟩
private def S118 : PLift (segQ (gBB 1) 2 509726017143 3813596640 1961838255 12 43 = true) := ⟨by decide +kernel⟩
private def S119 : PLift (segQ (gBB 1) 2 509726017143 3813596640 1961838255 5 33 = true) := ⟨by decide +kernel⟩
private lemma O120 : gBB 2 33 509726017143 3813596640 1961838255 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 509726017143 3813596640 1961838255 5 99995 33 S119.down (qloop_seg (gBB 1) 2 509726017143 3813596640 1961838255 12 99983 43 S118.down (qloop_seg (gBB 1) 2 509726017143 3813596640 1961838255 19 99964 67 S117.down T116.down)))

private def H121 : PLift ((gtest 118225336320 60816985905 || gBB 2 33 16442774746 118225336320 60816985905) = true) := ⟨by decide +kernel⟩
private def T122 : PLift (qloop (gBB 1) 2 99964 105 530412088 3664989266400 1885326563055 = true) := ⟨by decide +kernel⟩
private def S123 : PLift (segQ (gBB 1) 2 530412088 3664989266400 1885326563055 36 33 = true) := ⟨by decide +kernel⟩
private lemma O124 : gBB 2 33 530412088 3664989266400 1885326563055 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 530412088 3664989266400 1885326563055 36 99964 33 S123.down T122.down)

private def H125 : PLift ((gtest 113614671098880 58445123454705 || gBB 2 33 17110067 113614671098880 58445123454705) = true) := ⟨by decide +kernel⟩
private def H126 : PLift ((gtest 3522054807905760 1811798827095855 || gBB 2 33 551937 3522054807905760 1811798827095855) = true) := ⟨by decide +kernel⟩
private def E127 : PLift (eloop (gBB 2) 3 31 489846702474460 3840480 2041455 94 27512614111 28429701248 = true) := ⟨by decide +kernel⟩
private def H128 : PLift ((gtest 145938240 75533835 || gBB 2 39 13239100066877 145938240 75533835) = true) := ⟨by decide +kernel⟩
private def H129 : PLift ((gtest 5403555360 2794751895 || gBB 2 39 357813515321 5403555360 2794751895) = true) := ⟨by decide +kernel⟩
private def H130 : PLift ((gtest 199935388800 103405820115 || gBB 2 39 9670635549 199935388800 103405820115) = true) := ⟨by decide +kernel⟩
private def H131 : PLift ((gtest 7397613226080 3826015344255 || gBB 2 39 261368528 7397613226080 3826015344255) = true) := ⟨by decide +kernel⟩
private def H132 : PLift ((gtest 273711693205440 141562567737435 || gBB 2 39 7064014 273711693205440 141562567737435) = true) := ⟨by decide +kernel⟩
private def H133 : PLift ((gtest 10127332652441760 5237815006285095 || gBB 2 39 190919 10127332652441760 5237815006285095) = true) := ⟨by decide +kernel⟩
private def E134 : PLift (eloop (gBB 2) 3 37 489846702474460 3840480 2041455 94 94931877133 97568873720 = true) := ⟨by decide +kernel⟩
private def H135 : PLift ((gtest 161300160 83699655 || gBB 2 43 11947480548157 161300160 83699655) = true) := ⟨by decide +kernel⟩
private def H136 : PLift ((gtest 6617147040 3431685855 || gBB 2 43 291401964589 6617147040 3431685855) = true) := ⟨by decide +kernel⟩
private def H137 : PLift ((gtest 271306869120 140699120055 || gBB 2 43 7107364989 271306869120 140699120055) = true) := ⟨by decide +kernel⟩
private def H138 : PLift ((gtest 11123585474400 5768663922255 || gBB 2 43 173350365 11123585474400 5768663922255) = true) := ⟨by decide +kernel⟩
private def H139 : PLift ((gtest 456067008290880 236515220812455 || gBB 2 43 4228057 456067008290880 236515220812455) = true) := ⟨by decide +kernel⟩
private def H140 : PLift ((gtest 18698747343766560 9697124053310655 || gBB 2 43 103123 18698747343766560 9697124053310655) = true) := ⟨by decide +kernel⟩
private def E141 : PLift (eloop (gBB 2) 3 41 489846702474460 3840480 2041455 94 194754273881 199623130728 = true) := ⟨by decide +kernel⟩
private def H142 : PLift ((gtest 168981120 87782565 || gBB 2 45 11391783778475 168981120 87782565) = true) := ⟨by decide +kernel⟩
private def H143 : PLift ((gtest 7270028640 3774650295 || gBB 2 45 264925204150 7270028640 3774650295) = true) := ⟨by decide +kernel⟩
private def H144 : PLift ((gtest 312615072000 162309962685 || gBB 2 45 6161051259 312615072000 162309962685) = true) := ⟨by decide +kernel⟩
private def H145 : PLift ((gtest 13442451936480 6979328395455 || gBB 2 45 143280261 13442451936480 6979328395455) = true) := ⟨by decide +kernel⟩
private def H146 : PLift ((gtest 578025437109120 300111121004565 || gBB 2 45 3332099 578025437109120 300111121004565) = true) := ⟨by decide +kernel⟩
private def E147 : PLift (eloop (gBB 2) 3 43 489846702474460 3840480 2041455 95 6321363049 6471871693 = true) := ⟨by decide +kernel⟩
private def T148 : PLift (qloop (gBB 2) 3 99984 63 489846702474460 3840480 2041455 = true) := ⟨by decide +kernel⟩
private def S149 : PLift (segQ (gBB 2) 3 489846702474460 3840480 2041455 9 45 = true) := ⟨by decide +kernel⟩
private def S150 : PLift (segQ (gBB 2) 3 489846702474460 3840480 2041455 1 39 = true) := ⟨by decide +kernel⟩
private def S151 : PLift (segQ (gBB 2) 3 489846702474460 3840480 2041455 2 33 = true) := ⟨by decide +kernel⟩
private lemma O152 : gBB 3 31 489846702474460 3840480 2041455 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 489846702474460 3840480 2041455 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 489846702474460) (num := 3840480) (den := 2041455) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 122895360 63285105) O115) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 3813596640 1961838255) O120) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 97) (pw := 29791) (s := 30784) H121.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 96) (pw := 923521) (s := 954305) (rec_ok (a := gtest 3664989266400 1885326563055) O124) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 95) (pw := 28629151) (s := 29583456) H125.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 94) (pw := 887503681) (s := 917087137) H126.down E127.down))))))) (qloop_seg (gBB 2) 3 489846702474460 3840480 2041455 2 99997 33 S151.down (qloop_seg (gBB 2) 3 489846702474460 3840480 2041455 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 489846702474460) (num := 3840480) (den := 2041455) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 99) (pw := 37) (s := 38) H128.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 98) (pw := 1369) (s := 1407) H129.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 97) (pw := 50653) (s := 52060) H130.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 96) (pw := 1874161) (s := 1926221) H131.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 95) (pw := 69343957) (s := 71270178) H132.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 94) (pw := 2565726409) (s := 2636996587) H133.down E134.down))))))) (qloop_seg (gBB 2) 3 489846702474460 3840480 2041455 1 99995 39 S150.down (qloop_seg (gBB 2) 3 489846702474460 3840480 2041455 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 489846702474460) (num := 3840480) (den := 2041455) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 99) (pw := 41) (s := 42) H135.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 98) (pw := 1681) (s := 1723) H136.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 97) (pw := 68921) (s := 70644) H137.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 96) (pw := 2825761) (s := 2896405) H138.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 95) (pw := 115856201) (s := 118752606) H139.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 94) (pw := 4750104241) (s := 4868856847) H140.down E141.down))))))) (qloop_seg (gBB 2) 3 489846702474460 3840480 2041455 1 99993 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 489846702474460) (num := 3840480) (den := 2041455) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 99) (pw := 43) (s := 44) H142.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 98) (pw := 1849) (s := 1893) H143.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 97) (pw := 79507) (s := 81400) H144.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 96) (pw := 3418801) (s := 3500201) H145.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 489846702474460) (num := 3840480) (den := 2041455) (n := 95) (pw := 147008443) (s := 150508644) H146.down E147.down)))))) (qloop_seg (gBB 2) 3 489846702474460 3840480 2041455 9 99984 45 S149.down T148.down)))))))

private def C153 : PLift (caseOK 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def T154 : PLift (qloop (gBB 1) 2 99964 105 18788949502 103477893120 53222773305 = true) := ⟨by decide +kernel⟩
private def S155 : PLift (segQ (gBB 1) 2 18788949502 103477893120 53222773305 31 43 = true) := ⟨by decide +kernel⟩
private def S156 : PLift (segQ (gBB 1) 2 18788949502 103477893120 53222773305 5 33 = true) := ⟨by decide +kernel⟩
private lemma O157 : gBB 2 33 18788949502 103477893120 53222773305 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 18788949502 103477893120 53222773305 5 99995 33 S156.down (qloop_seg (gBB 1) 2 18788949502 103477893120 53222773305 31 99964 43 S155.down T154.down))

private def T158 : PLift (qloop (gBB 1) 2 99962 109 606095145 3211048370880 1649905972455 = true) := ⟨by decide +kernel⟩
private def S159 : PLift (segQ (gBB 1) 2 606095145 3211048370880 1649905972455 13 83 = true) := ⟨by decide +kernel⟩
private def S160 : PLift (segQ (gBB 1) 2 606095145 3211048370880 1649905972455 25 33 = true) := ⟨by decide +kernel⟩
private lemma O161 : gBB 2 33 606095145 3211048370880 1649905972455 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 606095145 3211048370880 1649905972455 25 99975 33 S160.down (qloop_seg (gBB 1) 2 606095145 3211048370880 1649905972455 13 99962 83 S159.down T158.down))

private def H162 : PLift ((gtest 99545733181440 51147085146105 || gBB 2 33 19551456 99545733181440 51147085146105) = true) := ⟨by decide +kernel⟩
private def H163 : PLift ((gtest 3085920962308800 1585559639529255 || gBB 2 33 630692 3085920962308800 1585559639529255) = true) := ⟨by decide +kernel⟩
private def E164 : PLift (eloop (gBB 2) 3 31 582457434571 3233684160 1716863655 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T165 : PLift (qloop (gBB 2) 3 99983 65 582457434571 3233684160 1716863655 = true) := ⟨by decide +kernel⟩
private def S166 : PLift (segQ (gBB 2) 3 582457434571 3233684160 1716863655 11 43 = true) := ⟨by decide +kernel⟩
private def S167 : PLift (segQ (gBB 2) 3 582457434571 3233684160 1716863655 1 41 = true) := ⟨by decide +kernel⟩
private def S168 : PLift (segQ (gBB 2) 3 582457434571 3233684160 1716863655 4 33 = true) := ⟨by decide +kernel⟩
private lemma O169 : gBB 3 31 582457434571 3233684160 1716863655 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 582457434571 3233684160 1716863655 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 582457434571) (num := 3233684160) (den := 1716863655) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 582457434571) (num := 3233684160) (den := 1716863655) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 103477893120 53222773305) O157) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 582457434571) (num := 3233684160) (den := 1716863655) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 3211048370880 1649905972455) O161) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 582457434571) (num := 3233684160) (den := 1716863655) (n := 97) (pw := 29791) (s := 30784) H162.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 582457434571) (num := 3233684160) (den := 1716863655) (n := 96) (pw := 923521) (s := 954305) H163.down E164.down))))) (qloop_seg (gBB 2) 3 582457434571 3233684160 1716863655 4 99995 33 S168.down (qloop_seg (gBB 2) 3 582457434571 3233684160 1716863655 1 99994 41 S167.down (qloop_seg (gBB 2) 3 582457434571 3233684160 1716863655 11 99983 43 S166.down T165.down))))

private def T170 : PLift (qloop (gBB 1) 2 99964 105 647894810 3000862996992 1543460425845 = true) := ⟨by decide +kernel⟩
private def S171 : PLift (segQ (gBB 1) 2 647894810 3000862996992 1543460425845 11 83 = true) := ⟨by decide +kernel⟩
private def S172 : PLift (segQ (gBB 1) 2 647894810 3000862996992 1543460425845 25 33 = true) := ⟨by decide +kernel⟩
private lemma O173 : gBB 2 33 647894810 3000862996992 1543460425845 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 647894810 3000862996992 1543460425845 25 99975 33 S172.down (qloop_seg (gBB 1) 2 647894810 3000862996992 1543460425845 11 99964 83 S171.down T170.down))

private def H174 : PLift ((gtest 93120529875408 47847273201195 || gBB 2 33 20899832 93120529875408 47847273201195) = true) := ⟨by decide +kernel⟩
private def H175 : PLift ((gtest 2886830203106304 1483265469237045 || gBB 2 33 674188 2886830203106304 1483265469237045) = true) := ⟨by decide +kernel⟩
private def E176 : PLift (eloop (gBB 2) 3 31 20084739123 93776968656 49789045995 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T177 : PLift (qloop (gBB 2) 3 99983 65 20084739123 93776968656 49789045995 = true) := ⟨by decide +kernel⟩
private def S178 : PLift (segQ (gBB 2) 3 20084739123 93776968656 49789045995 9 47 = true) := ⟨by decide +kernel⟩
private def S179 : PLift (segQ (gBB 2) 3 20084739123 93776968656 49789045995 7 33 = true) := ⟨by decide +kernel⟩
private lemma O180 : gBB 3 31 20084739123 93776968656 49789045995 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 20084739123 93776968656 49789045995 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 20084739123) (num := 93776968656) (den := 49789045995) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 20084739123) (num := 93776968656) (den := 49789045995) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 3000862996992 1543460425845) O173) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 20084739123) (num := 93776968656) (den := 49789045995) (n := 98) (pw := 961) (s := 993) H174.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 20084739123) (num := 93776968656) (den := 49789045995) (n := 97) (pw := 29791) (s := 30784) H175.down E176.down)))) (qloop_seg (gBB 2) 3 20084739123 93776968656 49789045995 7 99992 33 S179.down (qloop_seg (gBB 2) 3 20084739123 93776968656 49789045995 9 99983 47 S178.down T177.down)))

private def C181 : PLift (caseOK 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C182 : PLift (caseOK 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C183 : PLift (caseOK 1 2 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH184 : qsR 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O152)
    · exact C153.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O169)
    · exact (caseOK_of (q := 29) (e := 4) (by norm_num [PF]) O180)
    · exact C181.down
    · exact C182.down
    · exact C183.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H185 : PLift ((gtest 172053504 89472045 || gBB 2 43 11176675351502 172053504 89472045) = true) := ⟨by decide +kernel⟩
private def H186 : PLift ((gtest 7058290176 3668353845 || gBB 2 43 272601837841 7058290176 3668353845) = true) := ⟨by decide +kernel⟩
private def H187 : PLift ((gtest 289393993728 150402507645 || gBB 2 43 6648825313 289393993728 150402507645) = true) := ⟨by decide +kernel⟩
private def H188 : PLift ((gtest 11865157839360 6166502813445 || gBB 2 43 162166471 11865157839360 6166502813445) = true) := ⟨by decide +kernel⟩
private def H189 : PLift ((gtest 486471475510272 252826615351245 || gBB 2 43 3955279 486471475510272 252826615351245) = true) := ⟨by decide +kernel⟩
private def H190 : PLift ((gtest 19945330500017664 10365891229401045 || gBB 2 43 96470 19945330500017664 10365891229401045) = true) := ⟨by decide +kernel⟩
private def E191 : PLift (eloop (gBB 2) 3 41 458243689411592 4096512 2182245 94 194754273881 199623130728 = true) := ⟨by decide +kernel⟩
private def T192 : PLift (qloop (gBB 2) 3 99986 61 458243689411592 4096512 2182245 = true) := ⟨by decide +kernel⟩
private def S193 : PLift (segQ (gBB 2) 3 458243689411592 4096512 2182245 7 47 = true) := ⟨by decide +kernel⟩
private def S194 : PLift (segQ (gBB 2) 3 458243689411592 4096512 2182245 2 43 = true) := ⟨by decide +kernel⟩
private def S195 : PLift (segQ (gBB 2) 3 458243689411592 4096512 2182245 4 33 = true) := ⟨by decide +kernel⟩
private lemma O196 : gBB 3 33 458243689411592 4096512 2182245 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 458243689411592 4096512 2182245 4 99996 33 S195.down (qloop_seg (gBB 2) 3 458243689411592 4096512 2182245 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 458243689411592) (num := 4096512) (den := 2182245) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 458243689411592) (num := 4096512) (den := 2182245) (n := 99) (pw := 41) (s := 42) H185.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 458243689411592) (num := 4096512) (den := 2182245) (n := 98) (pw := 1681) (s := 1723) H186.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 458243689411592) (num := 4096512) (den := 2182245) (n := 97) (pw := 68921) (s := 70644) H187.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 458243689411592) (num := 4096512) (den := 2182245) (n := 96) (pw := 2825761) (s := 2896405) H188.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 458243689411592) (num := 4096512) (den := 2182245) (n := 95) (pw := 115856201) (s := 118752606) H189.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 458243689411592) (num := 4096512) (den := 2182245) (n := 94) (pw := 4750104241) (s := 4868856847) H190.down E191.down))))))) (qloop_seg (gBB 2) 3 458243689411592 4096512 2182245 2 99993 43 S194.down (qloop_seg (gBB 2) 3 458243689411592 4096512 2182245 7 99986 47 S193.down T192.down))))

private def T197 : PLift (qloop (gBB 2) 3 99985 63 14782054497148 127119888 67649595 = true) := ⟨by decide +kernel⟩
private def S198 : PLift (segQ (gBB 2) 3 14782054497148 127119888 67649595 10 43 = true) := ⟨by decide +kernel⟩
private def S199 : PLift (segQ (gBB 2) 3 14782054497148 127119888 67649595 1 41 = true) := ⟨by decide +kernel⟩
private def S200 : PLift (segQ (gBB 2) 3 14782054497148 127119888 67649595 4 33 = true) := ⟨by decide +kernel⟩
private lemma O201 : gBB 3 33 14782054497148 127119888 67649595 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 14782054497148 127119888 67649595 4 99996 33 S200.down (qloop_seg (gBB 2) 3 14782054497148 127119888 67649595 1 99995 41 S199.down (qloop_seg (gBB 2) 3 14782054497148 127119888 67649595 10 99985 43 S198.down T197.down)))

private def C202 : PLift (caseOK 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C203 : PLift (caseOK 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C204 : PLift (caseOK 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C205 : PLift (caseOK 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C206 : PLift (caseOK 1 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH207 : qsR 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O196)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O201)
    · exact C202.down
    · exact C203.down
    · exact C204.down
    · exact C205.down
    · exact C206.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS208 : PLift (qsR 1 2 33 5 = true) := ⟨by decide +kernel⟩
private def QS209 : PLift (qsR 1 2 43 423 = true) := ⟨by decide +kernel⟩
private def QS210 : PLift (qsR 1 2 889 404 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 1 2 = true) := ⟨box_of XB110.down (qs_cut 834 (qs_split 29 1 833 QH184 (qs_split 31 1 832 QH207 (qs_split 33 5 827 QS208.down (qs_split 43 423 404 QS209.down QS210.down)))) (by decide +kernel))⟩

private def XB211 : PLift (baseB 1 3 = true) := ⟨by decide +kernel⟩
private def T212 : PLift (qloop (gBB 1) 2 99966 101 831658238496 2335334400 1202416995 = true) := ⟨by decide +kernel⟩
private def S213 : PLift (segQ (gBB 1) 2 831658238496 2335334400 1202416995 15 71 = true) := ⟨by decide +kernel⟩
private def S214 : PLift (segQ (gBB 1) 2 831658238496 2335334400 1202416995 14 43 = true) := ⟨by decide +kernel⟩
private def S215 : PLift (segQ (gBB 1) 2 831658238496 2335334400 1202416995 5 33 = true) := ⟨by decide +kernel⟩
private lemma O216 : gBB 2 33 831658238496 2335334400 1202416995 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 831658238496 2335334400 1202416995 5 99995 33 S215.down (qloop_seg (gBB 1) 2 831658238496 2335334400 1202416995 14 99981 43 S214.down (qloop_seg (gBB 1) 2 831658238496 2335334400 1202416995 15 99966 71 S213.down T212.down)))

private def T217 : PLift (qloop (gBB 1) 2 99964 105 26827685112 72468345600 37274926845 = true) := ⟨by decide +kernel⟩
private def S218 : PLift (segQ (gBB 1) 2 26827685112 72468345600 37274926845 2 101 = true) := ⟨by decide +kernel⟩
private def S219 : PLift (segQ (gBB 1) 2 26827685112 72468345600 37274926845 29 43 = true) := ⟨by decide +kernel⟩
private def S220 : PLift (segQ (gBB 1) 2 26827685112 72468345600 37274926845 5 33 = true) := ⟨by decide +kernel⟩
private lemma O221 : gBB 2 33 26827685112 72468345600 37274926845 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 26827685112 72468345600 37274926845 5 99995 33 S220.down (qloop_seg (gBB 1) 2 26827685112 72468345600 37274926845 29 99966 43 S219.down (qloop_seg (gBB 1) 2 26827685112 72468345600 37274926845 2 99964 101 S218.down T217.down)))

private def H222 : PLift ((gtest 2246591692800 1155522732195 || gBB 2 33 865409197 2246591692800 1155522732195) = true) := ⟨by decide +kernel⟩
private def H223 : PLift ((gtest 69644415456000 35821204698045 || gBB 2 33 27916425 69644415456000 35821204698045) = true) := ⟨by decide +kernel⟩
private def H224 : PLift ((gtest 2158976952115200 1110457345639395 || gBB 2 33 900529 2158976952115200 1110457345639395) = true) := ⟨by decide +kernel⟩
private def E225 : PLift (eloop (gBB 2) 3 31 25781405393392 72979200 38787645 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def H226 : PLift ((gtest 3065126400 1590293445 || gBB 2 43 628814765692 3065126400 1590293445) = true) := ⟨by decide +kernel⟩
private def H227 : PLift ((gtest 125743161600 65202031245 || gBB 2 43 15336945504 125743161600 65202031245) = true) := ⟨by decide +kernel⟩
private def H228 : PLift ((gtest 5155542604800 2673283281045 || gBB 2 43 374071841 5155542604800 2673283281045) = true) := ⟨by decide +kernel⟩
private def H229 : PLift ((gtest 211377319776000 109604614522845 || gBB 2 43 9123703 211377319776000 109604614522845) = true) := ⟨by decide +kernel⟩
private def H230 : PLift ((gtest 8666470183795200 4493789195436645 || gBB 2 43 222529 8666470183795200 4493789195436645) = true) := ⟨by decide +kernel⟩
private def E231 : PLift (eloop (gBB 2) 3 41 25781405393392 72979200 38787645 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def T232 : PLift (qloop (gBB 2) 3 99983 65 25781405393392 72979200 38787645 = true) := ⟨by decide +kernel⟩
private def S233 : PLift (segQ (gBB 2) 3 25781405393392 72979200 38787645 9 47 = true) := ⟨by decide +kernel⟩
private def S234 : PLift (segQ (gBB 2) 3 25781405393392 72979200 38787645 2 43 = true) := ⟨by decide +kernel⟩
private def S235 : PLift (segQ (gBB 2) 3 25781405393392 72979200 38787645 4 33 = true) := ⟨by decide +kernel⟩
private lemma O236 : gBB 3 31 25781405393392 72979200 38787645 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 25781405393392 72979200 38787645 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 25781405393392) (num := 72979200) (den := 38787645) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25781405393392) (num := 72979200) (den := 38787645) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 2335334400 1202416995) O216) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25781405393392) (num := 72979200) (den := 38787645) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 72468345600 37274926845) O221) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25781405393392) (num := 72979200) (den := 38787645) (n := 97) (pw := 29791) (s := 30784) H222.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25781405393392) (num := 72979200) (den := 38787645) (n := 96) (pw := 923521) (s := 954305) H223.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25781405393392) (num := 72979200) (den := 38787645) (n := 95) (pw := 28629151) (s := 29583456) H224.down E225.down)))))) (qloop_seg (gBB 2) 3 25781405393392 72979200 38787645 4 99995 33 S235.down (qloop_seg (gBB 2) 3 25781405393392 72979200 38787645 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 25781405393392) (num := 72979200) (den := 38787645) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 25781405393392) (num := 72979200) (den := 38787645) (n := 99) (pw := 41) (s := 42) H226.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 25781405393392) (num := 72979200) (den := 38787645) (n := 98) (pw := 1681) (s := 1723) H227.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 25781405393392) (num := 72979200) (den := 38787645) (n := 97) (pw := 68921) (s := 70644) H228.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 25781405393392) (num := 72979200) (den := 38787645) (n := 96) (pw := 2825761) (s := 2896405) H229.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 25781405393392) (num := 72979200) (den := 38787645) (n := 95) (pw := 115856201) (s := 118752606) H230.down E231.down)))))) (qloop_seg (gBB 2) 3 25781405393392 72979200 38787645 2 99992 43 S234.down (qloop_seg (gBB 2) 3 25781405393392 72979200 38787645 9 99983 47 S233.down T232.down)))))

private def C237 : PLift (caseOK 1 3 29 2 = true) := ⟨by decide +kernel⟩
private def T238 : PLift (qloop (gBB 1) 2 99963 107 988892079 1966351564800 1011232692795 = true) := ⟨by decide +kernel⟩
private def S239 : PLift (segQ (gBB 1) 2 988892079 1966351564800 1011232692795 18 71 = true) := ⟨by decide +kernel⟩
private def S240 : PLift (segQ (gBB 1) 2 988892079 1966351564800 1011232692795 19 33 = true) := ⟨by decide +kernel⟩
private lemma O241 : gBB 2 33 988892079 1966351564800 1011232692795 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 988892079 1966351564800 1011232692795 19 99981 33 S240.down (qloop_seg (gBB 1) 2 988892079 1966351564800 1011232692795 18 99963 71 S239.down T238.down))

private def H242 : PLift ((gtest 61018346995200 31348213476645 || gBB 2 33 31899744 61018346995200 31348213476645) = true) := ⟨by decide +kernel⟩
private def H243 : PLift ((gtest 1891630205337600 971794617775995 || gBB 2 33 1029024 1891630205337600 971794617775995) = true) := ⟨by decide +kernel⟩
private def H244 : PLift ((gtest 58640597813952000 30125633151055845 || gBB 2 33 33194 58640597813952000 30125633151055845) = true) := ⟨by decide +kernel⟩
private def E245 : PLift (eloop (gBB 2) 3 31 30655654451 61448486400 32620409445 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T246 : PLift (qloop (gBB 2) 3 99983 65 30655654451 61448486400 32620409445 = true) := ⟨by decide +kernel⟩
private def S247 : PLift (segQ (gBB 2) 3 30655654451 61448486400 32620409445 11 43 = true) := ⟨by decide +kernel⟩
private def S248 : PLift (segQ (gBB 2) 3 30655654451 61448486400 32620409445 5 33 = true) := ⟨by decide +kernel⟩
private lemma O249 : gBB 3 31 30655654451 61448486400 32620409445 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 30655654451 61448486400 32620409445 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 30655654451) (num := 61448486400) (den := 32620409445) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 30655654451) (num := 61448486400) (den := 32620409445) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 1966351564800 1011232692795) O241) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 30655654451) (num := 61448486400) (den := 32620409445) (n := 98) (pw := 961) (s := 993) H242.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 30655654451) (num := 61448486400) (den := 32620409445) (n := 97) (pw := 29791) (s := 30784) H243.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 30655654451) (num := 61448486400) (den := 32620409445) (n := 96) (pw := 923521) (s := 954305) H244.down E245.down))))) (qloop_seg (gBB 2) 3 30655654451 61448486400 32620409445 5 99994 33 S248.down (qloop_seg (gBB 2) 3 30655654451 61448486400 32620409445 11 99983 43 S247.down T246.down)))

private def T250 : PLift (qloop (gBB 2) 3 99983 65 1057091532 1782008538240 945991873905 = true) := ⟨by decide +kernel⟩
private def S251 : PLift (segQ (gBB 2) 3 1057091532 1782008538240 945991873905 12 41 = true) := ⟨by decide +kernel⟩
private def S252 : PLift (segQ (gBB 2) 3 1057091532 1782008538240 945991873905 5 31 = true) := ⟨by decide +kernel⟩
private lemma O253 : gBB 3 31 1057091532 1782008538240 945991873905 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1057091532 1782008538240 945991873905 5 99995 31 S252.down (qloop_seg (gBB 2) 3 1057091532 1782008538240 945991873905 12 99983 41 S251.down T250.down))

private def C254 : PLift (caseOK 1 3 29 5 = true) := ⟨by decide +kernel⟩
private def C255 : PLift (caseOK 1 3 29 6 = true) := ⟨by decide +kernel⟩
private def C256 : PLift (caseOK 1 3 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH257 : qsR 1 3 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 3 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O236)
    · exact C237.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O249)
    · exact (caseOK_of (q := 29) (e := 4) (by norm_num [PF]) O253)
    · exact C254.down
    · exact C255.down
    · exact C256.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 1 3 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T258 : PLift (qloop (gBB 2) 3 99986 61 24118088916399 77844480 41462655 = true) := ⟨by decide +kernel⟩
private def S259 : PLift (segQ (gBB 2) 3 24118088916399 77844480 41462655 9 43 = true) := ⟨by decide +kernel⟩
private def S260 : PLift (segQ (gBB 2) 3 24118088916399 77844480 41462655 1 41 = true) := ⟨by decide +kernel⟩
private def S261 : PLift (segQ (gBB 2) 3 24118088916399 77844480 41462655 4 33 = true) := ⟨by decide +kernel⟩
private lemma O262 : gBB 3 33 24118088916399 77844480 41462655 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 24118088916399 77844480 41462655 4 99996 33 S261.down (qloop_seg (gBB 2) 3 24118088916399 77844480 41462655 1 99995 41 S260.down (qloop_seg (gBB 2) 3 24118088916399 77844480 41462655 9 99986 43 S259.down T258.down)))

private def T263 : PLift (qloop (gBB 2) 3 99985 63 778002868270 2415611520 1285342305 = true) := ⟨by decide +kernel⟩
private def S264 : PLift (segQ (gBB 2) 3 778002868270 2415611520 1285342305 10 43 = true) := ⟨by decide +kernel⟩
private def S265 : PLift (segQ (gBB 2) 3 778002868270 2415611520 1285342305 1 41 = true) := ⟨by decide +kernel⟩
private def S266 : PLift (segQ (gBB 2) 3 778002868270 2415611520 1285342305 4 33 = true) := ⟨by decide +kernel⟩
private lemma O267 : gBB 3 33 778002868270 2415611520 1285342305 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 778002868270 2415611520 1285342305 4 99996 33 S266.down (qloop_seg (gBB 2) 3 778002868270 2415611520 1285342305 1 99995 41 S265.down (qloop_seg (gBB 2) 3 778002868270 2415611520 1285342305 10 99985 43 S264.down T263.down)))

private def C268 : PLift (caseOK 1 3 31 3 = true) := ⟨by decide +kernel⟩
private def C269 : PLift (caseOK 1 3 31 4 = true) := ⟨by decide +kernel⟩
private def C270 : PLift (caseOK 1 3 31 5 = true) := ⟨by decide +kernel⟩
private def C271 : PLift (caseOK 1 3 31 6 = true) := ⟨by decide +kernel⟩
private def C272 : PLift (caseOK 1 3 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH273 : qsR 1 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O262)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O267)
    · exact C268.down
    · exact C269.down
    · exact C270.down
    · exact C271.down
    · exact C272.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 1 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS274 : PLift (qsR 1 3 33 182 = true) := ⟨by decide +kernel⟩
private def QS275 : PLift (qsR 1 3 397 272 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 1 3 = true) := ⟨box_of XB211.down (qs_cut 456 (qs_split 29 1 455 QH257 (qs_split 31 1 454 QH273 (qs_split 33 182 272 QS274.down QS275.down))) (by decide +kernel))⟩

private def XB276 : PLift (baseB 1 4 = true) := ⟨by decide +kernel⟩
private def T277 : PLift (qloop (gBB 1) 2 99966 101 43771486236 44371676160 22845922905 = true) := ⟨by decide +kernel⟩
private def S278 : PLift (segQ (gBB 1) 2 43771486236 44371676160 22845922905 24 53 = true) := ⟨by decide +kernel⟩
private def S279 : PLift (segQ (gBB 1) 2 43771486236 44371676160 22845922905 10 33 = true) := ⟨by decide +kernel⟩
private lemma O280 : gBB 2 33 43771486236 44371676160 22845922905 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 43771486236 44371676160 22845922905 10 99990 33 S279.down (qloop_seg (gBB 1) 2 43771486236 44371676160 22845922905 24 99966 53 S278.down T277.down))

private def T281 : PLift (qloop (gBB 1) 2 99964 105 1411983426 1376908575840 708223610055 = true) := ⟨by decide +kernel⟩
private def S282 : PLift (segQ (gBB 1) 2 1411983426 1376908575840 708223610055 17 71 = true) := ⟨by decide +kernel⟩
private def S283 : PLift (segQ (gBB 1) 2 1411983426 1376908575840 708223610055 19 33 = true) := ⟨by decide +kernel⟩
private lemma O284 : gBB 2 33 1411983426 1376908575840 708223610055 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1411983426 1376908575840 708223610055 19 99981 33 S283.down (qloop_seg (gBB 1) 2 1411983426 1376908575840 708223610055 17 99964 71 S282.down T281.down))

private def H285 : PLift ((gtest 42685552465920 21954931911705 || gBB 2 33 45547852 42685552465920 21954931911705) = true) := ⟨by decide +kernel⟩
private def H286 : PLift ((gtest 1323253513058400 680602889262855 || gBB 2 33 1469285 1323253513058400 680602889262855) = true) := ⟨by decide +kernel⟩
private def H287 : PLift ((gtest 41020860291425280 21098689567148505 || gBB 2 33 47396 41020860291425280 21098689567148505) = true) := ⟨by decide +kernel⟩
private def E288 : PLift (eloop (gBB 2) 3 31 1356916073336 1386614880 736965255 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def T289 : PLift (qloop (gBB 2) 3 99983 65 1356916073336 1386614880 736965255 = true) := ⟨by decide +kernel⟩
private def S290 : PLift (segQ (gBB 2) 3 1356916073336 1386614880 736965255 11 43 = true) := ⟨by decide +kernel⟩
private def S291 : PLift (segQ (gBB 2) 3 1356916073336 1386614880 736965255 1 41 = true) := ⟨by decide +kernel⟩
private def S292 : PLift (segQ (gBB 2) 3 1356916073336 1386614880 736965255 4 33 = true) := ⟨by decide +kernel⟩
private lemma O293 : gBB 3 31 1356916073336 1386614880 736965255 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1356916073336 1386614880 736965255 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1356916073336) (num := 1386614880) (den := 736965255) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1356916073336) (num := 1386614880) (den := 736965255) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 44371676160 22845922905) O280) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1356916073336) (num := 1386614880) (den := 736965255) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 1376908575840 708223610055) O284) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1356916073336) (num := 1386614880) (den := 736965255) (n := 97) (pw := 29791) (s := 30784) H285.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1356916073336) (num := 1386614880) (den := 736965255) (n := 96) (pw := 923521) (s := 954305) H286.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1356916073336) (num := 1386614880) (den := 736965255) (n := 95) (pw := 28629151) (s := 29583456) H287.down E288.down)))))) (qloop_seg (gBB 2) 3 1356916073336 1386614880 736965255 4 99995 33 S292.down (qloop_seg (gBB 2) 3 1356916073336 1386614880 736965255 1 99994 41 S291.down (qloop_seg (gBB 2) 3 1356916073336 1386614880 736965255 11 99983 43 S290.down T289.down))))

private def C294 : PLift (caseOK 1 4 29 2 = true) := ⟨by decide +kernel⟩
private def T295 : PLift (qloop (gBB 2) 3 99983 65 1613455497 1167529728960 619787779455 = true) := ⟨by decide +kernel⟩
private def S296 : PLift (segQ (gBB 2) 3 1613455497 1167529728960 619787779455 14 37 = true) := ⟨by decide +kernel⟩
private def S297 : PLift (segQ (gBB 2) 3 1613455497 1167529728960 619787779455 3 31 = true) := ⟨by decide +kernel⟩
private lemma O298 : gBB 3 31 1613455497 1167529728960 619787779455 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1613455497 1167529728960 619787779455 3 99997 31 S297.down (qloop_seg (gBB 2) 3 1613455497 1167529728960 619787779455 14 99983 37 S296.down T295.down))

private def C299 : PLift (caseOK 1 4 29 4 = true) := ⟨by decide +kernel⟩
private def C300 : PLift (caseOK 1 4 29 5 = true) := ⟨by decide +kernel⟩
private def C301 : PLift (caseOK 1 4 29 6 = true) := ⟨by decide +kernel⟩
private def C302 : PLift (caseOK 1 4 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH303 : qsR 1 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O293)
    · exact C294.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O298)
    · exact C299.down
    · exact C300.down
    · exact C301.down
    · exact C302.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 1 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T304 : PLift (qloop (gBB 2) 3 99986 61 1269373100863 1479055872 787790445 = true) := ⟨by decide +kernel⟩
private def S305 : PLift (segQ (gBB 2) 3 1269373100863 1479055872 787790445 9 43 = true) := ⟨by decide +kernel⟩
private def S306 : PLift (segQ (gBB 2) 3 1269373100863 1479055872 787790445 1 41 = true) := ⟨by decide +kernel⟩
private def S307 : PLift (segQ (gBB 2) 3 1269373100863 1479055872 787790445 4 33 = true) := ⟨by decide +kernel⟩
private lemma O308 : gBB 3 33 1269373100863 1479055872 787790445 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1269373100863 1479055872 787790445 4 99996 33 S307.down (qloop_seg (gBB 2) 3 1269373100863 1479055872 787790445 1 99995 41 S306.down (qloop_seg (gBB 2) 3 1269373100863 1479055872 787790445 9 99986 43 S305.down T304.down)))

private def T309 : PLift (qloop (gBB 2) 3 99985 63 40947519382 45896952528 24421503795 = true) := ⟨by decide +kernel⟩
private def S310 : PLift (segQ (gBB 2) 3 40947519382 45896952528 24421503795 8 47 = true) := ⟨by decide +kernel⟩
private def S311 : PLift (segQ (gBB 2) 3 40947519382 45896952528 24421503795 7 33 = true) := ⟨by decide +kernel⟩
private lemma O312 : gBB 3 33 40947519382 45896952528 24421503795 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 40947519382 45896952528 24421503795 7 99993 33 S311.down (qloop_seg (gBB 2) 3 40947519382 45896952528 24421503795 8 99985 47 S310.down T309.down))

private def C313 : PLift (caseOK 1 4 31 3 = true) := ⟨by decide +kernel⟩
private def C314 : PLift (caseOK 1 4 31 4 = true) := ⟨by decide +kernel⟩
private def C315 : PLift (caseOK 1 4 31 5 = true) := ⟨by decide +kernel⟩
private def C316 : PLift (caseOK 1 4 31 6 = true) := ⟨by decide +kernel⟩
private def C317 : PLift (caseOK 1 4 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH318 : qsR 1 4 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 4 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O308)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O312)
    · exact C313.down
    · exact C314.down
    · exact C315.down
    · exact C316.down
    · exact C317.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 1 4 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS319 : PLift (qsR 1 4 33 244 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 1 4 = true) := ⟨box_of XB276.down (qs_cut 246 (qs_split 29 1 245 QH303 (qs_split 31 1 244 QH318 QS319.down)) (by decide +kernel))⟩

private def XB320 : PLift (baseB 1 5 = true) := ⟨by decide +kernel⟩
private def T321 : PLift (qloop (gBB 1) 2 99966 101 2303762433 843062169600 434072535195 = true) := ⟨by decide +kernel⟩
private def S322 : PLift (segQ (gBB 1) 2 2303762433 843062169600 434072535195 14 73 = true) := ⟨by decide +kernel⟩
private def S323 : PLift (segQ (gBB 1) 2 2303762433 843062169600 434072535195 20 33 = true) := ⟨by decide +kernel⟩
private lemma O324 : gBB 2 33 2303762433 843062169600 434072535195 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2303762433 843062169600 434072535195 20 99980 33 S323.down (qloop_seg (gBB 1) 2 2303762433 843062169600 434072535195 14 99966 73 S322.down T321.down))

private def H325 : PLift ((gtest 26161272950400 13456248591045 || gBB 2 33 74314917 26161272950400 13456248591045) = true) := ⟨by decide +kernel⟩
private def H326 : PLift ((gtest 811025807155200 417143706322395 || gBB 2 33 2397255 811025807155200 417143706322395) = true) := ⟨by decide +kernel⟩
private def H327 : PLift ((gtest 25141826367504000 12931454895994245 || gBB 2 33 77330 25141826367504000 12931454895994245) = true) := ⟨by decide +kernel⟩
private def E328 : PLift (eloop (gBB 2) 3 31 71416635438 26345692800 14002339845 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T329 : PLift (qloop (gBB 2) 3 99983 65 71416635438 26345692800 14002339845 = true) := ⟨by decide +kernel⟩
private def S330 : PLift (segQ (gBB 2) 3 71416635438 26345692800 14002339845 11 43 = true) := ⟨by decide +kernel⟩
private def S331 : PLift (segQ (gBB 2) 3 71416635438 26345692800 14002339845 5 33 = true) := ⟨by decide +kernel⟩
private lemma O332 : gBB 3 31 71416635438 26345692800 14002339845 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 71416635438 26345692800 14002339845 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 71416635438) (num := 26345692800) (den := 14002339845) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 71416635438) (num := 26345692800) (den := 14002339845) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 843062169600 434072535195) O324) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 71416635438) (num := 26345692800) (den := 14002339845) (n := 98) (pw := 961) (s := 993) H325.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 71416635438) (num := 26345692800) (den := 14002339845) (n := 97) (pw := 29791) (s := 30784) H326.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 71416635438) (num := 26345692800) (den := 14002339845) (n := 96) (pw := 923521) (s := 954305) H327.down E328.down))))) (qloop_seg (gBB 2) 3 71416635438 26345692800 14002339845 5 99994 33 S331.down (qloop_seg (gBB 2) 3 71416635438 26345692800 14002339845 11 99983 43 S330.down T329.down)))

private def C333 : PLift (caseOK 1 5 29 2 = true) := ⟨by decide +kernel⟩
private def C334 : PLift (caseOK 1 5 29 3 = true) := ⟨by decide +kernel⟩
private def C335 : PLift (caseOK 1 5 29 4 = true) := ⟨by decide +kernel⟩
private def C336 : PLift (caseOK 1 5 29 5 = true) := ⟨by decide +kernel⟩
private def C337 : PLift (caseOK 1 5 29 6 = true) := ⟨by decide +kernel⟩
private def C338 : PLift (caseOK 1 5 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH339 : qsR 1 5 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 5 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O332)
    · exact C333.down
    · exact C334.down
    · exact C335.down
    · exact C336.down
    · exact C337.down
    · exact C338.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 1 5 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T340 : PLift (qloop (gBB 2) 3 99986 61 66809110571 28102072320 14968018455 = true) := ⟨by decide +kernel⟩
private def S341 : PLift (segQ (gBB 2) 3 66809110571 28102072320 14968018455 9 43 = true) := ⟨by decide +kernel⟩
private def S342 : PLift (segQ (gBB 2) 3 66809110571 28102072320 14968018455 5 33 = true) := ⟨by decide +kernel⟩
private lemma O343 : gBB 3 33 66809110571 28102072320 14968018455 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 66809110571 28102072320 14968018455 5 99995 33 S342.down (qloop_seg (gBB 2) 3 66809110571 28102072320 14968018455 9 99986 43 S341.down T340.down))

private def C344 : PLift (caseOK 1 5 31 2 = true) := ⟨by decide +kernel⟩
private def C345 : PLift (caseOK 1 5 31 3 = true) := ⟨by decide +kernel⟩
private def C346 : PLift (caseOK 1 5 31 4 = true) := ⟨by decide +kernel⟩
private def C347 : PLift (caseOK 1 5 31 5 = true) := ⟨by decide +kernel⟩
private def C348 : PLift (caseOK 1 5 31 6 = true) := ⟨by decide +kernel⟩
private def C349 : PLift (caseOK 1 5 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH350 : qsR 1 5 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 5 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O343)
    · exact C344.down
    · exact C345.down
    · exact C346.down
    · exact C347.down
    · exact C348.down
    · exact C349.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 1 5 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS351 : PLift (qsR 1 5 33 127 = true) := ⟨by decide +kernel⟩
private def X4 : PLift (boxOK 1 5 = true) := ⟨box_of XB320.down (qs_cut 129 (qs_split 29 1 128 QH339 (qs_split 31 1 127 QH350 QS351.down)) (by decide +kernel))⟩

private def XB352 : PLift (baseB 1 6 = true) := ⟨by decide +kernel⟩
private def H353 : PLift ((gtest 16018181544960 8247378168705 || gBB 2 33 121250654 16018181544960 8247378168705) = true) := ⟨by decide +kernel⟩
private def H354 : PLift ((gtest 497064196067040 255668723229855 || gBB 2 33 3911311 497064196067040 255668723229855) = true) := ⟨by decide +kernel⟩
private def H355 : PLift ((gtest 15409490646251520 7925730420125505 || gBB 2 33 126171 15409490646251520 7925730420125505) = true) := ⟨by decide +kernel⟩
private def E356 : PLift (eloop (gBB 2) 3 31 3758770286 500568173280 266044457055 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T357 : PLift (qloop (gBB 2) 3 99983 65 3758770286 500568173280 266044457055 = true) := ⟨by decide +kernel⟩
private def S358 : PLift (segQ (gBB 2) 3 3758770286 500568173280 266044457055 16 33 = true) := ⟨by decide +kernel⟩
private lemma O359 : gBB 3 31 3758770286 500568173280 266044457055 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 3758770286 500568173280 266044457055 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 3758770286) (num := 500568173280) (den := 266044457055) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3758770286) (num := 500568173280) (den := 266044457055) (n := 99) (pw := 31) (s := 32) H353.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3758770286) (num := 500568173280) (den := 266044457055) (n := 98) (pw := 961) (s := 993) H354.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3758770286) (num := 500568173280) (den := 266044457055) (n := 97) (pw := 29791) (s := 30784) H355.down E356.down)))) (qloop_seg (gBB 2) 3 3758770286 500568173280 266044457055 16 99983 33 S358.down T357.down))

private def C360 : PLift (caseOK 1 6 29 2 = true) := ⟨by decide +kernel⟩
private def C361 : PLift (caseOK 1 6 29 3 = true) := ⟨by decide +kernel⟩
private def C362 : PLift (caseOK 1 6 29 4 = true) := ⟨by decide +kernel⟩
private def C363 : PLift (caseOK 1 6 29 5 = true) := ⟨by decide +kernel⟩
private def C364 : PLift (caseOK 1 6 29 6 = true) := ⟨by decide +kernel⟩
private def C365 : PLift (caseOK 1 6 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH366 : qsR 1 6 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 1 6 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O359)
    · exact C360.down
    · exact C361.down
    · exact C362.down
    · exact C363.down
    · exact C364.down
    · exact C365.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 1 6 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS367 : PLift (qsR 1 6 31 35 = true) := ⟨by decide +kernel⟩
private def QS368 : PLift (qsR 1 6 101 29 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 1 6 = true) := ⟨box_of XB352.down (qs_cut 65 (qs_split 29 1 64 QH366 (qs_split 31 35 29 QS367.down QS368.down)) (by decide +kernel))⟩

private def X6 : PLift (boxOK 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def XB369 : PLift (baseB 2 1 = true) := ⟨by decide +kernel⟩
private def T370 : PLift (qloop (gBB 1) 2 99960 113 23094509545942 84326400 43300335 = true) := ⟨by decide +kernel⟩
private def S371 : PLift (segQ (gBB 1) 2 23094509545942 84326400 43300335 23 67 = true) := ⟨by decide +kernel⟩
private def S372 : PLift (segQ (gBB 1) 2 23094509545942 84326400 43300335 10 47 = true) := ⟨by decide +kernel⟩
private def S373 : PLift (segQ (gBB 1) 2 23094509545942 84326400 43300335 2 43 = true) := ⟨by decide +kernel⟩
private def S374 : PLift (segQ (gBB 1) 2 23094509545942 84326400 43300335 5 33 = true) := ⟨by decide +kernel⟩
private lemma O375 : gBB 2 33 23094509545942 84326400 43300335 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 23094509545942 84326400 43300335 5 99995 33 S374.down (qloop_seg (gBB 1) 2 23094509545942 84326400 43300335 2 99993 43 S373.down (qloop_seg (gBB 1) 2 23094509545942 84326400 43300335 10 99983 47 S372.down (qloop_seg (gBB 1) 2 23094509545942 84326400 43300335 23 99960 67 S371.down T370.down))))

private def T376 : PLift (qloop (gBB 1) 2 99958 117 744984178901 2616753600 1342310385 = true) := ⟨by decide +kernel⟩
private def S377 : PLift (segQ (gBB 1) 2 744984178901 2616753600 1342310385 23 71 = true) := ⟨by decide +kernel⟩
private def S378 : PLift (segQ (gBB 1) 2 744984178901 2616753600 1342310385 12 47 = true) := ⟨by decide +kernel⟩
private def S379 : PLift (segQ (gBB 1) 2 744984178901 2616753600 1342310385 2 43 = true) := ⟨by decide +kernel⟩
private def S380 : PLift (segQ (gBB 1) 2 744984178901 2616753600 1342310385 5 33 = true) := ⟨by decide +kernel⟩
private lemma O381 : gBB 2 33 744984178901 2616753600 1342310385 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 744984178901 2616753600 1342310385 5 99995 33 S380.down (qloop_seg (gBB 1) 2 744984178901 2616753600 1342310385 2 99993 43 S379.down (qloop_seg (gBB 1) 2 744984178901 2616753600 1342310385 12 99981 47 S378.down (qloop_seg (gBB 1) 2 744984178901 2616753600 1342310385 23 99958 71 S377.down T376.down))))

private def H382 : PLift ((gtest 81121996800 41611621935 || gBB 2 33 24031747706 81121996800 41611621935) = true) := ⟨by decide +kernel⟩
private def T383 : PLift (qloop (gBB 1) 2 99958 117 775217667 2514784536000 1289960279985 = true) := ⟨by decide +kernel⟩
private def S384 : PLift (segQ (gBB 1) 2 775217667 2514784536000 1289960279985 32 53 = true) := ⟨by decide +kernel⟩
private def S385 : PLift (segQ (gBB 1) 2 775217667 2514784536000 1289960279985 10 33 = true) := ⟨by decide +kernel⟩
private lemma O386 : gBB 2 33 775217667 2514784536000 1289960279985 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 775217667 2514784536000 1289960279985 10 99990 33 S385.down (qloop_seg (gBB 1) 2 775217667 2514784536000 1289960279985 32 99958 53 S384.down T383.down))

private def H387 : PLift ((gtest 77958323251200 39988768679535 || gBB 2 33 25007021 77958323251200 39988768679535) = true) := ⟨by decide +kernel⟩
private def H388 : PLift ((gtest 2416708023422400 1239651829065585 || gBB 2 33 806678 2416708023422400 1239651829065585) = true) := ⟨by decide +kernel⟩
private def E389 : PLift (eloop (gBB 2) 3 31 715929795924211 2635200 1396785 94 27512614111 28429701248 = true) := ⟨by decide +kernel⟩
private def H390 : PLift ((gtest 100137600 51681045 || gBB 2 39 19349453943897 100137600 51681045) = true) := ⟨by decide +kernel⟩
private def T391 : PLift (qloop (gBB 1) 2 99971 97 522958214699 3707726400 1912198665 = true) := ⟨by decide +kernel⟩
private def S392 : PLift (segQ (gBB 1) 2 522958214699 3707726400 1912198665 9 79 = true) := ⟨by decide +kernel⟩
private def S393 : PLift (segQ (gBB 1) 2 522958214699 3707726400 1912198665 20 39 = true) := ⟨by decide +kernel⟩
private lemma O394 : gBB 2 39 522958214699 3707726400 1912198665 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 522958214699 3707726400 1912198665 20 99980 39 S393.down (qloop_seg (gBB 1) 2 522958214699 3707726400 1912198665 9 99971 79 S392.down T391.down))

private def H395 : PLift ((gtest 137188512000 70751350605 || gBB 2 39 14134005802 137188512000 70751350605) = true) := ⟨by decide +kernel⟩
private def H396 : PLift ((gtest 5075977579200 2617799972385 || gBB 2 39 382000156 5075977579200 2617799972385) = true) := ⟨by decide +kernel⟩
private def H397 : PLift ((gtest 187811173065600 96858598978245 || gBB 2 39 10324328 187811173065600 96858598978245) = true) := ⟨by decide +kernel⟩
private def H398 : PLift ((gtest 6949013406062400 3583768162195065 || gBB 2 39 279035 6949013406062400 3583768162195065) = true) := ⟨by decide +kernel⟩
private def E399 : PLift (eloop (gBB 2) 3 37 715929795924211 2635200 1396785 94 94931877133 97568873720 = true) := ⟨by decide +kernel⟩
private def H400 : PLift ((gtest 110678400 57268185 || gBB 2 43 17461702339614 110678400 57268185) = true) := ⟨by decide +kernel⟩
private def H401 : PLift ((gtest 4540449600 2347995585 || gBB 2 43 425895179014 4540449600 2347995585) = true) := ⟨by decide +kernel⟩
private def H402 : PLift ((gtest 186161068800 96267818985 || gBB 2 43 10387687293 186161068800 96267818985) = true) := ⟨by decide +kernel⟩
private def H403 : PLift ((gtest 7632606456000 3946980578385 || gBB 2 43 253358226 7632606456000 3946980578385) = true) := ⟨by decide +kernel⟩
private def H404 : PLift ((gtest 312936867331200 161826203713785 || gBB 2 43 6179468 312936867331200 161826203713785) = true) := ⟨by decide +kernel⟩
private def H405 : PLift ((gtest 12830411563214400 6634874352265185 || gBB 2 43 150718 12830411563214400 6634874352265185) = true) := ⟨by decide +kernel⟩
private def E406 : PLift (eloop (gBB 2) 3 41 715929795924211 2635200 1396785 94 194754273881 199623130728 = true) := ⟨by decide +kernel⟩
private def H407 : PLift ((gtest 115948800 60061755 || gBB 2 45 16649530137772 115948800 60061755) = true) := ⟨by decide +kernel⟩
private def H408 : PLift ((gtest 4988433600 2582655465 || gBB 2 45 387198375297 4988433600 2582655465) = true) := ⟨by decide +kernel⟩
private def H409 : PLift ((gtest 214505280000 111054184995 || gBB 2 45 9004613379 214505280000 111054184995) = true) := ⟨by decide +kernel⟩
private def H410 : PLift ((gtest 9223729675200 4775329954785 || gBB 2 45 209409613 9223729675200 4775329954785) = true) := ⟨by decide +kernel⟩
private def H411 : PLift ((gtest 396620378668800 205339188055755 || gBB 2 45 4869991 396620378668800 205339188055755) = true) := ⟨by decide +kernel⟩
private def H412 : PLift ((gtest 17054676285393600 8829585086397465 || gBB 2 45 113255 17054676285393600 8829585086397465) = true) := ⟨by decide +kernel⟩
private def E413 : PLift (eloop (gBB 2) 3 43 715929795924211 2635200 1396785 94 271818611107 278290482800 = true) := ⟨by decide +kernel⟩
private def T414 : PLift (qloop (gBB 2) 3 99982 67 715929795924211 2635200 1396785 = true) := ⟨by decide +kernel⟩
private def S415 : PLift (segQ (gBB 2) 3 715929795924211 2635200 1396785 7 53 = true) := ⟨by decide +kernel⟩
private def S416 : PLift (segQ (gBB 2) 3 715929795924211 2635200 1396785 4 45 = true) := ⟨by decide +kernel⟩
private def S417 : PLift (segQ (gBB 2) 3 715929795924211 2635200 1396785 1 39 = true) := ⟨by decide +kernel⟩
private def S418 : PLift (segQ (gBB 2) 3 715929795924211 2635200 1396785 2 33 = true) := ⟨by decide +kernel⟩
private lemma O419 : gBB 3 31 715929795924211 2635200 1396785 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 715929795924211 2635200 1396785 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 715929795924211) (num := 2635200) (den := 1396785) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 84326400 43300335) O375) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 2616753600 1342310385) O381) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 97) (pw := 29791) (s := 30784) H382.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 96) (pw := 923521) (s := 954305) (rec_ok (a := gtest 2514784536000 1289960279985) O386) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 95) (pw := 28629151) (s := 29583456) H387.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 94) (pw := 887503681) (s := 917087137) H388.down E389.down))))))) (qloop_seg (gBB 2) 3 715929795924211 2635200 1396785 2 99997 33 S418.down (qloop_seg (gBB 2) 3 715929795924211 2635200 1396785 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 715929795924211) (num := 2635200) (den := 1396785) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 99) (pw := 37) (s := 38) H390.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 98) (pw := 1369) (s := 1407) (rec_ok (a := gtest 3707726400 1912198665) O394) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 97) (pw := 50653) (s := 52060) H395.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 96) (pw := 1874161) (s := 1926221) H396.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 95) (pw := 69343957) (s := 71270178) H397.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 94) (pw := 2565726409) (s := 2636996587) H398.down E399.down))))))) (qloop_seg (gBB 2) 3 715929795924211 2635200 1396785 1 99995 39 S417.down (qloop_seg (gBB 2) 3 715929795924211 2635200 1396785 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 715929795924211) (num := 2635200) (den := 1396785) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 99) (pw := 41) (s := 42) H400.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 98) (pw := 1681) (s := 1723) H401.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 97) (pw := 68921) (s := 70644) H402.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 96) (pw := 2825761) (s := 2896405) H403.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 95) (pw := 115856201) (s := 118752606) H404.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 94) (pw := 4750104241) (s := 4868856847) H405.down E406.down))))))) (qloop_seg (gBB 2) 3 715929795924211 2635200 1396785 1 99993 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 715929795924211) (num := 2635200) (den := 1396785) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 99) (pw := 43) (s := 44) H407.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 98) (pw := 1849) (s := 1893) H408.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 97) (pw := 79507) (s := 81400) H409.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 96) (pw := 3418801) (s := 3500201) H410.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 95) (pw := 147008443) (s := 150508644) H411.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 715929795924211) (num := 2635200) (den := 1396785) (n := 94) (pw := 6321363049) (s := 6471871693) H412.down E413.down))))))) (qloop_seg (gBB 2) 3 715929795924211 2635200 1396785 4 99989 45 S416.down (qloop_seg (gBB 2) 3 715929795924211 2635200 1396785 7 99982 53 S415.down T414.down))))))))

private def C420 : PLift (caseOK 2 1 29 2 = true) := ⟨by decide +kernel⟩
private def T421 : PLift (qloop (gBB 1) 2 99958 117 27460772349 71002828800 36415581735 = true) := ⟨by decide +kernel⟩
private def S422 : PLift (segQ (gBB 1) 2 27460772349 71002828800 36415581735 32 53 = true) := ⟨by decide +kernel⟩
private def S423 : PLift (segQ (gBB 1) 2 27460772349 71002828800 36415581735 5 43 = true) := ⟨by decide +kernel⟩
private def S424 : PLift (segQ (gBB 1) 2 27460772349 71002828800 36415581735 5 33 = true) := ⟨by decide +kernel⟩
private lemma O425 : gBB 2 33 27460772349 71002828800 36415581735 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 27460772349 71002828800 36415581735 5 99995 33 S424.down (qloop_seg (gBB 1) 2 27460772349 71002828800 36415581735 5 99990 43 S423.down (qloop_seg (gBB 1) 2 27460772349 71002828800 36415581735 32 99958 53 S422.down T421.down)))

private def T426 : PLift (qloop (gBB 1) 2 99955 123 885831366 2203306531200 1128883033785 = true) := ⟨by decide +kernel⟩
private def S427 : PLift (segQ (gBB 1) 2 885831366 2203306531200 1128883033785 32 59 = true) := ⟨by decide +kernel⟩
private def S428 : PLift (segQ (gBB 1) 2 885831366 2203306531200 1128883033785 8 43 = true) := ⟨by decide +kernel⟩
private def S429 : PLift (segQ (gBB 1) 2 885831366 2203306531200 1128883033785 5 33 = true) := ⟨by decide +kernel⟩
private lemma O430 : gBB 2 33 885831366 2203306531200 1128883033785 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 885831366 2203306531200 1128883033785 5 99995 33 S429.down (qloop_seg (gBB 1) 2 885831366 2203306531200 1128883033785 8 99987 43 S428.down (qloop_seg (gBB 1) 2 885831366 2203306531200 1128883033785 32 99955 59 S427.down T426.down)))

private def H431 : PLift ((gtest 68304721305600 34995374047335 || gBB 2 33 28575205 68304721305600 34995374047335) = true) := ⟨by decide +kernel⟩
private def H432 : PLift ((gtest 2117448579312000 1084856595467385 || gBB 2 33 921780 2117448579312000 1084856595467385) = true) := ⟨by decide +kernel⟩
private def E433 : PLift (eloop (gBB 2) 3 31 851283942834 2218838400 1174696185 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T434 : PLift (qloop (gBB 2) 3 99981 69 851283942834 2218838400 1174696185 = true) := ⟨by decide +kernel⟩
private def S435 : PLift (segQ (gBB 2) 3 851283942834 2218838400 1174696185 11 47 = true) := ⟨by decide +kernel⟩
private def S436 : PLift (segQ (gBB 2) 3 851283942834 2218838400 1174696185 2 43 = true) := ⟨by decide +kernel⟩
private def S437 : PLift (segQ (gBB 2) 3 851283942834 2218838400 1174696185 1 41 = true) := ⟨by decide +kernel⟩
private def S438 : PLift (segQ (gBB 2) 3 851283942834 2218838400 1174696185 4 33 = true) := ⟨by decide +kernel⟩
private lemma O439 : gBB 3 31 851283942834 2218838400 1174696185 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 851283942834 2218838400 1174696185 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 851283942834) (num := 2218838400) (den := 1174696185) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 851283942834) (num := 2218838400) (den := 1174696185) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 71002828800 36415581735) O425) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 851283942834) (num := 2218838400) (den := 1174696185) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 2203306531200 1128883033785) O430) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 851283942834) (num := 2218838400) (den := 1174696185) (n := 97) (pw := 29791) (s := 30784) H431.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 851283942834) (num := 2218838400) (den := 1174696185) (n := 96) (pw := 923521) (s := 954305) H432.down E433.down))))) (qloop_seg (gBB 2) 3 851283942834 2218838400 1174696185 4 99995 33 S438.down (qloop_seg (gBB 2) 3 851283942834 2218838400 1174696185 1 99994 41 S437.down (qloop_seg (gBB 2) 3 851283942834 2218838400 1174696185 2 99992 43 S436.down (qloop_seg (gBB 2) 3 851283942834 2218838400 1174696185 11 99981 47 S435.down T434.down)))))

private def T440 : PLift (qloop (gBB 1) 2 99958 117 946923184 2059084846080 1056051870315 = true) := ⟨by decide +kernel⟩
private def S441 : PLift (segQ (gBB 1) 2 946923184 2059084846080 1056051870315 35 47 = true) := ⟨by decide +kernel⟩
private def S442 : PLift (segQ (gBB 1) 2 946923184 2059084846080 1056051870315 7 33 = true) := ⟨by decide +kernel⟩
private lemma O443 : gBB 2 33 946923184 2059084846080 1056051870315 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 946923184 2059084846080 1056051870315 7 99993 33 S442.down (qloop_seg (gBB 1) 2 946923184 2059084846080 1056051870315 35 99958 47 S441.down T440.down))

private def H444 : PLift ((gtest 63895976629920 32737607979765 || gBB 2 33 30545909 63895976629920 32737607979765) = true) := ⟨by decide +kernel⟩
private def H445 : PLift ((gtest 1980839621928960 1014865847372715 || gBB 2 33 985351 1980839621928960 1014865847372715) = true) := ⟨by decide +kernel⟩
private def H446 : PLift ((gtest 61406092626199200 31460841268554165 || gBB 2 33 31785 61406092626199200 31460841268554165) = true) := ⟨by decide +kernel⟩
private def E447 : PLift (eloop (gBB 2) 3 31 29354618718 64346401440 34066189365 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T448 : PLift (qloop (gBB 2) 3 99981 69 29354618718 64346401440 34066189365 = true) := ⟨by decide +kernel⟩
private def S449 : PLift (segQ (gBB 2) 3 29354618718 64346401440 34066189365 13 43 = true) := ⟨by decide +kernel⟩
private def S450 : PLift (segQ (gBB 2) 3 29354618718 64346401440 34066189365 5 33 = true) := ⟨by decide +kernel⟩
private lemma O451 : gBB 3 31 29354618718 64346401440 34066189365 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 29354618718 64346401440 34066189365 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 29354618718) (num := 64346401440) (den := 34066189365) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 29354618718) (num := 64346401440) (den := 34066189365) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 2059084846080 1056051870315) O443) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 29354618718) (num := 64346401440) (den := 34066189365) (n := 98) (pw := 961) (s := 993) H444.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 29354618718) (num := 64346401440) (den := 34066189365) (n := 97) (pw := 29791) (s := 30784) H445.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 29354618718) (num := 64346401440) (den := 34066189365) (n := 96) (pw := 923521) (s := 954305) H446.down E447.down))))) (qloop_seg (gBB 2) 3 29354618718 64346401440 34066189365 5 99994 33 S450.down (qloop_seg (gBB 2) 3 29354618718 64346401440 34066189365 13 99981 43 S449.down T448.down)))

private def C452 : PLift (caseOK 2 1 29 5 = true) := ⟨by decide +kernel⟩
private def C453 : PLift (caseOK 2 1 29 6 = true) := ⟨by decide +kernel⟩
private def C454 : PLift (caseOK 2 1 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH455 : qsR 2 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O419)
    · exact C420.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O439)
    · exact (caseOK_of (q := 29) (e := 4) (by norm_num [PF]) O451)
    · exact C452.down
    · exact C453.down
    · exact C454.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 2 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H456 : PLift ((gtest 106813440 55245255 || gBB 2 39 18101102076549 106813440 55245255) = true) := ⟨by decide +kernel⟩
private def H457 : PLift ((gtest 3954908160 2044074435 || gBB 2 39 489218975041 3954908160 2044074435) = true) := ⟨by decide +kernel⟩
private def H458 : PLift ((gtest 146334412800 75630754095 || gBB 2 39 13222134460 146334412800 75630754095) = true) := ⟨by decide +kernel⟩
private def H459 : PLift ((gtest 5414376084480 2798337901515 || gBB 2 39 357354985 5414376084480 2798337901515) = true) := ⟨by decide +kernel⟩
private def H460 : PLift ((gtest 200331917936640 103538502356055 || gBB 2 39 9658242 200331917936640 103538502356055) = true) := ⟨by decide +kernel⟩
private def H461 : PLift ((gtest 7412280966466560 3830924587174035 || gBB 2 39 261033 7412280966466560 3830924587174035) = true) := ⟨by decide +kernel⟩
private def E462 : PLift (eloop (gBB 2) 3 37 669740776832327 2810880 1493115 94 94931877133 97568873720 = true) := ⟨by decide +kernel⟩
private def H463 : PLift ((gtest 118056960 61217715 || gBB 2 43 16335140898349 118056960 61217715) = true) := ⟨by decide +kernel⟩
private def H464 : PLift ((gtest 4843146240 2509926315 || gBB 2 43 398418070691 4843146240 2509926315) = true) := ⟨by decide +kernel⟩
private def H465 : PLift ((gtest 198571806720 102906978915 || gBB 2 43 9717513919 198571806720 102906978915) = true) := ⟨by decide +kernel⟩
private def H466 : PLift ((gtest 8141446886400 4219186135515 || gBB 2 43 237012534 8141446886400 4219186135515) = true) := ⟨by decide +kernel⟩
private def H467 : PLift ((gtest 333799325153280 172986631556115 || gBB 2 43 5780793 333799325153280 172986631556115) = true) := ⟨by decide +kernel⟩
private def H468 : PLift ((gtest 13685772334095360 7092451893800715 || gBB 2 43 140994 13685772334095360 7092451893800715) = true) := ⟨by decide +kernel⟩
private def E469 : PLift (eloop (gBB 2) 3 41 669740776832327 2810880 1493115 94 194754273881 199623130728 = true) := ⟨by decide +kernel⟩
private def H470 : PLift ((gtest 123678720 64203945 || gBB 2 45 15575366903077 123678720 64203945) = true) := ⟨by decide +kernel⟩
private def H471 : PLift ((gtest 5320995840 2760769635 || gBB 2 45 362217834955 5320995840 2760769635) = true) := ⟨by decide +kernel⟩
private def H472 : PLift ((gtest 228805632000 118713094305 || gBB 2 45 8423670580 228805632000 118713094305) = true) := ⟨by decide +kernel⟩
private def H473 : PLift ((gtest 9838644986880 5104663055115 || gBB 2 45 195899315 9838644986880 5104663055115) = true) := ⟨by decide +kernel⟩
private def H474 : PLift ((gtest 423061737246720 219500511369945 || gBB 2 45 4555798 423061737246720 219500511369945) = true) := ⟨by decide +kernel⟩
private def H475 : PLift ((gtest 18191654704419840 9438521988907635 || gBB 2 45 105948 18191654704419840 9438521988907635) = true) := ⟨by decide +kernel⟩
private def E476 : PLift (eloop (gBB 2) 3 43 669740776832327 2810880 1493115 94 271818611107 278290482800 = true) := ⟨by decide +kernel⟩
private def T477 : PLift (qloop (gBB 2) 3 99984 65 669740776832327 2810880 1493115 = true) := ⟨by decide +kernel⟩
private def S478 : PLift (segQ (gBB 2) 3 669740776832327 2810880 1493115 10 45 = true) := ⟨by decide +kernel⟩
private def S479 : PLift (segQ (gBB 2) 3 669740776832327 2810880 1493115 1 39 = true) := ⟨by decide +kernel⟩
private def S480 : PLift (segQ (gBB 2) 3 669740776832327 2810880 1493115 2 33 = true) := ⟨by decide +kernel⟩
private lemma O481 : gBB 3 33 669740776832327 2810880 1493115 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 669740776832327 2810880 1493115 2 99998 33 S480.down (qloop_seg (gBB 2) 3 669740776832327 2810880 1493115 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 669740776832327) (num := 2810880) (den := 1493115) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 99) (pw := 37) (s := 38) H456.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 98) (pw := 1369) (s := 1407) H457.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 97) (pw := 50653) (s := 52060) H458.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 96) (pw := 1874161) (s := 1926221) H459.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 95) (pw := 69343957) (s := 71270178) H460.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 94) (pw := 2565726409) (s := 2636996587) H461.down E462.down))))))) (qloop_seg (gBB 2) 3 669740776832327 2810880 1493115 1 99996 39 S479.down (qloop_seg (gBB 2) 3 669740776832327 2810880 1493115 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 669740776832327) (num := 2810880) (den := 1493115) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 99) (pw := 41) (s := 42) H463.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 98) (pw := 1681) (s := 1723) H464.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 97) (pw := 68921) (s := 70644) H465.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 96) (pw := 2825761) (s := 2896405) H466.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 95) (pw := 115856201) (s := 118752606) H467.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 94) (pw := 4750104241) (s := 4868856847) H468.down E469.down))))))) (qloop_seg (gBB 2) 3 669740776832327 2810880 1493115 1 99994 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 669740776832327) (num := 2810880) (den := 1493115) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 99) (pw := 43) (s := 44) H470.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 98) (pw := 1849) (s := 1893) H471.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 97) (pw := 79507) (s := 81400) H472.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 96) (pw := 3418801) (s := 3500201) H473.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 95) (pw := 147008443) (s := 150508644) H474.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 669740776832327) (num := 2810880) (den := 1493115) (n := 94) (pw := 6321363049) (s := 6471871693) H475.down E476.down))))))) (qloop_seg (gBB 2) 3 669740776832327 2810880 1493115 10 99984 45 S478.down T477.down))))))

private def H482 : PLift ((gtest 3663455040 1897749165 || gBB 2 43 526940028979 3663455040 1897749165) = true) := ⟨by decide +kernel⟩
private def H483 : PLift ((gtest 150288881760 77807715765 || gBB 2 43 12852195828 150288881760 77807715765) = true) := ⟨by decide +kernel⟩
private def H484 : PLift ((gtest 6161931377280 3190116346365 || gBB 2 43 313468190 6161931377280 3190116346365) = true) := ⟨by decide +kernel⟩
private def H485 : PLift ((gtest 252639273693600 130794770200965 || gBB 2 43 7645565 252639273693600 130794770200965) = true) := ⟨by decide +kernel⟩
private def H486 : PLift ((gtest 10358210308662720 5362585578239565 || gBB 2 43 186477 10358210308662720 5362585578239565) = true) := ⟨by decide +kernel⟩
private def E487 : PLift (eloop (gBB 2) 3 41 21604541188139 87225120 46286565 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def T488 : PLift (qloop (gBB 2) 3 99984 65 21604541188139 87225120 46286565 = true) := ⟨by decide +kernel⟩
private def S489 : PLift (segQ (gBB 2) 3 21604541188139 87225120 46286565 9 47 = true) := ⟨by decide +kernel⟩
private def S490 : PLift (segQ (gBB 2) 3 21604541188139 87225120 46286565 2 43 = true) := ⟨by decide +kernel⟩
private def S491 : PLift (segQ (gBB 2) 3 21604541188139 87225120 46286565 4 33 = true) := ⟨by decide +kernel⟩
private lemma O492 : gBB 3 33 21604541188139 87225120 46286565 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 21604541188139 87225120 46286565 4 99996 33 S491.down (qloop_seg (gBB 2) 3 21604541188139 87225120 46286565 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 21604541188139) (num := 87225120) (den := 46286565) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 21604541188139) (num := 87225120) (den := 46286565) (n := 99) (pw := 41) (s := 42) H482.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 21604541188139) (num := 87225120) (den := 46286565) (n := 98) (pw := 1681) (s := 1723) H483.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 21604541188139) (num := 87225120) (den := 46286565) (n := 97) (pw := 68921) (s := 70644) H484.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 21604541188139) (num := 87225120) (den := 46286565) (n := 96) (pw := 2825761) (s := 2896405) H485.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 21604541188139) (num := 87225120) (den := 46286565) (n := 95) (pw := 115856201) (s := 118752606) H486.down E487.down)))))) (qloop_seg (gBB 2) 3 21604541188139 87225120 46286565 2 99993 43 S490.down (qloop_seg (gBB 2) 3 21604541188139 87225120 46286565 9 99984 47 S489.down T488.down))))

private def C493 : PLift (caseOK 2 1 31 3 = true) := ⟨by decide +kernel⟩
private def T494 : PLift (qloop (gBB 2) 3 99984 65 22481312370 83826151200 44481388965 = true) := ⟨by decide +kernel⟩
private def S495 : PLift (segQ (gBB 2) 3 22481312370 83826151200 44481388965 9 47 = true) := ⟨by decide +kernel⟩
private def S496 : PLift (segQ (gBB 2) 3 22481312370 83826151200 44481388965 7 33 = true) := ⟨by decide +kernel⟩
private lemma O497 : gBB 3 33 22481312370 83826151200 44481388965 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 22481312370 83826151200 44481388965 7 99993 33 S496.down (qloop_seg (gBB 2) 3 22481312370 83826151200 44481388965 9 99984 47 S495.down T494.down))

private def C498 : PLift (caseOK 2 1 31 5 = true) := ⟨by decide +kernel⟩
private def C499 : PLift (caseOK 2 1 31 6 = true) := ⟨by decide +kernel⟩
private def C500 : PLift (caseOK 2 1 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH501 : qsR 2 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O481)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O492)
    · exact C493.down
    · exact (caseOK_of (q := 31) (e := 4) (by norm_num [PF]) O497)
    · exact C498.down
    · exact C499.down
    · exact C500.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 2 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS502 : PLift (qsR 2 1 33 4 = true) := ⟨by decide +kernel⟩
private def C503 : PLift (caseOK 2 1 41 1 = true) := ⟨by decide +kernel⟩
private def C504 : PLift (caseOK 2 1 41 2 = true) := ⟨by decide +kernel⟩
private def C505 : PLift (caseOK 2 1 41 3 = true) := ⟨by decide +kernel⟩
private def C506 : PLift (caseOK 2 1 41 4 = true) := ⟨by decide +kernel⟩
private def C507 : PLift (caseOK 2 1 41 5 = true) := ⟨by decide +kernel⟩
private def C508 : PLift (caseOK 2 1 41 6 = true) := ⟨by decide +kernel⟩
private def C509 : PLift (caseOK 2 1 41 7 = true) := ⟨by decide +kernel⟩
private lemma QH510 : qsR 2 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C503.down
    · exact C504.down
    · exact C505.down
    · exact C506.down
    · exact C507.down
    · exact C508.down
    · exact C509.down
  show (smallDiv 41 || (List.range' 1 7).all (fun e => caseOK 2 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS511 : PLift (qsR 2 1 43 355 = true) := ⟨by decide +kernel⟩
private def QS512 : PLift (qsR 2 1 753 500 = true) := ⟨by decide +kernel⟩
private def QS513 : PLift (qsR 2 1 1753 39 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 2 1 = true) := ⟨box_of XB369.down (qs_cut 901 (qs_split 29 1 900 QH455 (qs_split 31 1 899 QH501 (qs_split 33 4 895 QS502.down (qs_split 41 1 894 QH510 (qs_split 43 355 539 QS511.down (qs_split 753 500 39 QS512.down QS513.down)))))) (by decide +kernel))⟩

private def XB514 : PLift (baseB 2 2 = true) := ⟨by decide +kernel⟩
private def H515 : PLift ((gtest 70682388480 35376373695 || gBB 1 45 28267453544 70682388480 35376373695) = true) := ⟨by decide +kernel⟩
private def H516 : PLift ((gtest 3040949122560 1521184068885 || gBB 1 45 657382640 3040949122560 1521184068885) = true) := ⟨by decide +kernel⟩
private def H517 : PLift ((gtest 130762418688000 65410914962055 || gBB 1 45 15287968 130762418688000 65410914962055) = true) := ⟨by decide +kernel⟩
private def H518 : PLift ((gtest 5622785610001920 2812669343368365 || gBB 1 45 355534 5622785610001920 2812669343368365) = true) := ⟨by decide +kernel⟩
private def H519 : PLift ((gtest 241779782836500480 120944781764839695 || gBB 1 45 8268 241779782836500480 120944781764839695) = true) := ⟨by decide +kernel⟩
private def E520 : PLift (eloop (gBB 1) 2 43 1215500502418 1606417920 822706365 95 6321363049 6471871693 = true) := ⟨by decide +kernel⟩
private def T521 : PLift (qloop (gBB 1) 2 99954 125 1215500502418 1606417920 822706365 = true) := ⟨by decide +kernel⟩
private def S522 : PLift (segQ (gBB 1) 2 1215500502418 1606417920 822706365 14 97 = true) := ⟨by decide +kernel⟩
private def S523 : PLift (segQ (gBB 1) 2 1215500502418 1606417920 822706365 19 59 = true) := ⟨by decide +kernel⟩
private def S524 : PLift (segQ (gBB 1) 2 1215500502418 1606417920 822706365 7 45 = true) := ⟨by decide +kernel⟩
private def S525 : PLift (segQ (gBB 1) 2 1215500502418 1606417920 822706365 5 33 = true) := ⟨by decide +kernel⟩
private lemma O526 : gBB 2 33 1215500502418 1606417920 822706365 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1215500502418 1606417920 822706365 5 99995 33 S525.down (qloop_seg (gBB 1) 2 1215500502418 1606417920 822706365 1 99994 43 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1215500502418) (num := 1606417920) (den := 822706365) (q := 43) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 1215500502418) (num := 1606417920) (den := 822706365) (n := 99) (pw := 43) (s := 44) H515.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 1215500502418) (num := 1606417920) (den := 822706365) (n := 98) (pw := 1849) (s := 1893) H516.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 1215500502418) (num := 1606417920) (den := 822706365) (n := 97) (pw := 79507) (s := 81400) H517.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 1215500502418) (num := 1606417920) (den := 822706365) (n := 96) (pw := 3418801) (s := 3500201) H518.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 1215500502418) (num := 1606417920) (den := 822706365) (n := 95) (pw := 147008443) (s := 150508644) H519.down E520.down)))))) (qloop_seg (gBB 1) 2 1215500502418 1606417920 822706365 7 99987 45 S524.down (qloop_seg (gBB 1) 2 1215500502418 1606417920 822706365 19 99968 59 S523.down (qloop_seg (gBB 1) 2 1215500502418 1606417920 822706365 14 99954 97 S522.down T521.down)))))

private def T527 : PLift (qloop (gBB 1) 2 99951 131 39209693626 49849156080 25503897315 = true) := ⟨by decide +kernel⟩
private def S528 : PLift (segQ (gBB 1) 2 39209693626 49849156080 25503897315 36 59 = true) := ⟨by decide +kernel⟩
private def S529 : PLift (segQ (gBB 1) 2 39209693626 49849156080 25503897315 13 33 = true) := ⟨by decide +kernel⟩
private lemma O530 : gBB 2 33 39209693626 49849156080 25503897315 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 39209693626 49849156080 25503897315 13 99987 33 S529.down (qloop_seg (gBB 1) 2 39209693626 49849156080 25503897315 36 99951 59 S528.down T527.down))

private def H531 : PLift ((gtest 1545374039040 790620816765 || gBB 2 33 1264828826 1545374039040 790620816765) = true) := ⟨by decide +kernel⟩
private def H532 : PLift ((gtest 47906645410800 24509245319715 || gBB 2 33 40800929 47906645410800 24509245319715) = true) := ⟨by decide +kernel⟩
private def H533 : PLift ((gtest 1485106057935360 759786604911165 || gBB 2 33 1316159 1485106057935360 759786604911165) = true) := ⟨by decide +kernel⟩
private def H534 : PLift ((gtest 46038287846196720 23553384752246115 || gBB 2 33 42456 46038287846196720 23553384752246115) = true) := ⟨by decide +kernel⟩
private def E535 : PLift (eloop (gBB 2) 3 31 37680515574958 50200560 26538915 94 27512614111 28429701248 = true) := ⟨by decide +kernel⟩
private def H536 : PLift ((gtest 1907621280 981939855 || gBB 2 39 1018392312836 1907621280 981939855) = true) := ⟨by decide +kernel⟩
private def T537 : PLift (qloop (gBB 1) 2 99967 105 27524116563 70632187920 36331774635 = true) := ⟨by decide +kernel⟩
private def S538 : PLift (segQ (gBB 1) 2 27524116563 70632187920 36331774635 8 89 = true) := ⟨by decide +kernel⟩
private def S539 : PLift (segQ (gBB 1) 2 27524116563 70632187920 36331774635 25 39 = true) := ⟨by decide +kernel⟩
private lemma O540 : gBB 2 39 27524116563 70632187920 36331774635 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 27524116563 70632187920 36331774635 25 99975 39 S539.down (qloop_seg (gBB 1) 2 27524116563 70632187920 36331774635 8 99967 89 S538.down T537.down))

private def H541 : PLift ((gtest 2613441153600 1344275661495 || gBB 2 39 743895042 2613441153600 1344275661495) = true) := ⟨by decide +kernel⟩
private def H542 : PLift ((gtest 96697372883760 49738199475315 || gBB 2 39 20105271 96697372883760 49738199475315) = true) := ⟨by decide +kernel⟩
private def H543 : PLift ((gtest 3577802846899680 1840313380586655 || gBB 2 39 543385 3577802846899680 1840313380586655) = true) := ⟨by decide +kernel⟩
private def E544 : PLift (eloop (gBB 2) 3 37 37680515574958 50200560 26538915 95 2565726409 2636996587 = true) := ⟨by decide +kernel⟩
private def H545 : PLift ((gtest 2108423520 1088095515 || gBB 2 43 919036965242 2108423520 1088095515) = true) := ⟨by decide +kernel⟩
private def H546 : PLift ((gtest 86495564880 44611916115 || gBB 2 43 22415535737 86495564880 44611916115) = true) := ⟨by decide +kernel⟩
private def H547 : PLift ((gtest 3546368360640 1829088560715 || gBB 2 43 546720383 3546368360640 1829088560715) = true) := ⟨by decide +kernel⟩
private def H548 : PLift ((gtest 145401152986800 74992630989315 || gBB 2 43 13334643 145401152986800 74992630989315) = true) := ⟨by decide +kernel⟩
private def H549 : PLift ((gtest 5961447322659360 3074697870561915 || gBB 2 43 325235 5961447322659360 3074697870561915) = true) := ⟨by decide +kernel⟩
private def E550 : PLift (eloop (gBB 2) 3 41 37680515574958 50200560 26538915 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def H551 : PLift ((gtest 2208824640 1141173345 || gBB 2 45 876291059882 2208824640 1141173345) = true) := ⟨by decide +kernel⟩
private def H552 : PLift ((gtest 95029660080 49070453835 || gBB 2 45 20378861857 95029660080 49070453835) = true) := ⟨by decide +kernel⟩
private def H553 : PLift ((gtest 4086325584000 2110029514905 || gBB 2 45 473927019 4086325584000 2110029514905) = true) := ⟨by decide +kernel⟩
private def H554 : PLift ((gtest 175712050312560 90731269140915 || gBB 2 45 11021558 175712050312560 90731269140915) = true) := ⟨by decide +kernel⟩
private def H555 : PLift ((gtest 7555618213640640 3901444573059345 || gBB 2 45 256315 7555618213640640 3901444573059345) = true) := ⟨by decide +kernel⟩
private def E556 : PLift (eloop (gBB 2) 3 43 37680515574958 50200560 26538915 95 6321363049 6471871693 = true) := ⟨by decide +kernel⟩
private def T557 : PLift (qloop (gBB 2) 3 99980 71 37680515574958 50200560 26538915 = true) := ⟨by decide +kernel⟩
private def S558 : PLift (segQ (gBB 2) 3 37680515574958 50200560 26538915 9 53 = true) := ⟨by decide +kernel⟩
private def S559 : PLift (segQ (gBB 2) 3 37680515574958 50200560 26538915 4 45 = true) := ⟨by decide +kernel⟩
private def S560 : PLift (segQ (gBB 2) 3 37680515574958 50200560 26538915 1 39 = true) := ⟨by decide +kernel⟩
private def S561 : PLift (segQ (gBB 2) 3 37680515574958 50200560 26538915 2 33 = true) := ⟨by decide +kernel⟩
private lemma O562 : gBB 3 31 37680515574958 50200560 26538915 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 37680515574958 50200560 26538915 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 37680515574958) (num := 50200560) (den := 26538915) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 1606417920 822706365) O526) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 49849156080 25503897315) O530) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 97) (pw := 29791) (s := 30784) H531.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 96) (pw := 923521) (s := 954305) H532.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 95) (pw := 28629151) (s := 29583456) H533.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 94) (pw := 887503681) (s := 917087137) H534.down E535.down))))))) (qloop_seg (gBB 2) 3 37680515574958 50200560 26538915 2 99997 33 S561.down (qloop_seg (gBB 2) 3 37680515574958 50200560 26538915 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 37680515574958) (num := 50200560) (den := 26538915) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 99) (pw := 37) (s := 38) H536.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 98) (pw := 1369) (s := 1407) (rec_ok (a := gtest 70632187920 36331774635) O540) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 97) (pw := 50653) (s := 52060) H541.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 96) (pw := 1874161) (s := 1926221) H542.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 95) (pw := 69343957) (s := 71270178) H543.down E544.down)))))) (qloop_seg (gBB 2) 3 37680515574958 50200560 26538915 1 99995 39 S560.down (qloop_seg (gBB 2) 3 37680515574958 50200560 26538915 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 37680515574958) (num := 50200560) (den := 26538915) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 99) (pw := 41) (s := 42) H545.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 98) (pw := 1681) (s := 1723) H546.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 97) (pw := 68921) (s := 70644) H547.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 96) (pw := 2825761) (s := 2896405) H548.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 95) (pw := 115856201) (s := 118752606) H549.down E550.down)))))) (qloop_seg (gBB 2) 3 37680515574958 50200560 26538915 1 99993 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 37680515574958) (num := 50200560) (den := 26538915) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 99) (pw := 43) (s := 44) H551.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 98) (pw := 1849) (s := 1893) H552.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 97) (pw := 79507) (s := 81400) H553.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 96) (pw := 3418801) (s := 3500201) H554.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 37680515574958) (num := 50200560) (den := 26538915) (n := 95) (pw := 147008443) (s := 150508644) H555.down E556.down)))))) (qloop_seg (gBB 2) 3 37680515574958 50200560 26538915 4 99989 45 S559.down (qloop_seg (gBB 2) 3 37680515574958 50200560 26538915 9 99980 53 S558.down T557.down))))))))

private def C563 : PLift (caseOK 2 2 29 2 = true) := ⟨by decide +kernel⟩
private def T564 : PLift (qloop (gBB 1) 2 99951 131 1445303807 1352603888640 691896052965 = true) := ⟨by decide +kernel⟩
private def S565 : PLift (segQ (gBB 1) 2 1445303807 1352603888640 691896052965 29 73 = true) := ⟨by decide +kernel⟩
private def S566 : PLift (segQ (gBB 1) 2 1445303807 1352603888640 691896052965 20 33 = true) := ⟨by decide +kernel⟩
private lemma O567 : gBB 2 33 1445303807 1352603888640 691896052965 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1445303807 1352603888640 691896052965 20 99980 33 S566.down (qloop_seg (gBB 1) 2 1445303807 1352603888640 691896052965 29 99951 73 S565.down T564.down))

private def H568 : PLift ((gtest 41972989419360 21448777641915 || gBB 2 33 46622703 41972989419360 21448777641915) = true) := ⟨by decide +kernel⟩
private def H569 : PLift ((gtest 1301204940871680 664912106899365 || gBB 2 33 1503958 1301204940871680 664912106899365) = true) := ⟨by decide +kernel⟩
private def H570 : PLift ((gtest 40337395435893600 20612275313880315 || gBB 2 33 48514 40337395435893600 20612275313880315) = true) := ⟨by decide +kernel⟩
private def E571 : PLift (eloop (gBB 2) 3 31 44804418043 42268871520 22319227515 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T572 : PLift (qloop (gBB 2) 3 99980 71 44804418043 42268871520 22319227515 = true) := ⟨by decide +kernel⟩
private def S573 : PLift (segQ (gBB 2) 3 44804418043 42268871520 22319227515 9 53 = true) := ⟨by decide +kernel⟩
private def S574 : PLift (segQ (gBB 2) 3 44804418043 42268871520 22319227515 5 43 = true) := ⟨by decide +kernel⟩
private def S575 : PLift (segQ (gBB 2) 3 44804418043 42268871520 22319227515 1 41 = true) := ⟨by decide +kernel⟩
private def S576 : PLift (segQ (gBB 2) 3 44804418043 42268871520 22319227515 4 33 = true) := ⟨by decide +kernel⟩
private lemma O577 : gBB 3 31 44804418043 42268871520 22319227515 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 44804418043 42268871520 22319227515 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 44804418043) (num := 42268871520) (den := 22319227515) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 44804418043) (num := 42268871520) (den := 22319227515) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 1352603888640 691896052965) O567) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 44804418043) (num := 42268871520) (den := 22319227515) (n := 98) (pw := 961) (s := 993) H568.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 44804418043) (num := 42268871520) (den := 22319227515) (n := 97) (pw := 29791) (s := 30784) H569.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 44804418043) (num := 42268871520) (den := 22319227515) (n := 96) (pw := 923521) (s := 954305) H570.down E571.down))))) (qloop_seg (gBB 2) 3 44804418043 42268871520 22319227515 4 99995 33 S576.down (qloop_seg (gBB 2) 3 44804418043 42268871520 22319227515 1 99994 41 S575.down (qloop_seg (gBB 2) 3 44804418043 42268871520 22319227515 5 99989 43 S574.down (qloop_seg (gBB 2) 3 44804418043 42268871520 22319227515 9 99980 53 S573.down T572.down)))))

private def T578 : PLift (qloop (gBB 2) 3 99980 71 1544979932 1225798947432 647257597935 = true) := ⟨by decide +kernel⟩
private def S579 : PLift (segQ (gBB 2) 3 1544979932 1225798947432 647257597935 12 47 = true) := ⟨by decide +kernel⟩
private def S580 : PLift (segQ (gBB 2) 3 1544979932 1225798947432 647257597935 5 37 = true) := ⟨by decide +kernel⟩
private def S581 : PLift (segQ (gBB 2) 3 1544979932 1225798947432 647257597935 3 31 = true) := ⟨by decide +kernel⟩
private lemma O582 : gBB 3 31 1544979932 1225798947432 647257597935 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1544979932 1225798947432 647257597935 3 99997 31 S581.down (qloop_seg (gBB 2) 3 1544979932 1225798947432 647257597935 5 99992 37 S580.down (qloop_seg (gBB 2) 3 1544979932 1225798947432 647257597935 12 99980 47 S579.down T578.down)))

private def C583 : PLift (caseOK 2 2 29 5 = true) := ⟨by decide +kernel⟩
private def C584 : PLift (caseOK 2 2 29 6 = true) := ⟨by decide +kernel⟩
private def C585 : PLift (caseOK 2 2 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH586 : qsR 2 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O562)
    · exact C563.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O577)
    · exact (caseOK_of (q := 29) (e := 4) (by norm_num [PF]) O582)
    · exact C583.down
    · exact C584.down
    · exact C585.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 2 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H587 : PLift ((gtest 2034796032 1049659845 || gBB 2 39 952689582976 2034796032 1049659845) = true) := ⟨by decide +kernel⟩
private def H588 : PLift ((gtest 75341000448 38837414265 || gBB 2 39 25748367107 75341000448 38837414265) = true) := ⟨by decide +kernel⟩
private def H589 : PLift ((gtest 2787670563840 1436984327805 || gBB 2 39 695901813 2787670563840 1436984327805) = true) := ⟨by decide +kernel⟩
private def H590 : PLift ((gtest 103143864409344 53168420128785 || gBB 2 39 18808157 103143864409344 53168420128785) = true) := ⟨by decide +kernel⟩
private def H591 : PLift ((gtest 3816323036692992 1967231544765045 || gBB 2 39 508328 3816323036692992 1967231544765045) = true) := ⟨by decide +kernel⟩
private def E592 : PLift (eloop (gBB 2) 3 37 35249514570122 53547264 28369185 95 2565726409 2636996587 = true) := ⟨by decide +kernel⟩
private def H593 : PLift ((gtest 2248985088 1163136585 || gBB 2 43 859744257807 2248985088 1163136585) = true) := ⟨by decide +kernel⟩
private def H594 : PLift ((gtest 92261935872 47688599985 || gBB 2 43 20969372141 92261935872 47688599985) = true) := ⟨by decide +kernel⟩
private def H595 : PLift ((gtest 3782792918016 1955232599385 || gBB 2 43 511448101 3782792918016 1955232599385) = true) := ⟨by decide +kernel⟩
private def H596 : PLift ((gtest 155094563185920 80164536574785 || gBB 2 43 12474343 155094563185920 80164536574785) = true) := ⟨by decide +kernel⟩
private def H597 : PLift ((gtest 6358877144169984 3286745999566185 || gBB 2 43 304252 6358877144169984 3286745999566185) = true) := ⟨by decide +kernel⟩
private def E598 : PLift (eloop (gBB 2) 3 41 35249514570122 53547264 28369185 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def H599 : PLift ((gtest 2356079616 1219874955 || gBB 2 45 819756152793 2356079616 1219874955) = true) := ⟨by decide +kernel⟩
private def H600 : PLift ((gtest 101364970752 52454623065 || gBB 2 45 19064096576 101364970752 52454623065) = true) := ⟨by decide +kernel⟩
private def H601 : PLift ((gtest 4358747289600 2255548791795 || gBB 2 45 443351083 4358747289600 2255548791795) = true) := ⟨by decide +kernel⟩
private def H602 : PLift ((gtest 187426187000064 96988598047185 || gBB 2 45 10310490 187426187000064 96988598047185) = true) := ⟨by decide +kernel⟩
private def H603 : PLift ((gtest 8059326094550016 4170509716028955 || gBB 2 45 239778 8059326094550016 4170509716028955) = true) := ⟨by decide +kernel⟩
private def E604 : PLift (eloop (gBB 2) 3 43 35249514570122 53547264 28369185 95 6321363049 6471871693 = true) := ⟨by decide +kernel⟩
private def T605 : PLift (qloop (gBB 2) 3 99983 67 35249514570122 53547264 28369185 = true) := ⟨by decide +kernel⟩
private def S606 : PLift (segQ (gBB 2) 3 35249514570122 53547264 28369185 11 45 = true) := ⟨by decide +kernel⟩
private def S607 : PLift (segQ (gBB 2) 3 35249514570122 53547264 28369185 1 39 = true) := ⟨by decide +kernel⟩
private def S608 : PLift (segQ (gBB 2) 3 35249514570122 53547264 28369185 2 33 = true) := ⟨by decide +kernel⟩
private lemma O609 : gBB 3 33 35249514570122 53547264 28369185 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 35249514570122 53547264 28369185 2 99998 33 S608.down (qloop_seg (gBB 2) 3 35249514570122 53547264 28369185 1 99997 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 35249514570122) (num := 53547264) (den := 28369185) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 99) (pw := 37) (s := 38) H587.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 98) (pw := 1369) (s := 1407) H588.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 97) (pw := 50653) (s := 52060) H589.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 96) (pw := 1874161) (s := 1926221) H590.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 95) (pw := 69343957) (s := 71270178) H591.down E592.down)))))) (qloop_seg (gBB 2) 3 35249514570122 53547264 28369185 1 99996 39 S607.down (qloop_seg (gBB 2) 3 35249514570122 53547264 28369185 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 35249514570122) (num := 53547264) (den := 28369185) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 99) (pw := 41) (s := 42) H593.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 98) (pw := 1681) (s := 1723) H594.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 97) (pw := 68921) (s := 70644) H595.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 96) (pw := 2825761) (s := 2896405) H596.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 95) (pw := 115856201) (s := 118752606) H597.down E598.down)))))) (qloop_seg (gBB 2) 3 35249514570122 53547264 28369185 1 99994 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 35249514570122) (num := 53547264) (den := 28369185) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 99) (pw := 43) (s := 44) H599.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 98) (pw := 1849) (s := 1893) H600.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 97) (pw := 79507) (s := 81400) H601.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 96) (pw := 3418801) (s := 3500201) H602.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 35249514570122) (num := 53547264) (den := 28369185) (n := 95) (pw := 147008443) (s := 150508644) H603.down E604.down)))))) (qloop_seg (gBB 2) 3 35249514570122 53547264 28369185 11 99983 45 S606.down T605.down))))))

private def H610 : PLift ((gtest 69788818512 36057234135 || gBB 2 43 27733685735 69788818512 36057234135) = true) := ⟨by decide +kernel⟩
private def H611 : PLift ((gtest 2863003197528 1478346599535 || gBB 2 43 676431359 2863003197528 1478346599535) = true) := ⟨by decide +kernel⟩
private def H612 : PLift ((gtest 117384792737184 60612210580935 || gBB 2 43 16498325 117384792737184 60612210580935) = true) := ⟨by decide +kernel⟩
private def H613 : PLift ((gtest 4812778163863080 2485100633818335 || gBB 2 43 402398 4812778163863080 2485100633818335) = true) := ⟨by decide +kernel⟩
private def E614 : PLift (eloop (gBB 2) 3 41 1137081115165 1661638536 879444735 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T615 : PLift (qloop (gBB 2) 3 99982 69 1137081115165 1661638536 879444735 = true) := ⟨by decide +kernel⟩
private def S616 : PLift (segQ (gBB 2) 3 1137081115165 1661638536 879444735 11 47 = true) := ⟨by decide +kernel⟩
private def S617 : PLift (segQ (gBB 2) 3 1137081115165 1661638536 879444735 2 43 = true) := ⟨by decide +kernel⟩
private def S618 : PLift (segQ (gBB 2) 3 1137081115165 1661638536 879444735 4 33 = true) := ⟨by decide +kernel⟩
private lemma O619 : gBB 3 33 1137081115165 1661638536 879444735 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1137081115165 1661638536 879444735 4 99996 33 S618.down (qloop_seg (gBB 2) 3 1137081115165 1661638536 879444735 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1137081115165) (num := 1661638536) (den := 879444735) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1137081115165) (num := 1661638536) (den := 879444735) (n := 99) (pw := 41) (s := 42) H610.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1137081115165) (num := 1661638536) (den := 879444735) (n := 98) (pw := 1681) (s := 1723) H611.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1137081115165) (num := 1661638536) (den := 879444735) (n := 97) (pw := 68921) (s := 70644) H612.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1137081115165) (num := 1661638536) (den := 879444735) (n := 96) (pw := 2825761) (s := 2896405) H613.down E614.down))))) (qloop_seg (gBB 2) 3 1137081115165 1661638536 879444735 2 99993 43 S617.down (qloop_seg (gBB 2) 3 1137081115165 1661638536 879444735 11 99982 47 S616.down T615.down))))

private def C620 : PLift (caseOK 2 2 31 3 = true) := ⟨by decide +kernel⟩
private def C621 : PLift (caseOK 2 2 31 4 = true) := ⟨by decide +kernel⟩
private def C622 : PLift (caseOK 2 2 31 5 = true) := ⟨by decide +kernel⟩
private def C623 : PLift (caseOK 2 2 31 6 = true) := ⟨by decide +kernel⟩
private def C624 : PLift (caseOK 2 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH625 : qsR 2 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O609)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O619)
    · exact C620.down
    · exact C621.down
    · exact C622.down
    · exact C623.down
    · exact C624.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 2 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS626 : PLift (qsR 2 2 33 4 = true) := ⟨by decide +kernel⟩
private def C627 : PLift (caseOK 2 2 41 1 = true) := ⟨by decide +kernel⟩
private def C628 : PLift (caseOK 2 2 41 2 = true) := ⟨by decide +kernel⟩
private def C629 : PLift (caseOK 2 2 41 3 = true) := ⟨by decide +kernel⟩
private def C630 : PLift (caseOK 2 2 41 4 = true) := ⟨by decide +kernel⟩
private def C631 : PLift (caseOK 2 2 41 5 = true) := ⟨by decide +kernel⟩
private def C632 : PLift (caseOK 2 2 41 6 = true) := ⟨by decide +kernel⟩
private def C633 : PLift (caseOK 2 2 41 7 = true) := ⟨by decide +kernel⟩
private lemma QH634 : qsR 2 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C627.down
    · exact C628.down
    · exact C629.down
    · exact C630.down
    · exact C631.down
    · exact C632.down
    · exact C633.down
  show (smallDiv 41 || (List.range' 1 7).all (fun e => caseOK 2 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS635 : PLift (qsR 2 2 43 326 = true) := ⟨by decide +kernel⟩
private def QS636 : PLift (qsR 2 2 695 160 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 2 2 = true) := ⟨box_of XB514.down (qs_cut 493 (qs_split 29 1 492 QH586 (qs_split 31 1 491 QH625 (qs_split 33 4 487 QS626.down (qs_split 41 1 486 QH634 (qs_split 43 326 160 QS635.down QS636.down))))) (by decide +kernel))⟩

private def XB637 : PLift (baseB 2 3 = true) := ⟨by decide +kernel⟩
private def H638 : PLift ((gtest 1343150899200 672151100205 || gBB 1 45 1487760712 1343150899200 672151100205) = true) := ⟨by decide +kernel⟩
private def T639 : PLift (qloop (gBB 0) 1 97081 5883 34599086 57786014822400 28902497308815 = true) := ⟨by decide +kernel⟩
private def S640 : PLift (segQ (gBB 0) 1 34599086 57786014822400 28902497308815 2919 45 = true) := ⟨by decide +kernel⟩
private lemma O641 : gBB 1 45 34599086 57786014822400 28902497308815 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 34599086 57786014822400 28902497308815 2919 97081 45 S640.down T639.down)

private def H642 : PLift ((gtest 2484829163520000 1242807384279045 || gBB 1 45 804629 2484829163520000 1242807384279045) = true) := ⟨by decide +kernel⟩
private def H643 : PLift ((gtest 106847684557516800 53440717523998935 || gBB 1 45 18712 106847684557516800 53440717523998935) = true) := ⟨by decide +kernel⟩
private def E644 : PLift (eloop (gBB 1) 2 43 63973710653 30526156800 15631420935 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def T645 : PLift (qloop (gBB 1) 2 99954 125 63973710653 30526156800 15631420935 = true) := ⟨by decide +kernel⟩
private def S646 : PLift (segQ (gBB 1) 2 63973710653 30526156800 15631420935 27 71 = true) := ⟨by decide +kernel⟩
private def S647 : PLift (segQ (gBB 1) 2 63973710653 30526156800 15631420935 13 45 = true) := ⟨by decide +kernel⟩
private def S648 : PLift (segQ (gBB 1) 2 63973710653 30526156800 15631420935 5 33 = true) := ⟨by decide +kernel⟩
private lemma O649 : gBB 2 33 63973710653 30526156800 15631420935 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 63973710653 30526156800 15631420935 5 99995 33 S648.down (qloop_seg (gBB 1) 2 63973710653 30526156800 15631420935 1 99994 43 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 63973710653) (num := 30526156800) (den := 15631420935) (q := 43) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 63973710653) (num := 30526156800) (den := 15631420935) (n := 99) (pw := 43) (s := 44) H638.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 63973710653) (num := 30526156800) (den := 15631420935) (n := 98) (pw := 1849) (s := 1893) (rec_ok (a := gtest 57786014822400 28902497308815) O641) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 63973710653) (num := 30526156800) (den := 15631420935) (n := 97) (pw := 79507) (s := 81400) H642.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 63973710653) (num := 30526156800) (den := 15631420935) (n := 96) (pw := 3418801) (s := 3500201) H643.down E644.down))))) (qloop_seg (gBB 1) 2 63973710653 30526156800 15631420935 13 99981 45 S647.down (qloop_seg (gBB 1) 2 63973710653 30526156800 15631420935 27 99954 71 S646.down T645.down))))

private def T650 : PLift (qloop (gBB 1) 2 99951 131 2063668085 947264803200 484574048985 = true) := ⟨by decide +kernel⟩
private def S651 : PLift (segQ (gBB 1) 2 2063668085 947264803200 484574048985 30 71 = true) := ⟨by decide +kernel⟩
private def S652 : PLift (segQ (gBB 1) 2 2063668085 947264803200 484574048985 19 33 = true) := ⟨by decide +kernel⟩
private lemma O653 : gBB 2 33 2063668085 947264803200 484574048985 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2063668085 947264803200 484574048985 19 99981 33 S652.down (qloop_seg (gBB 1) 2 2063668085 947264803200 484574048985 30 99951 71 S651.down T650.down))

private def H654 : PLift ((gtest 29366162841600 15021795518535 || gBB 2 33 66569938 29366162841600 15021795518535) = true) := ⟨by decide +kernel⟩
private def H655 : PLift ((gtest 910352002032000 465675661074585 || gBB 2 33 2147417 910352002032000 465675661074585) = true) := ⟨by decide +kernel⟩
private def H656 : PLift ((gtest 28220913016934400 14435945493312135 || gBB 2 33 69271 28220913016934400 14435945493312135) = true) := ⟨by decide +kernel⟩
private def E657 : PLift (eloop (gBB 2) 3 31 1983185030260 953942400 504239385 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def H658 : PLift ((gtest 40065580800 20673814785 || gBB 2 43 48370366591 40065580800 20673814785) = true) := ⟨by decide +kernel⟩
private def H659 : PLift ((gtest 1643642755200 847626406185 || gBB 2 43 1179765038 1643642755200 847626406185) = true) := ⟨by decide +kernel⟩
private def H660 : PLift ((gtest 67390306905600 34752682653585 || gBB 2 43 28774757 67390306905600 34752682653585) = true) := ⟨by decide +kernel⟩
private def H661 : PLift ((gtest 2763003537072000 1424859988796985 || gBB 2 43 701823 2763003537072000 1424859988796985) = true) := ⟨by decide +kernel⟩
private def E662 : PLift (eloop (gBB 2) 3 41 1983185030260 953942400 504239385 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T663 : PLift (qloop (gBB 2) 3 99980 71 1983185030260 953942400 504239385 = true) := ⟨by decide +kernel⟩
private def S664 : PLift (segQ (gBB 2) 3 1983185030260 953942400 504239385 12 47 = true) := ⟨by decide +kernel⟩
private def S665 : PLift (segQ (gBB 2) 3 1983185030260 953942400 504239385 2 43 = true) := ⟨by decide +kernel⟩
private def S666 : PLift (segQ (gBB 2) 3 1983185030260 953942400 504239385 2 37 = true) := ⟨by decide +kernel⟩
private def S667 : PLift (segQ (gBB 2) 3 1983185030260 953942400 504239385 2 33 = true) := ⟨by decide +kernel⟩
private lemma O668 : gBB 3 31 1983185030260 953942400 504239385 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1983185030260 953942400 504239385 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1983185030260) (num := 953942400) (den := 504239385) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1983185030260) (num := 953942400) (den := 504239385) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 30526156800 15631420935) O649) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1983185030260) (num := 953942400) (den := 504239385) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 947264803200 484574048985) O653) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1983185030260) (num := 953942400) (den := 504239385) (n := 97) (pw := 29791) (s := 30784) H654.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1983185030260) (num := 953942400) (den := 504239385) (n := 96) (pw := 923521) (s := 954305) H655.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1983185030260) (num := 953942400) (den := 504239385) (n := 95) (pw := 28629151) (s := 29583456) H656.down E657.down)))))) (qloop_seg (gBB 2) 3 1983185030260 953942400 504239385 2 99997 33 S667.down (qloop_seg (gBB 2) 3 1983185030260 953942400 504239385 2 99995 37 S666.down (qloop_seg (gBB 2) 3 1983185030260 953942400 504239385 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1983185030260) (num := 953942400) (den := 504239385) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1983185030260) (num := 953942400) (den := 504239385) (n := 99) (pw := 41) (s := 42) H658.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1983185030260) (num := 953942400) (den := 504239385) (n := 98) (pw := 1681) (s := 1723) H659.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1983185030260) (num := 953942400) (den := 504239385) (n := 97) (pw := 68921) (s := 70644) H660.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1983185030260) (num := 953942400) (den := 504239385) (n := 96) (pw := 2825761) (s := 2896405) H661.down E662.down))))) (qloop_seg (gBB 2) 3 1983185030260 953942400 504239385 2 99992 43 S665.down (qloop_seg (gBB 2) 3 1983185030260 953942400 504239385 12 99980 47 S664.down T663.down))))))

private def C669 : PLift (caseOK 2 3 29 2 = true) := ⟨by decide +kernel⟩
private def H670 : PLift ((gtest 25703024025600 13146025006335 || gBB 2 33 76068621 25703024025600 13146025006335) = true) := ⟨by decide +kernel⟩
private def H671 : PLift ((gtest 797596964294400 407526775196385 || gBB 2 33 2453826 797596964294400 407526775196385) = true) := ⟨by decide +kernel⟩
private def H672 : PLift ((gtest 24726309112627200 12633330031087935 || gBB 2 33 79155 24726309112627200 12633330031087935) = true) := ⟨by decide +kernel⟩
private def E673 : PLift (eloop (gBB 2) 3 31 2358127265 803219500800 424065322785 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T674 : PLift (qloop (gBB 2) 3 99979 73 2358127265 803219500800 424065322785 = true) := ⟨by decide +kernel⟩
private def S675 : PLift (segQ (gBB 2) 3 2358127265 803219500800 424065322785 15 43 = true) := ⟨by decide +kernel⟩
private def S676 : PLift (segQ (gBB 2) 3 2358127265 803219500800 424065322785 5 33 = true) := ⟨by decide +kernel⟩
private lemma O677 : gBB 3 31 2358127265 803219500800 424065322785 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2358127265 803219500800 424065322785 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2358127265) (num := 803219500800) (den := 424065322785) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2358127265) (num := 803219500800) (den := 424065322785) (n := 99) (pw := 31) (s := 32) H670.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2358127265) (num := 803219500800) (den := 424065322785) (n := 98) (pw := 961) (s := 993) H671.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2358127265) (num := 803219500800) (den := 424065322785) (n := 97) (pw := 29791) (s := 30784) H672.down E673.down)))) (qloop_seg (gBB 2) 3 2358127265 803219500800 424065322785 5 99994 33 S676.down (qloop_seg (gBB 2) 3 2358127265 803219500800 424065322785 15 99979 43 S675.down T674.down)))

private def C678 : PLift (caseOK 2 3 29 4 = true) := ⟨by decide +kernel⟩
private def C679 : PLift (caseOK 2 3 29 5 = true) := ⟨by decide +kernel⟩
private def C680 : PLift (caseOK 2 3 29 6 = true) := ⟨by decide +kernel⟩
private def C681 : PLift (caseOK 2 3 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH682 : qsR 2 3 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 3 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O668)
    · exact C669.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O677)
    · exact C678.down
    · exact C679.down
    · exact C680.down
    · exact C681.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 2 3 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H683 : PLift ((gtest 42736619520 22099595115 || gBB 2 43 45249697779 42736619520 22099595115) = true) := ⟨by decide +kernel⟩
private def H684 : PLift ((gtest 1753218938880 906083399715 || gBB 2 43 1103651165 1753218938880 906083399715) = true) := ⟨by decide +kernel⟩
private def H685 : PLift ((gtest 71882994032640 37149419388315 || gBB 2 43 26918321 71882994032640 37149419388315) = true) := ⟨by decide +kernel⟩
private def H686 : PLift ((gtest 2947203772876800 1523126194920915 || gBB 2 43 656544 2947203772876800 1523126194920915) = true) := ⟨by decide +kernel⟩
private def E687 : PLift (eloop (gBB 2) 3 41 1855237608953 1017538560 539014515 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T688 : PLift (qloop (gBB 2) 3 99983 67 1855237608953 1017538560 539014515 = true) := ⟨by decide +kernel⟩
private def S689 : PLift (segQ (gBB 2) 3 1855237608953 1017538560 539014515 10 47 = true) := ⟨by decide +kernel⟩
private def S690 : PLift (segQ (gBB 2) 3 1855237608953 1017538560 539014515 2 43 = true) := ⟨by decide +kernel⟩
private def S691 : PLift (segQ (gBB 2) 3 1855237608953 1017538560 539014515 4 33 = true) := ⟨by decide +kernel⟩
private lemma O692 : gBB 3 33 1855237608953 1017538560 539014515 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1855237608953 1017538560 539014515 4 99996 33 S691.down (qloop_seg (gBB 2) 3 1855237608953 1017538560 539014515 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1855237608953) (num := 1017538560) (den := 539014515) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1855237608953) (num := 1017538560) (den := 539014515) (n := 99) (pw := 41) (s := 42) H683.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1855237608953) (num := 1017538560) (den := 539014515) (n := 98) (pw := 1681) (s := 1723) H684.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1855237608953) (num := 1017538560) (den := 539014515) (n := 97) (pw := 68921) (s := 70644) H685.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1855237608953) (num := 1017538560) (den := 539014515) (n := 96) (pw := 2825761) (s := 2896405) H686.down E687.down))))) (qloop_seg (gBB 2) 3 1855237608953 1017538560 539014515 2 99993 43 S690.down (qloop_seg (gBB 2) 3 1855237608953 1017538560 539014515 10 99983 47 S689.down T688.down))))

private def T693 : PLift (qloop (gBB 2) 3 99982 69 59846374482 31575493440 16709449965 = true) := ⟨by decide +kernel⟩
private def S694 : PLift (segQ (gBB 2) 3 59846374482 31575493440 16709449965 13 43 = true) := ⟨by decide +kernel⟩
private def S695 : PLift (segQ (gBB 2) 3 59846374482 31575493440 16709449965 1 41 = true) := ⟨by decide +kernel⟩
private def S696 : PLift (segQ (gBB 2) 3 59846374482 31575493440 16709449965 4 33 = true) := ⟨by decide +kernel⟩
private lemma O697 : gBB 3 33 59846374482 31575493440 16709449965 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 59846374482 31575493440 16709449965 4 99996 33 S696.down (qloop_seg (gBB 2) 3 59846374482 31575493440 16709449965 1 99995 41 S695.down (qloop_seg (gBB 2) 3 59846374482 31575493440 16709449965 13 99982 43 S694.down T693.down)))

private def C698 : PLift (caseOK 2 3 31 3 = true) := ⟨by decide +kernel⟩
private def C699 : PLift (caseOK 2 3 31 4 = true) := ⟨by decide +kernel⟩
private def C700 : PLift (caseOK 2 3 31 5 = true) := ⟨by decide +kernel⟩
private def C701 : PLift (caseOK 2 3 31 6 = true) := ⟨by decide +kernel⟩
private def C702 : PLift (caseOK 2 3 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH703 : qsR 2 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O692)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O697)
    · exact C698.down
    · exact C699.down
    · exact C700.down
    · exact C701.down
    · exact C702.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 2 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS704 : PLift (qsR 2 3 33 5 = true) := ⟨by decide +kernel⟩
private def QS705 : PLift (qsR 2 3 43 259 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 2 3 = true) := ⟨box_of XB637.down (qs_cut 266 (qs_split 29 1 265 QH682 (qs_split 31 1 264 QH703 (qs_split 33 5 259 QS704.down QS705.down))) (by decide +kernel))⟩

private def XB706 : PLift (baseB 2 4 = true) := ⟨by decide +kernel⟩
private def T707 : PLift (qloop (gBB 1) 2 99954 125 3367037402 580001195520 296996997765 = true) := ⟨by decide +kernel⟩
private def S708 : PLift (segQ (gBB 1) 2 3367037402 580001195520 296996997765 21 83 = true) := ⟨by decide +kernel⟩
private def S709 : PLift (segQ (gBB 1) 2 3367037402 580001195520 296996997765 18 47 = true) := ⟨by decide +kernel⟩
private def S710 : PLift (segQ (gBB 1) 2 3367037402 580001195520 296996997765 7 33 = true) := ⟨by decide +kernel⟩
private lemma O711 : gBB 2 33 3367037402 580001195520 296996997765 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 3367037402 580001195520 296996997765 7 99993 33 S710.down (qloop_seg (gBB 1) 2 3367037402 580001195520 296996997765 18 99975 47 S709.down (qloop_seg (gBB 1) 2 3367037402 580001195520 296996997765 21 99954 83 S708.down T707.down)))

private def H712 : PLift ((gtest 17998162098480 9206906930715 || gBB 2 33 108614109 17998162098480 9206906930715) = true) := ⟨by decide +kernel⟩
private def H713 : PLift ((gtest 557961150090240 285414114852165 || gBB 2 33 3503680 557961150090240 285414114852165) = true) := ⟨by decide +kernel⟩
private def H714 : PLift ((gtest 17296813777834800 8847837560417115 || gBB 2 33 113021 17296813777834800 8847837560417115) = true) := ⟨by decide +kernel⟩
private def E715 : PLift (eloop (gBB 2) 3 31 104378159487 18125037360 9580548315 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T716 : PLift (qloop (gBB 2) 3 99980 71 104378159487 18125037360 9580548315 = true) := ⟨by decide +kernel⟩
private def S717 : PLift (segQ (gBB 2) 3 104378159487 18125037360 9580548315 12 47 = true) := ⟨by decide +kernel⟩
private def S718 : PLift (segQ (gBB 2) 3 104378159487 18125037360 9580548315 2 43 = true) := ⟨by decide +kernel⟩
private def S719 : PLift (segQ (gBB 2) 3 104378159487 18125037360 9580548315 1 41 = true) := ⟨by decide +kernel⟩
private def S720 : PLift (segQ (gBB 2) 3 104378159487 18125037360 9580548315 4 33 = true) := ⟨by decide +kernel⟩
private lemma O721 : gBB 3 31 104378159487 18125037360 9580548315 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 104378159487 18125037360 9580548315 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 104378159487) (num := 18125037360) (den := 9580548315) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 104378159487) (num := 18125037360) (den := 9580548315) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 580001195520 296996997765) O711) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 104378159487) (num := 18125037360) (den := 9580548315) (n := 98) (pw := 961) (s := 993) H712.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 104378159487) (num := 18125037360) (den := 9580548315) (n := 97) (pw := 29791) (s := 30784) H713.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 104378159487) (num := 18125037360) (den := 9580548315) (n := 96) (pw := 923521) (s := 954305) H714.down E715.down))))) (qloop_seg (gBB 2) 3 104378159487 18125037360 9580548315 4 99995 33 S720.down (qloop_seg (gBB 2) 3 104378159487 18125037360 9580548315 1 99994 41 S719.down (qloop_seg (gBB 2) 3 104378159487 18125037360 9580548315 2 99992 43 S718.down (qloop_seg (gBB 2) 3 104378159487 18125037360 9580548315 12 99980 47 S717.down T716.down)))))

private def C722 : PLift (caseOK 2 4 29 2 = true) := ⟨by decide +kernel⟩
private def C723 : PLift (caseOK 2 4 29 3 = true) := ⟨by decide +kernel⟩
private def C724 : PLift (caseOK 2 4 29 4 = true) := ⟨by decide +kernel⟩
private def C725 : PLift (caseOK 2 4 29 5 = true) := ⟨by decide +kernel⟩
private def C726 : PLift (caseOK 2 4 29 6 = true) := ⟨by decide +kernel⟩
private def C727 : PLift (caseOK 2 4 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH728 : qsR 2 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O721)
    · exact C722.down
    · exact C723.down
    · exact C724.down
    · exact C725.down
    · exact C726.down
    · exact C727.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 2 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T729 : PLift (qloop (gBB 2) 3 99983 67 97644084681 19333373184 10241275785 = true) := ⟨by decide +kernel⟩
private def S730 : PLift (segQ (gBB 2) 3 97644084681 19333373184 10241275785 12 43 = true) := ⟨by decide +kernel⟩
private def S731 : PLift (segQ (gBB 2) 3 97644084681 19333373184 10241275785 1 41 = true) := ⟨by decide +kernel⟩
private def S732 : PLift (segQ (gBB 2) 3 97644084681 19333373184 10241275785 4 33 = true) := ⟨by decide +kernel⟩
private lemma O733 : gBB 3 33 97644084681 19333373184 10241275785 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 97644084681 19333373184 10241275785 4 99996 33 S732.down (qloop_seg (gBB 2) 3 97644084681 19333373184 10241275785 1 99995 41 S731.down (qloop_seg (gBB 2) 3 97644084681 19333373184 10241275785 12 99983 43 S730.down T729.down)))

private def T734 : PLift (qloop (gBB 2) 3 99982 69 3149809183 599938736616 317479549335 = true) := ⟨by decide +kernel⟩
private def S735 : PLift (segQ (gBB 2) 3 3149809183 599938736616 317479549335 13 43 = true) := ⟨by decide +kernel⟩
private def S736 : PLift (segQ (gBB 2) 3 3149809183 599938736616 317479549335 5 33 = true) := ⟨by decide +kernel⟩
private lemma O737 : gBB 3 33 3149809183 599938736616 317479549335 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 3149809183 599938736616 317479549335 5 99995 33 S736.down (qloop_seg (gBB 2) 3 3149809183 599938736616 317479549335 13 99982 43 S735.down T734.down))

private def C738 : PLift (caseOK 2 4 31 3 = true) := ⟨by decide +kernel⟩
private def C739 : PLift (caseOK 2 4 31 4 = true) := ⟨by decide +kernel⟩
private def C740 : PLift (caseOK 2 4 31 5 = true) := ⟨by decide +kernel⟩
private def C741 : PLift (caseOK 2 4 31 6 = true) := ⟨by decide +kernel⟩
private def C742 : PLift (caseOK 2 4 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH743 : qsR 2 4 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 4 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O733)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O737)
    · exact C738.down
    · exact C739.down
    · exact C740.down
    · exact C741.down
    · exact C742.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 2 4 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS744 : PLift (qsR 2 4 33 114 = true) := ⟨by decide +kernel⟩
private def QS745 : PLift (qsR 2 4 261 25 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 2 4 = true) := ⟨box_of XB706.down (qs_cut 141 (qs_split 29 1 140 QH728 (qs_split 31 1 139 QH743 (qs_split 33 114 25 QS744.down QS745.down))) (by decide +kernel))⟩

private def XB746 : PLift (baseB 2 5 = true) := ⟨by decide +kernel⟩
private def T747 : PLift (qloop (gBB 1) 2 99954 125 177212494 11020026931200 5642942957535 = true) := ⟨by decide +kernel⟩
private def S748 : PLift (segQ (gBB 1) 2 177212494 11020026931200 5642942957535 27 71 = true) := ⟨by decide +kernel⟩
private def S749 : PLift (segQ (gBB 1) 2 177212494 11020026931200 5642942957535 19 33 = true) := ⟨by decide +kernel⟩
private lemma O750 : gBB 2 33 177212494 11020026931200 5642942957535 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 177212494 11020026931200 5642942957535 19 99981 33 S749.down (qloop_seg (gBB 1) 2 177212494 11020026931200 5642942957535 27 99954 71 S748.down T747.down))

private def H751 : PLift ((gtest 341965210708800 174931231683585 || gBB 2 33 5716532 341965210708800 174931231683585) = true) := ⟨by decide +kernel⟩
private def H752 : PLift ((gtest 10601265907814400 5422868182191135 || gBB 2 33 184404 10601265907814400 5422868182191135) = true) := ⟨by decide +kernel⟩
private def E753 : PLift (eloop (gBB 2) 3 31 5493587341 344375841600 182030417985 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T754 : PLift (qloop (gBB 2) 3 99980 71 5493587341 344375841600 182030417985 = true) := ⟨by decide +kernel⟩
private def S755 : PLift (segQ (gBB 2) 3 5493587341 344375841600 182030417985 14 43 = true) := ⟨by decide +kernel⟩
private def S756 : PLift (segQ (gBB 2) 3 5493587341 344375841600 182030417985 5 33 = true) := ⟨by decide +kernel⟩
private lemma O757 : gBB 3 31 5493587341 344375841600 182030417985 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 5493587341 344375841600 182030417985 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 5493587341) (num := 344375841600) (den := 182030417985) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 5493587341) (num := 344375841600) (den := 182030417985) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 11020026931200 5642942957535) O750) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 5493587341) (num := 344375841600) (den := 182030417985) (n := 98) (pw := 961) (s := 993) H751.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 5493587341) (num := 344375841600) (den := 182030417985) (n := 97) (pw := 29791) (s := 30784) H752.down E753.down)))) (qloop_seg (gBB 2) 3 5493587341 344375841600 182030417985 5 99994 33 S756.down (qloop_seg (gBB 2) 3 5493587341 344375841600 182030417985 14 99980 43 S755.down T754.down)))

private def C758 : PLift (caseOK 2 5 29 2 = true) := ⟨by decide +kernel⟩
private def C759 : PLift (caseOK 2 5 29 3 = true) := ⟨by decide +kernel⟩
private def C760 : PLift (caseOK 2 5 29 4 = true) := ⟨by decide +kernel⟩
private def C761 : PLift (caseOK 2 5 29 5 = true) := ⟨by decide +kernel⟩
private def C762 : PLift (caseOK 2 5 29 6 = true) := ⟨by decide +kernel⟩
private def C763 : PLift (caseOK 2 5 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH764 : qsR 2 5 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 5 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O757)
    · exact C758.down
    · exact C759.down
    · exact C760.down
    · exact C761.down
    · exact C762.down
    · exact C763.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 2 5 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T765 : PLift (qloop (gBB 2) 3 99983 67 5139162351 367334231040 194584239915 = true) := ⟨by decide +kernel⟩
private def S766 : PLift (segQ (gBB 2) 3 5139162351 367334231040 194584239915 12 43 = true) := ⟨by decide +kernel⟩
private def S767 : PLift (segQ (gBB 2) 3 5139162351 367334231040 194584239915 5 33 = true) := ⟨by decide +kernel⟩
private lemma O768 : gBB 3 33 5139162351 367334231040 194584239915 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 5139162351 367334231040 194584239915 5 99995 33 S767.down (qloop_seg (gBB 2) 3 5139162351 367334231040 194584239915 12 99983 43 S766.down T765.down))

private def C769 : PLift (caseOK 2 5 31 2 = true) := ⟨by decide +kernel⟩
private def C770 : PLift (caseOK 2 5 31 3 = true) := ⟨by decide +kernel⟩
private def C771 : PLift (caseOK 2 5 31 4 = true) := ⟨by decide +kernel⟩
private def C772 : PLift (caseOK 2 5 31 5 = true) := ⟨by decide +kernel⟩
private def C773 : PLift (caseOK 2 5 31 6 = true) := ⟨by decide +kernel⟩
private def C774 : PLift (caseOK 2 5 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH775 : qsR 2 5 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 5 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O768)
    · exact C769.down
    · exact C770.down
    · exact C771.down
    · exact C772.down
    · exact C773.down
    · exact C774.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 2 5 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS776 : PLift (qsR 2 5 33 69 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 2 5 = true) := ⟨box_of XB746.down (qs_cut 71 (qs_split 29 1 70 QH764 (qs_split 31 1 69 QH775 QS776.down)) (by decide +kernel))⟩

private def XB777 : PLift (baseB 2 6 = true) := ⟨by decide +kernel⟩
private def T778 : PLift (qloop (gBB 2) 3 99980 71 289136175 6543141122160 3458577941715 = true) := ⟨by decide +kernel⟩
private def S779 : PLift (segQ (gBB 2) 3 289136175 6543141122160 3458577941715 12 47 = true) := ⟨by decide +kernel⟩
private def S780 : PLift (segQ (gBB 2) 3 289136175 6543141122160 3458577941715 8 31 = true) := ⟨by decide +kernel⟩
private lemma O781 : gBB 3 31 289136175 6543141122160 3458577941715 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 289136175 6543141122160 3458577941715 8 99992 31 S780.down (qloop_seg (gBB 2) 3 289136175 6543141122160 3458577941715 12 99980 47 S779.down T778.down))

private def C782 : PLift (caseOK 2 6 29 2 = true) := ⟨by decide +kernel⟩
private def C783 : PLift (caseOK 2 6 29 3 = true) := ⟨by decide +kernel⟩
private def C784 : PLift (caseOK 2 6 29 4 = true) := ⟨by decide +kernel⟩
private def C785 : PLift (caseOK 2 6 29 5 = true) := ⟨by decide +kernel⟩
private def C786 : PLift (caseOK 2 6 29 6 = true) := ⟨by decide +kernel⟩
private def C787 : PLift (caseOK 2 6 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH788 : qsR 2 6 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 2 6 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O781)
    · exact C782.down
    · exact C783.down
    · exact C784.down
    · exact C785.down
    · exact C786.down
    · exact C787.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 2 6 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS789 : PLift (qsR 2 6 31 31 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 2 6 = true) := ⟨box_of XB777.down (qs_cut 32 (qs_split 29 1 31 QH788 QS789.down) (by decide +kernel))⟩

private def X14 : PLift (boxOK 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def XB790 : PLift (baseB 3 1 = true) := ⟨by decide +kernel⟩
private def T791 : PLift (qloop (gBB 1) 2 99959 115 1776500734303 1096704000 562904355 = true) := ⟨by decide +kernel⟩
private def S792 : PLift (segQ (gBB 1) 2 1776500734303 1096704000 562904355 16 83 = true) := ⟨by decide +kernel⟩
private def S793 : PLift (segQ (gBB 1) 2 1776500734303 1096704000 562904355 15 53 = true) := ⟨by decide +kernel⟩
private def S794 : PLift (segQ (gBB 1) 2 1776500734303 1096704000 562904355 5 43 = true) := ⟨by decide +kernel⟩
private def S795 : PLift (segQ (gBB 1) 2 1776500734303 1096704000 562904355 5 33 = true) := ⟨by decide +kernel⟩
private lemma O796 : gBB 2 33 1776500734303 1096704000 562904355 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 1776500734303 1096704000 562904355 5 99995 33 S795.down (qloop_seg (gBB 1) 2 1776500734303 1096704000 562904355 5 99990 43 S794.down (qloop_seg (gBB 1) 2 1776500734303 1096704000 562904355 15 99975 53 S793.down (qloop_seg (gBB 1) 2 1776500734303 1096704000 562904355 16 99959 83 S792.down T791.down))))

private def H797 : PLift ((gtest 1429348032000 715451435205 || gBB 1 43 1397718909 1429348032000 715451435205) = true) := ⟨by decide +kernel⟩
private def H798 : PLift ((gtest 58637301408000 29333508843405 || gBB 1 43 34090705 58637301408000 29333508843405) = true) := ⟨by decide +kernel⟩
private def H799 : PLift ((gtest 2404163389824000 1202673862579605 || gBB 1 43 831480 2404163389824000 1202673862579605) = true) := ⟨by decide +kernel⟩
private def H800 : PLift ((gtest 98570733014880000 49309628365763805 || gBB 1 43 20280 98570733014880000 49309628365763805) = true) := ⟨by decide +kernel⟩
private def E801 : PLift (eloop (gBB 1) 2 41 57306475300 34032096000 17450035005 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T802 : PLift (qloop (gBB 1) 2 99957 119 57306475300 34032096000 17450035005 = true) := ⟨by decide +kernel⟩
private def S803 : PLift (segQ (gBB 1) 2 57306475300 34032096000 17450035005 33 53 = true) := ⟨by decide +kernel⟩
private def S804 : PLift (segQ (gBB 1) 2 57306475300 34032096000 17450035005 5 43 = true) := ⟨by decide +kernel⟩
private def S805 : PLift (segQ (gBB 1) 2 57306475300 34032096000 17450035005 4 33 = true) := ⟨by decide +kernel⟩
private lemma O806 : gBB 2 33 57306475300 34032096000 17450035005 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 57306475300 34032096000 17450035005 4 99996 33 S805.down (qloop_seg (gBB 1) 2 57306475300 34032096000 17450035005 1 99995 41 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 57306475300) (num := 34032096000) (den := 17450035005) (q := 41) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 41) (cap := 57306475300) (num := 34032096000) (den := 17450035005) (n := 99) (pw := 41) (s := 42) H797.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 41) (cap := 57306475300) (num := 34032096000) (den := 17450035005) (n := 98) (pw := 1681) (s := 1723) H798.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 41) (cap := 57306475300) (num := 34032096000) (den := 17450035005) (n := 97) (pw := 68921) (s := 70644) H799.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 41) (cap := 57306475300) (num := 34032096000) (den := 17450035005) (n := 96) (pw := 2825761) (s := 2896405) H800.down E801.down))))) (qloop_seg (gBB 1) 2 57306475300 34032096000 17450035005 5 99990 43 S804.down (qloop_seg (gBB 1) 2 57306475300 34032096000 17450035005 33 99957 53 S803.down T802.down))))

private def H807 : PLift ((gtest 1055029248000 540951085155 || gBB 2 33 1848595977 1055029248000 540951085155) = true) := ⟨by decide +kernel⟩
private def H808 : PLift ((gtest 32705940960000 16769483639805 || gBB 2 33 59632128 32705940960000 16769483639805) = true) := ⟨by decide +kernel⟩
private def H809 : PLift ((gtest 1013884204032000 519853992833955 || gBB 2 33 1923617 1013884204032000 519853992833955) = true) := ⟨by decide +kernel⟩
private def H810 : PLift ((gtest 31430410359264000 16115473777852605 || gBB 2 33 62052 31430410359264000 16115473777852605) = true) := ⟨by decide +kernel⟩
private def E811 : PLift (eloop (gBB 2) 3 31 55071522763400 34272000 18158205 94 27512614111 28429701248 = true) := ⟨by decide +kernel⟩
private def H812 : PLift ((gtest 1302336000 671853585 || gBB 2 39 1488419534145 1302336000 671853585) = true) := ⟨by decide +kernel⟩
private def H813 : PLift ((gtest 48220704000 24858582645 || gBB 2 39 40227554976 48220704000 24858582645) = true) := ⟨by decide +kernel⟩
private def H814 : PLift ((gtest 1784200320000 919767557865 || gBB 2 39 1087231215 1784200320000 919767557865) = true) := ⟨by decide +kernel⟩
private def H815 : PLift ((gtest 66015446112000 34031399641005 || gBB 2 39 29384627 66015446112000 34031399641005) = true) := ⟨by decide +kernel⟩
private def H816 : PLift ((gtest 2442571540416000 1259161786717185 || gBB 2 39 794179 2442571540416000 1259161786717185) = true) := ⟨by decide +kernel⟩
private def E817 : PLift (eloop (gBB 2) 3 37 55071522763400 34272000 18158205 95 2565726409 2636996587 = true) := ⟨by decide +kernel⟩
private def H818 : PLift ((gtest 1439424000 744486405 || gBB 2 43 1343207872278 1439424000 744486405) = true) := ⟨by decide +kernel⟩
private def H819 : PLift ((gtest 59050656000 30523942605 || gBB 2 43 32761167616 59050656000 30523942605) = true) := ⟨by decide +kernel⟩
private def H820 : PLift ((gtest 2421111168000 1251481646805 || gBB 2 43 799052868 2421111168000 1251481646805) = true) := ⟨by decide +kernel⟩
private def H821 : PLift ((gtest 99265592160000 51310747519005 || gBB 2 43 19489094 99265592160000 51310747519005) = true) := ⟨by decide +kernel⟩
private def H822 : PLift ((gtest 4069889312832000 2103740648279205 || gBB 2 43 475343 4069889312832000 2103740648279205) = true) := ⟨by decide +kernel⟩
private def E823 : PLift (eloop (gBB 2) 3 41 55071522763400 34272000 18158205 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def H824 : PLift ((gtest 1507968000 780802815 || gBB 2 45 1280733087520 1507968000 780802815) = true) := ⟨by decide +kernel⟩
private def H825 : PLift ((gtest 64876896000 33574521045 || gBB 2 45 29784490407 64876896000 33574521045) = true) := ⟨by decide +kernel⟩
private def H826 : PLift ((gtest 2789740800000 1443704404935 || gBB 2 45 692662567 2789740800000 1443704404935) = true) := ⟨by decide +kernel⟩
private def H827 : PLift ((gtest 119958888672000 62079289412205 || gBB 2 45 16108431 119958888672000 62079289412205) = true) := ⟨by decide +kernel⟩
private def H828 : PLift ((gtest 5158232247168000 2669409444724815 || gBB 2 45 374614 5158232247168000 2669409444724815) = true) := ⟨by decide +kernel⟩
private def E829 : PLift (eloop (gBB 2) 3 43 55071522763400 34272000 18158205 95 6321363049 6471871693 = true) := ⟨by decide +kernel⟩
private def T830 : PLift (qloop (gBB 2) 3 99982 67 55071522763400 34272000 18158205 = true) := ⟨by decide +kernel⟩
private def S831 : PLift (segQ (gBB 2) 3 55071522763400 34272000 18158205 4 59 = true) := ⟨by decide +kernel⟩
private def S832 : PLift (segQ (gBB 2) 3 55071522763400 34272000 18158205 7 45 = true) := ⟨by decide +kernel⟩
private def S833 : PLift (segQ (gBB 2) 3 55071522763400 34272000 18158205 1 39 = true) := ⟨by decide +kernel⟩
private def S834 : PLift (segQ (gBB 2) 3 55071522763400 34272000 18158205 2 33 = true) := ⟨by decide +kernel⟩
private lemma O835 : gBB 3 31 55071522763400 34272000 18158205 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 55071522763400 34272000 18158205 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 55071522763400) (num := 34272000) (den := 18158205) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 1096704000 562904355) O796) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 34032096000 17450035005) O806) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 97) (pw := 29791) (s := 30784) H807.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 96) (pw := 923521) (s := 954305) H808.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 95) (pw := 28629151) (s := 29583456) H809.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 94) (pw := 887503681) (s := 917087137) H810.down E811.down))))))) (qloop_seg (gBB 2) 3 55071522763400 34272000 18158205 2 99997 33 S834.down (qloop_seg (gBB 2) 3 55071522763400 34272000 18158205 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 55071522763400) (num := 34272000) (den := 18158205) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 99) (pw := 37) (s := 38) H812.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 98) (pw := 1369) (s := 1407) H813.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 97) (pw := 50653) (s := 52060) H814.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 96) (pw := 1874161) (s := 1926221) H815.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 95) (pw := 69343957) (s := 71270178) H816.down E817.down)))))) (qloop_seg (gBB 2) 3 55071522763400 34272000 18158205 1 99995 39 S833.down (qloop_seg (gBB 2) 3 55071522763400 34272000 18158205 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 55071522763400) (num := 34272000) (den := 18158205) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 99) (pw := 41) (s := 42) H818.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 98) (pw := 1681) (s := 1723) H819.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 97) (pw := 68921) (s := 70644) H820.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 96) (pw := 2825761) (s := 2896405) H821.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 95) (pw := 115856201) (s := 118752606) H822.down E823.down)))))) (qloop_seg (gBB 2) 3 55071522763400 34272000 18158205 1 99993 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 55071522763400) (num := 34272000) (den := 18158205) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 99) (pw := 43) (s := 44) H824.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 98) (pw := 1849) (s := 1893) H825.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 97) (pw := 79507) (s := 81400) H826.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 96) (pw := 3418801) (s := 3500201) H827.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 55071522763400) (num := 34272000) (den := 18158205) (n := 95) (pw := 147008443) (s := 150508644) H828.down E829.down)))))) (qloop_seg (gBB 2) 3 55071522763400 34272000 18158205 7 99986 45 S832.down (qloop_seg (gBB 2) 3 55071522763400 34272000 18158205 4 99982 59 S831.down T830.down))))))))

private def C836 : PLift (caseOK 3 1 29 2 = true) := ⟨by decide +kernel⟩
private def T837 : PLift (qloop (gBB 1) 2 99957 119 2112367103 923424768000 473402562555 = true) := ⟨by decide +kernel⟩
private def S838 : PLift (segQ (gBB 1) 2 2112367103 923424768000 473402562555 30 59 = true) := ⟨by decide +kernel⟩
private def S839 : PLift (segQ (gBB 1) 2 2112367103 923424768000 473402562555 8 43 = true) := ⟨by decide +kernel⟩
private def S840 : PLift (segQ (gBB 1) 2 2112367103 923424768000 473402562555 5 33 = true) := ⟨by decide +kernel⟩
private lemma O841 : gBB 2 33 2112367103 923424768000 473402562555 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 2112367103 923424768000 473402562555 5 99995 33 S840.down (qloop_seg (gBB 1) 2 2112367103 923424768000 473402562555 8 99987 43 S839.down (qloop_seg (gBB 1) 2 2112367103 923424768000 473402562555 30 99957 59 S838.down T837.down)))

private def H842 : PLift ((gtest 28655024832000 14675479439205 || gBB 2 33 68140874 28655024832000 14675479439205) = true) := ⟨by decide +kernel⟩
private def H843 : PLift ((gtest 888334626816000 454939862615355 || gBB 2 33 2198092 888334626816000 454939862615355) = true) := ⟨by decide +kernel⟩
private def H844 : PLift ((gtest 27538402288320000 14103135741076005 || gBB 2 33 70906 27538402288320000 14103135741076005) = true) := ⟨by decide +kernel⟩
private def E845 : PLift (eloop (gBB 2) 3 31 65483380218 28857024000 15271050405 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T846 : PLift (qloop (gBB 2) 3 99981 69 65483380218 28857024000 15271050405 = true) := ⟨by decide +kernel⟩
private def S847 : PLift (segQ (gBB 2) 3 65483380218 28857024000 15271050405 8 53 = true) := ⟨by decide +kernel⟩
private def S848 : PLift (segQ (gBB 2) 3 65483380218 28857024000 15271050405 5 43 = true) := ⟨by decide +kernel⟩
private def S849 : PLift (segQ (gBB 2) 3 65483380218 28857024000 15271050405 1 41 = true) := ⟨by decide +kernel⟩
private def S850 : PLift (segQ (gBB 2) 3 65483380218 28857024000 15271050405 4 33 = true) := ⟨by decide +kernel⟩
private lemma O851 : gBB 3 31 65483380218 28857024000 15271050405 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 65483380218 28857024000 15271050405 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 65483380218) (num := 28857024000) (den := 15271050405) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 65483380218) (num := 28857024000) (den := 15271050405) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 923424768000 473402562555) O841) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 65483380218) (num := 28857024000) (den := 15271050405) (n := 98) (pw := 961) (s := 993) H842.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 65483380218) (num := 28857024000) (den := 15271050405) (n := 97) (pw := 29791) (s := 30784) H843.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 65483380218) (num := 28857024000) (den := 15271050405) (n := 96) (pw := 923521) (s := 954305) H844.down E845.down))))) (qloop_seg (gBB 2) 3 65483380218 28857024000 15271050405 4 99995 33 S850.down (qloop_seg (gBB 2) 3 65483380218 28857024000 15271050405 1 99994 41 S849.down (qloop_seg (gBB 2) 3 65483380218 28857024000 15271050405 5 99989 43 S848.down (qloop_seg (gBB 2) 3 65483380218 28857024000 15271050405 8 99981 53 S847.down T846.down)))))

private def T852 : PLift (qloop (gBB 1) 2 99957 119 72840244 26779354828800 13728674314095 = true) := ⟨by decide +kernel⟩
private def S853 : PLift (segQ (gBB 1) 2 72840244 26779354828800 13728674314095 20 79 = true) := ⟨by decide +kernel⟩
private def S854 : PLift (segQ (gBB 1) 2 72840244 26779354828800 13728674314095 23 33 = true) := ⟨by decide +kernel⟩
private lemma O855 : gBB 2 33 72840244 26779354828800 13728674314095 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 72840244 26779354828800 13728674314095 23 99977 33 S854.down (qloop_seg (gBB 1) 2 72840244 26779354828800 13728674314095 20 99957 79 S853.down T852.down))

private def H856 : PLift ((gtest 830996854531200 425588903736945 || gBB 2 33 2349685 830996854531200 425588903736945) = true) := ⟨by decide +kernel⟩
private def H857 : PLift ((gtest 25761739345305600 13193256015845295 || gBB 2 33 75796 25761739345305600 13193256015845295) = true) := ⟨by decide +kernel⟩
private def E858 : PLift (eloop (gBB 2) 3 31 2258047593 836854838400 442860461745 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T859 : PLift (qloop (gBB 2) 3 99981 69 2258047593 836854838400 442860461745 = true) := ⟨by decide +kernel⟩
private def S860 : PLift (segQ (gBB 2) 3 2258047593 836854838400 442860461745 13 43 = true) := ⟨by decide +kernel⟩
private def S861 : PLift (segQ (gBB 2) 3 2258047593 836854838400 442860461745 5 33 = true) := ⟨by decide +kernel⟩
private lemma O862 : gBB 3 31 2258047593 836854838400 442860461745 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2258047593 836854838400 442860461745 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2258047593) (num := 836854838400) (den := 442860461745) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2258047593) (num := 836854838400) (den := 442860461745) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 26779354828800 13728674314095) O855) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2258047593) (num := 836854838400) (den := 442860461745) (n := 98) (pw := 961) (s := 993) H856.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2258047593) (num := 836854838400) (den := 442860461745) (n := 97) (pw := 29791) (s := 30784) H857.down E858.down)))) (qloop_seg (gBB 2) 3 2258047593 836854838400 442860461745 5 99994 33 S861.down (qloop_seg (gBB 2) 3 2258047593 836854838400 442860461745 13 99981 43 S860.down T859.down)))

private def C863 : PLift (caseOK 3 1 29 5 = true) := ⟨by decide +kernel⟩
private def C864 : PLift (caseOK 3 1 29 6 = true) := ⟨by decide +kernel⟩
private def C865 : PLift (caseOK 3 1 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH866 : qsR 3 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O835)
    · exact C836.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O851)
    · exact (caseOK_of (q := 29) (e := 4) (by norm_num [PF]) O862)
    · exact C863.down
    · exact C864.down
    · exact C865.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 3 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H867 : PLift ((gtest 1535385600 795830295 || gBB 2 43 1256549299873 1535385600 795830295) = true) := ⟨by decide +kernel⟩
private def H868 : PLift ((gtest 62987366400 32629042095 || gBB 2 43 30647543899 62987366400 32629042095) = true) := ⟨by decide +kernel⟩
private def H869 : PLift ((gtest 2582518579200 1337790725895 || gBB 2 43 747501070 2582518579200 1337790725895) = true) := ⟨by decide +kernel⟩
private def H870 : PLift ((gtest 105883298304000 54849419761695 || gBB 2 43 18231733 105883298304000 54849419761695) = true) := ⟨by decide +kernel⟩
private def H871 : PLift ((gtest 4341215267020800 2248826210229495 || gBB 2 43 444676 4341215267020800 2248826210229495) = true) := ⟨by decide +kernel⟩
private def E872 : PLift (eloop (gBB 2) 3 41 51518521294794 36556800 19410495 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def T873 : PLift (qloop (gBB 2) 3 99984 65 51518521294794 36556800 19410495 = true) := ⟨by decide +kernel⟩
private def S874 : PLift (segQ (gBB 2) 3 51518521294794 36556800 19410495 9 47 = true) := ⟨by decide +kernel⟩
private def S875 : PLift (segQ (gBB 2) 3 51518521294794 36556800 19410495 2 43 = true) := ⟨by decide +kernel⟩
private def S876 : PLift (segQ (gBB 2) 3 51518521294794 36556800 19410495 4 33 = true) := ⟨by decide +kernel⟩
private lemma O877 : gBB 3 33 51518521294794 36556800 19410495 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 51518521294794 36556800 19410495 4 99996 33 S876.down (qloop_seg (gBB 2) 3 51518521294794 36556800 19410495 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 51518521294794) (num := 36556800) (den := 19410495) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 51518521294794) (num := 36556800) (den := 19410495) (n := 99) (pw := 41) (s := 42) H867.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 51518521294794) (num := 36556800) (den := 19410495) (n := 98) (pw := 1681) (s := 1723) H868.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 51518521294794) (num := 36556800) (den := 19410495) (n := 97) (pw := 68921) (s := 70644) H869.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 51518521294794) (num := 36556800) (den := 19410495) (n := 96) (pw := 2825761) (s := 2896405) H870.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 51518521294794) (num := 36556800) (den := 19410495) (n := 95) (pw := 115856201) (s := 118752606) H871.down E872.down)))))) (qloop_seg (gBB 2) 3 51518521294794 36556800 19410495 2 99993 43 S875.down (qloop_seg (gBB 2) 3 51518521294794 36556800 19410495 9 99984 47 S874.down T873.down))))

private def H878 : PLift ((gtest 47644934400 24670739145 || gBB 2 43 40533848383 47644934400 24670739145) = true) := ⟨by decide +kernel⟩
private def H879 : PLift ((gtest 1954576713600 1011500304945 || gBB 2 43 988630448 1954576713600 1011500304945) = true) := ⟨by decide +kernel⟩
private def H880 : PLift ((gtest 80138779660800 41471512502745 || gBB 2 43 24112937 80138779660800 41471512502745) = true) := ⟨by decide +kernel⟩
private def H881 : PLift ((gtest 3285691100496000 1700332012612545 || gBB 2 43 588120 3285691100496000 1700332012612545) = true) := ⟨by decide +kernel⟩
private def E882 : PLift (eloop (gBB 2) 3 41 1661887783703 1134403200 601725345 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T883 : PLift (qloop (gBB 2) 3 99983 67 1661887783703 1134403200 601725345 = true) := ⟨by decide +kernel⟩
private def S884 : PLift (segQ (gBB 2) 3 1661887783703 1134403200 601725345 12 43 = true) := ⟨by decide +kernel⟩
private def S885 : PLift (segQ (gBB 2) 3 1661887783703 1134403200 601725345 4 33 = true) := ⟨by decide +kernel⟩
private lemma O886 : gBB 3 33 1661887783703 1134403200 601725345 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1661887783703 1134403200 601725345 4 99996 33 S885.down (qloop_seg (gBB 2) 3 1661887783703 1134403200 601725345 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1661887783703) (num := 1134403200) (den := 601725345) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1661887783703) (num := 1134403200) (den := 601725345) (n := 99) (pw := 41) (s := 42) H878.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1661887783703) (num := 1134403200) (den := 601725345) (n := 98) (pw := 1681) (s := 1723) H879.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1661887783703) (num := 1134403200) (den := 601725345) (n := 97) (pw := 68921) (s := 70644) H880.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1661887783703) (num := 1134403200) (den := 601725345) (n := 96) (pw := 2825761) (s := 2896405) H881.down E882.down))))) (qloop_seg (gBB 2) 3 1661887783703 1134403200 601725345 12 99983 43 S884.down T883.down)))

private def C887 : PLift (caseOK 3 1 31 3 = true) := ⟨by decide +kernel⟩
private def C888 : PLift (caseOK 3 1 31 4 = true) := ⟨by decide +kernel⟩
private def C889 : PLift (caseOK 3 1 31 5 = true) := ⟨by decide +kernel⟩
private def C890 : PLift (caseOK 3 1 31 6 = true) := ⟨by decide +kernel⟩
private def C891 : PLift (caseOK 3 1 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH892 : qsR 3 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O877)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O886)
    · exact C887.down
    · exact C888.down
    · exact C889.down
    · exact C890.down
    · exact C891.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 3 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS893 : PLift (qsR 3 1 33 4 = true) := ⟨by decide +kernel⟩
private def C894 : PLift (caseOK 3 1 41 1 = true) := ⟨by decide +kernel⟩
private def C895 : PLift (caseOK 3 1 41 2 = true) := ⟨by decide +kernel⟩
private def C896 : PLift (caseOK 3 1 41 3 = true) := ⟨by decide +kernel⟩
private def C897 : PLift (caseOK 3 1 41 4 = true) := ⟨by decide +kernel⟩
private def C898 : PLift (caseOK 3 1 41 5 = true) := ⟨by decide +kernel⟩
private def C899 : PLift (caseOK 3 1 41 6 = true) := ⟨by decide +kernel⟩
private def C900 : PLift (caseOK 3 1 41 7 = true) := ⟨by decide +kernel⟩
private lemma QH901 : qsR 3 1 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 1 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C894.down
    · exact C895.down
    · exact C896.down
    · exact C897.down
    · exact C898.down
    · exact C899.down
    · exact C900.down
  show (smallDiv 41 || (List.range' 1 7).all (fun e => caseOK 3 1 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS902 : PLift (qsR 3 1 43 389 = true) := ⟨by decide +kernel⟩
private def QS903 : PLift (qsR 3 1 821 137 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 3 1 = true) := ⟨box_of XB790.down (qs_cut 533 (qs_split 29 1 532 QH866 (qs_split 31 1 531 QH892 (qs_split 33 4 527 QS893.down (qs_split 41 1 526 QH901 (qs_split 43 389 137 QS902.down QS903.down))))) (by decide +kernel))⟩

private def XB904 : PLift (baseB 3 2 = true) := ⟨by decide +kernel⟩
private def H905 : PLift ((gtest 919257292800 459892858035 || gBB 1 45 2174419503 919257292800 459892858035) = true) := ⟨by decide +kernel⟩
private def T906 : PLift (qloop (gBB 0) 1 96466 7113 50567895 39548955801600 19775392895505 = true) := ⟨by decide +kernel⟩
private def S907 : PLift (segQ (gBB 0) 1 50567895 39548955801600 19775392895505 446 6221 = true) := ⟨by decide +kernel⟩
private def S908 : PLift (segQ (gBB 0) 1 50567895 39548955801600 19775392895505 3088 45 = true) := ⟨by decide +kernel⟩
private lemma O909 : gBB 1 45 50567895 39548955801600 19775392895505 = true :=
  gBB_succ (k := 0) (qloop_seg (gBB 0) 1 50567895 39548955801600 19775392895505 3088 96912 45 S908.down (qloop_seg (gBB 0) 1 50567895 39548955801600 19775392895505 446 96466 6221 S907.down T906.down))

private def H910 : PLift ((gtest 1700625991680000 850341894506715 || gBB 1 45 1175997 1700625991680000 850341894506715) = true) := ⟨by decide +kernel⟩
private def H911 : PLift ((gtest 73126938534451200 36564701463788745 || gBB 1 45 27348 73126938534451200 36564701463788745) = true) := ⟨by decide +kernel⟩
private def E912 : PLift (eloop (gBB 1) 2 43 93500038647 20892211200 10695182745 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def T913 : PLift (qloop (gBB 1) 2 99953 127 93500038647 20892211200 10695182745 = true) := ⟨by decide +kernel⟩
private def S914 : PLift (segQ (gBB 1) 2 93500038647 20892211200 10695182745 30 67 = true) := ⟨by decide +kernel⟩
private def S915 : PLift (segQ (gBB 1) 2 93500038647 20892211200 10695182745 11 45 = true) := ⟨by decide +kernel⟩
private def S916 : PLift (segQ (gBB 1) 2 93500038647 20892211200 10695182745 5 33 = true) := ⟨by decide +kernel⟩
private lemma O917 : gBB 2 33 93500038647 20892211200 10695182745 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 93500038647 20892211200 10695182745 5 99995 33 S916.down (qloop_seg (gBB 1) 2 93500038647 20892211200 10695182745 1 99994 43 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 93500038647) (num := 20892211200) (den := 10695182745) (q := 43) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 93500038647) (num := 20892211200) (den := 10695182745) (n := 99) (pw := 43) (s := 44) H905.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 93500038647) (num := 20892211200) (den := 10695182745) (n := 98) (pw := 1849) (s := 1893) (rec_ok (a := gtest 39548955801600 19775392895505) O909) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 93500038647) (num := 20892211200) (den := 10695182745) (n := 97) (pw := 79507) (s := 81400) H910.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 93500038647) (num := 20892211200) (den := 10695182745) (n := 96) (pw := 3418801) (s := 3500201) H911.down E912.down))))) (qloop_seg (gBB 1) 2 93500038647 20892211200 10695182745 11 99983 45 S915.down (qloop_seg (gBB 1) 2 93500038647 20892211200 10695182745 30 99953 67 S914.down T913.down))))

private def T918 : PLift (qloop (gBB 1) 2 99950 133 3016130278 648311428800 331550665095 = true) := ⟨by decide +kernel⟩
private def S919 : PLift (segQ (gBB 1) 2 3016130278 648311428800 331550665095 33 67 = true) := ⟨by decide +kernel⟩
private def S920 : PLift (segQ (gBB 1) 2 3016130278 648311428800 331550665095 17 33 = true) := ⟨by decide +kernel⟩
private lemma O921 : gBB 2 33 3016130278 648311428800 331550665095 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 3016130278 648311428800 331550665095 17 99983 33 S920.down (qloop_seg (gBB 1) 2 3016130278 648311428800 331550665095 33 99950 67 S919.down T918.down))

private def H922 : PLift ((gtest 20098307174400 10278070617945 || gBB 2 33 97294525 20098307174400 10278070617945) = true) := ⟨by decide +kernel⟩
private def H923 : PLift ((gtest 623048175288000 318620189156295 || gBB 2 33 3138533 623048175288000 318620189156295) = true) := ⟨by decide +kernel⟩
private def H924 : PLift ((gtest 19314494086809600 9877225863845145 || gBB 2 33 101243 19314494086809600 9877225863845145) = true) := ⟨by decide +kernel⟩
private def E925 : PLift (eloop (gBB 2) 3 31 2898501198073 652881600 345005895 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def H926 : PLift ((gtest 24809500800 12765218115 || gBB 2 39 78337870218 24809500800 12765218115) = true) := ⟨by decide +kernel⟩
private def H927 : PLift ((gtest 918604411200 472313070255 || gBB 2 39 2117239735 918604411200 472313070255) = true) := ⟨by decide +kernel⟩
private def H928 : PLift ((gtest 33989016096000 17475583599435 || gBB 2 39 57222695 33989016096000 17475583599435) = true) := ⟨by decide +kernel⟩
private def H929 : PLift ((gtest 1257594248433600 646596593179095 || gBB 2 39 1546559 1257594248433600 646596593179095) = true) := ⟨by decide +kernel⟩
private def E930 : PLift (eloop (gBB 2) 3 37 2898501198073 652881600 345005895 96 69343957 71270178 = true) := ⟨by decide +kernel⟩
private def H931 : PLift ((gtest 27421027200 14145241695 || gBB 2 43 70695151172 27421027200 14145241695) = true) := ⟨by decide +kernel⟩
private def H932 : PLift ((gtest 1124914996800 579954909495 || gBB 2 43 1724271979 1124914996800 579954909495) = true) := ⟨by decide +kernel⟩
private def H933 : PLift ((gtest 46122167750400 23778151289295 || gBB 2 43 42055414 46122167750400 23778151289295) = true) := ⟨by decide +kernel⟩
private def H934 : PLift ((gtest 1891009530648000 974904202861095 || gBB 2 43 1025741 1891009530648000 974904202861095) = true) := ⟨by decide +kernel⟩
private def E935 : PLift (eloop (gBB 2) 3 41 2898501198073 652881600 345005895 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def H936 : PLift ((gtest 28726790400 14835253485 || gBB 2 45 67407004606 28726790400 14835253485) = true) := ⟨by decide +kernel⟩
private def H937 : PLift ((gtest 1235904868800 637915899855 || gBB 2 45 1567604758 1235904868800 637915899855) = true) := ⟨by decide +kernel⟩
private def H938 : PLift ((gtest 53144562240000 27430383693765 || gBB 2 45 36455924 53144562240000 27430383693765) = true) := ⟨by decide +kernel⟩
private def H939 : PLift ((gtest 2285216829201600 1179506498831895 || gBB 2 45 847812 2285216829201600 1179506498831895) = true) := ⟨by decide +kernel⟩
private def E940 : PLift (eloop (gBB 2) 3 43 2898501198073 652881600 345005895 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def T941 : PLift (qloop (gBB 2) 3 99980 71 2898501198073 652881600 345005895 = true) := ⟨by decide +kernel⟩
private def S942 : PLift (segQ (gBB 2) 3 2898501198073 652881600 345005895 6 59 = true) := ⟨by decide +kernel⟩
private def S943 : PLift (segQ (gBB 2) 3 2898501198073 652881600 345005895 7 45 = true) := ⟨by decide +kernel⟩
private def S944 : PLift (segQ (gBB 2) 3 2898501198073 652881600 345005895 1 39 = true) := ⟨by decide +kernel⟩
private def S945 : PLift (segQ (gBB 2) 3 2898501198073 652881600 345005895 2 33 = true) := ⟨by decide +kernel⟩
private lemma O946 : gBB 3 31 2898501198073 652881600 345005895 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2898501198073 652881600 345005895 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2898501198073) (num := 652881600) (den := 345005895) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 20892211200 10695182745) O917) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 648311428800 331550665095) O921) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 97) (pw := 29791) (s := 30784) H922.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 96) (pw := 923521) (s := 954305) H923.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 95) (pw := 28629151) (s := 29583456) H924.down E925.down)))))) (qloop_seg (gBB 2) 3 2898501198073 652881600 345005895 2 99997 33 S945.down (qloop_seg (gBB 2) 3 2898501198073 652881600 345005895 1 99996 37 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2898501198073) (num := 652881600) (den := 345005895) (q := 37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 99) (pw := 37) (s := 38) H926.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 98) (pw := 1369) (s := 1407) H927.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 97) (pw := 50653) (s := 52060) H928.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 37) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 96) (pw := 1874161) (s := 1926221) H929.down E930.down))))) (qloop_seg (gBB 2) 3 2898501198073 652881600 345005895 1 99995 39 S944.down (qloop_seg (gBB 2) 3 2898501198073 652881600 345005895 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2898501198073) (num := 652881600) (den := 345005895) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 99) (pw := 41) (s := 42) H931.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 98) (pw := 1681) (s := 1723) H932.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 97) (pw := 68921) (s := 70644) H933.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 96) (pw := 2825761) (s := 2896405) H934.down E935.down))))) (qloop_seg (gBB 2) 3 2898501198073 652881600 345005895 1 99993 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2898501198073) (num := 652881600) (den := 345005895) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 99) (pw := 43) (s := 44) H936.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 98) (pw := 1849) (s := 1893) H937.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 97) (pw := 79507) (s := 81400) H938.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 2898501198073) (num := 652881600) (den := 345005895) (n := 96) (pw := 3418801) (s := 3500201) H939.down E940.down))))) (qloop_seg (gBB 2) 3 2898501198073 652881600 345005895 7 99986 45 S943.down (qloop_seg (gBB 2) 3 2898501198073 652881600 345005895 6 99980 59 S942.down T941.down))))))))

private def C947 : PLift (caseOK 3 2 29 2 = true) := ⟨by decide +kernel⟩
private def H948 : PLift ((gtest 17591241830400 8994648688545 || gBB 2 33 111177215 17591241830400 8994648688545) = true) := ⟨by decide +kernel⟩
private def H949 : PLift ((gtest 545878223049600 278834109344895 || gBB 2 33 3586361 545878223049600 278834109344895) = true) := ⟨by decide +kernel⟩
private def H950 : PLift ((gtest 16922774640844800 8643857389691745 || gBB 2 33 115689 16922774640844800 8643857389691745) = true) := ⟨by decide +kernel⟩
private def E951 : PLift (eloop (gBB 2) 3 31 3446493695 549726307200 290149957695 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T952 : PLift (qloop (gBB 2) 3 99979 73 3446493695 549726307200 290149957695 = true) := ⟨by decide +kernel⟩
private def S953 : PLift (segQ (gBB 2) 3 3446493695 549726307200 290149957695 7 59 = true) := ⟨by decide +kernel⟩
private def S954 : PLift (segQ (gBB 2) 3 3446493695 549726307200 290149957695 8 43 = true) := ⟨by decide +kernel⟩
private def S955 : PLift (segQ (gBB 2) 3 3446493695 549726307200 290149957695 1 41 = true) := ⟨by decide +kernel⟩
private def S956 : PLift (segQ (gBB 2) 3 3446493695 549726307200 290149957695 4 33 = true) := ⟨by decide +kernel⟩
private lemma O957 : gBB 3 31 3446493695 549726307200 290149957695 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 3446493695 549726307200 290149957695 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 3446493695) (num := 549726307200) (den := 290149957695) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3446493695) (num := 549726307200) (den := 290149957695) (n := 99) (pw := 31) (s := 32) H948.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3446493695) (num := 549726307200) (den := 290149957695) (n := 98) (pw := 961) (s := 993) H949.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 3446493695) (num := 549726307200) (den := 290149957695) (n := 97) (pw := 29791) (s := 30784) H950.down E951.down)))) (qloop_seg (gBB 2) 3 3446493695 549726307200 290149957695 4 99995 33 S956.down (qloop_seg (gBB 2) 3 3446493695 549726307200 290149957695 1 99994 41 S955.down (qloop_seg (gBB 2) 3 3446493695 549726307200 290149957695 8 99986 43 S954.down (qloop_seg (gBB 2) 3 3446493695 549726307200 290149957695 7 99979 59 S953.down T952.down)))))

private def T958 : PLift (qloop (gBB 2) 3 99979 73 118844610 15942084671520 8414348773155 = true) := ⟨by decide +kernel⟩
private def S959 : PLift (segQ (gBB 2) 3 118844610 15942084671520 8414348773155 10 53 = true) := ⟨by decide +kernel⟩
private def S960 : PLift (segQ (gBB 2) 3 118844610 15942084671520 8414348773155 11 31 = true) := ⟨by decide +kernel⟩
private lemma O961 : gBB 3 31 118844610 15942084671520 8414348773155 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 118844610 15942084671520 8414348773155 11 99989 31 S960.down (qloop_seg (gBB 2) 3 118844610 15942084671520 8414348773155 10 99979 53 S959.down T958.down))

private def C962 : PLift (caseOK 3 2 29 5 = true) := ⟨by decide +kernel⟩
private def C963 : PLift (caseOK 3 2 29 6 = true) := ⟨by decide +kernel⟩
private def C964 : PLift (caseOK 3 2 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH965 : qsR 3 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O946)
    · exact C947.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O957)
    · exact (caseOK_of (q := 29) (e := 4) (by norm_num [PF]) O961)
    · exact C962.down
    · exact C963.down
    · exact C964.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 3 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H966 : PLift ((gtest 29249095680 15120775605 || gBB 2 43 66134173677 29249095680 15120775605) = true) := ⟨by decide +kernel⟩
private def H967 : PLift ((gtest 1199909329920 619951799805 || gBB 2 43 1613028626 1199909329920 619951799805) = true) := ⟨by decide +kernel⟩
private def H968 : PLift ((gtest 49196978933760 25418023792005 || gBB 2 43 39342161 49196978933760 25418023792005) = true) := ⟨by decide +kernel⟩
private def H969 : PLift ((gtest 2017076832691200 1042138975472205 || gBB 2 43 959564 2017076832691200 1042138975472205) = true) := ⟨by decide +kernel⟩
private def E970 : PLift (eloop (gBB 2) 3 41 2711501120778 696407040 368799405 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T971 : PLift (qloop (gBB 2) 3 99982 69 2711501120778 696407040 368799405 = true) := ⟨by decide +kernel⟩
private def S972 : PLift (segQ (gBB 2) 3 2711501120778 696407040 368799405 11 47 = true) := ⟨by decide +kernel⟩
private def S973 : PLift (segQ (gBB 2) 3 2711501120778 696407040 368799405 2 43 = true) := ⟨by decide +kernel⟩
private def S974 : PLift (segQ (gBB 2) 3 2711501120778 696407040 368799405 4 33 = true) := ⟨by decide +kernel⟩
private lemma O975 : gBB 3 33 2711501120778 696407040 368799405 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 2711501120778 696407040 368799405 4 99996 33 S974.down (qloop_seg (gBB 2) 3 2711501120778 696407040 368799405 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2711501120778) (num := 696407040) (den := 368799405) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2711501120778) (num := 696407040) (den := 368799405) (n := 99) (pw := 41) (s := 42) H966.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2711501120778) (num := 696407040) (den := 368799405) (n := 98) (pw := 1681) (s := 1723) H967.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2711501120778) (num := 696407040) (den := 368799405) (n := 97) (pw := 68921) (s := 70644) H968.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2711501120778) (num := 696407040) (den := 368799405) (n := 96) (pw := 2825761) (s := 2896405) H969.down E970.down))))) (qloop_seg (gBB 2) 3 2711501120778 696407040 368799405 2 99993 43 S973.down (qloop_seg (gBB 2) 3 2711501120778 696407040 368799405 11 99982 47 S972.down T971.down))))

private def T976 : PLift (qloop (gBB 2) 3 99982 69 87467778089 21610380960 11432781555 = true) := ⟨by decide +kernel⟩
private def S977 : PLift (segQ (gBB 2) 3 87467778089 21610380960 11432781555 8 53 = true) := ⟨by decide +kernel⟩
private def S978 : PLift (segQ (gBB 2) 3 87467778089 21610380960 11432781555 5 43 = true) := ⟨by decide +kernel⟩
private def S979 : PLift (segQ (gBB 2) 3 87467778089 21610380960 11432781555 1 41 = true) := ⟨by decide +kernel⟩
private def S980 : PLift (segQ (gBB 2) 3 87467778089 21610380960 11432781555 4 33 = true) := ⟨by decide +kernel⟩
private lemma O981 : gBB 3 33 87467778089 21610380960 11432781555 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 87467778089 21610380960 11432781555 4 99996 33 S980.down (qloop_seg (gBB 2) 3 87467778089 21610380960 11432781555 1 99995 41 S979.down (qloop_seg (gBB 2) 3 87467778089 21610380960 11432781555 5 99990 43 S978.down (qloop_seg (gBB 2) 3 87467778089 21610380960 11432781555 8 99982 53 S977.down T976.down))))

private def C982 : PLift (caseOK 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C983 : PLift (caseOK 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C984 : PLift (caseOK 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C985 : PLift (caseOK 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C986 : PLift (caseOK 3 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH987 : qsR 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O975)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O981)
    · exact C982.down
    · exact C983.down
    · exact C984.down
    · exact C985.down
    · exact C986.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS988 : PLift (qsR 3 2 33 4 = true) := ⟨by decide +kernel⟩
private def C989 : PLift (caseOK 3 2 41 1 = true) := ⟨by decide +kernel⟩
private def C990 : PLift (caseOK 3 2 41 2 = true) := ⟨by decide +kernel⟩
private def C991 : PLift (caseOK 3 2 41 3 = true) := ⟨by decide +kernel⟩
private def C992 : PLift (caseOK 3 2 41 4 = true) := ⟨by decide +kernel⟩
private def C993 : PLift (caseOK 3 2 41 5 = true) := ⟨by decide +kernel⟩
private def C994 : PLift (caseOK 3 2 41 6 = true) := ⟨by decide +kernel⟩
private def C995 : PLift (caseOK 3 2 41 7 = true) := ⟨by decide +kernel⟩
private lemma QH996 : qsR 3 2 41 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 2 41 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C989.down
    · exact C990.down
    · exact C991.down
    · exact C992.down
    · exact C993.down
    · exact C994.down
    · exact C995.down
  show (smallDiv 41 || (List.range' 1 7).all (fun e => caseOK 3 2 41 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS997 : PLift (qsR 3 2 43 282 = true) := ⟨by decide +kernel⟩
private def X16 : PLift (boxOK 3 2 = true) := ⟨box_of XB904.down (qs_cut 289 (qs_split 29 1 288 QH965 (qs_split 31 1 287 QH987 (qs_split 33 4 283 QS988.down (qs_split 41 1 282 QH996 QS997.down)))) (by decide +kernel))⟩

private def XB998 : PLift (baseB 3 3 = true) := ⟨by decide +kernel⟩
private def T999 : PLift (qloop (gBB 1) 2 99953 127 4921054665 397006848000 203208472155 = true) := ⟨by decide +kernel⟩
private def S1000 : PLift (segQ (gBB 1) 2 4921054665 397006848000 203208472155 27 73 = true) := ⟨by decide +kernel⟩
private def S1001 : PLift (segQ (gBB 1) 2 4921054665 397006848000 203208472155 13 47 = true) := ⟨by decide +kernel⟩
private def S1002 : PLift (segQ (gBB 1) 2 4921054665 397006848000 203208472155 7 33 = true) := ⟨by decide +kernel⟩
private lemma O1003 : gBB 2 33 4921054665 397006848000 203208472155 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 4921054665 397006848000 203208472155 7 99993 33 S1002.down (qloop_seg (gBB 1) 2 4921054665 397006848000 203208472155 13 99980 47 S1001.down (qloop_seg (gBB 1) 2 4921054665 397006848000 203208472155 27 99953 73 S1000.down T999.down)))

private def T1004 : PLift (qloop (gBB 1) 2 99950 133 158743698 12319618752000 6299462636805 = true) := ⟨by decide +kernel⟩
private def S1005 : PLift (segQ (gBB 1) 2 158743698 12319618752000 6299462636805 13 107 = true) := ⟨by decide +kernel⟩
private def S1006 : PLift (segQ (gBB 1) 2 158743698 12319618752000 6299462636805 37 33 = true) := ⟨by decide +kernel⟩
private lemma O1007 : gBB 2 33 158743698 12319618752000 6299462636805 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 158743698 12319618752000 6299462636805 37 99963 33 S1006.down (qloop_seg (gBB 1) 2 158743698 12319618752000 6299462636805 13 99950 107 S1005.down T1004.down))

private def H1008 : PLift ((gtest 381920587776000 195283341740955 || gBB 2 33 5120764 381920587776000 195283341740955) = true) := ⟨by decide +kernel⟩
private def H1009 : PLift ((gtest 11839550627520000 6053783593969605 || gBB 2 33 165185 11839550627520000 6053783593969605) = true) := ⟨by decide +kernel⟩
private def E1010 : PLift (eloop (gBB 2) 3 31 152552694635 12406464000 6555112005 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def H1011 : PLift ((gtest 521071488000 268759592205 || gBB 2 43 3720797430 521071488000 268759592205) = true) := ⟨by decide +kernel⟩
private def H1012 : PLift ((gtest 21376337472000 11019143280405 || gBB 2 43 90751156 21376337472000 11019143280405) = true) := ⟨by decide +kernel⟩
private def H1013 : PLift ((gtest 876442242816000 451784874496605 || gBB 2 43 2213442 876442242816000 451784874496605) = true) := ⟨by decide +kernel⟩
private def E1014 : PLift (eloop (gBB 2) 3 41 152552694635 12406464000 6555112005 97 2825761 2896405 = true) := ⟨by decide +kernel⟩
private def T1015 : PLift (qloop (gBB 2) 3 99980 71 152552694635 12406464000 6555112005 = true) := ⟨by decide +kernel⟩
private def S1016 : PLift (segQ (gBB 2) 3 152552694635 12406464000 6555112005 12 47 = true) := ⟨by decide +kernel⟩
private def S1017 : PLift (segQ (gBB 2) 3 152552694635 12406464000 6555112005 2 43 = true) := ⟨by decide +kernel⟩
private def S1018 : PLift (segQ (gBB 2) 3 152552694635 12406464000 6555112005 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1019 : gBB 3 31 152552694635 12406464000 6555112005 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 152552694635 12406464000 6555112005 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 152552694635) (num := 12406464000) (den := 6555112005) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 152552694635) (num := 12406464000) (den := 6555112005) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 397006848000 203208472155) O1003) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 152552694635) (num := 12406464000) (den := 6555112005) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 12319618752000 6299462636805) O1007) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 152552694635) (num := 12406464000) (den := 6555112005) (n := 97) (pw := 29791) (s := 30784) H1008.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 152552694635) (num := 12406464000) (den := 6555112005) (n := 96) (pw := 923521) (s := 954305) H1009.down E1010.down))))) (qloop_seg (gBB 2) 3 152552694635 12406464000 6555112005 4 99995 33 S1018.down (qloop_seg (gBB 2) 3 152552694635 12406464000 6555112005 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 152552694635) (num := 12406464000) (den := 6555112005) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 152552694635) (num := 12406464000) (den := 6555112005) (n := 99) (pw := 41) (s := 42) H1011.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 152552694635) (num := 12406464000) (den := 6555112005) (n := 98) (pw := 1681) (s := 1723) H1012.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 152552694635) (num := 12406464000) (den := 6555112005) (n := 97) (pw := 68921) (s := 70644) H1013.down E1014.down)))) (qloop_seg (gBB 2) 3 152552694635 12406464000 6555112005 2 99992 43 S1017.down (qloop_seg (gBB 2) 3 152552694635 12406464000 6555112005 12 99980 47 S1016.down T1015.down)))))

private def C1020 : PLift (caseOK 3 3 29 2 = true) := ⟨by decide +kernel⟩
private def T1021 : PLift (qloop (gBB 2) 3 99979 73 181394405 10446242688000 5512849196205 = true) := ⟨by decide +kernel⟩
private def S1022 : PLift (segQ (gBB 2) 3 181394405 10446242688000 5512849196205 13 47 = true) := ⟨by decide +kernel⟩
private def S1023 : PLift (segQ (gBB 2) 3 181394405 10446242688000 5512849196205 8 31 = true) := ⟨by decide +kernel⟩
private lemma O1024 : gBB 3 31 181394405 10446242688000 5512849196205 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 181394405 10446242688000 5512849196205 8 99992 31 S1023.down (qloop_seg (gBB 2) 3 181394405 10446242688000 5512849196205 13 99979 47 S1022.down T1021.down))

private def C1025 : PLift (caseOK 3 3 29 4 = true) := ⟨by decide +kernel⟩
private def C1026 : PLift (caseOK 3 3 29 5 = true) := ⟨by decide +kernel⟩
private def C1027 : PLift (caseOK 3 3 29 6 = true) := ⟨by decide +kernel⟩
private def C1028 : PLift (caseOK 3 3 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1029 : qsR 3 3 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 3 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1019)
    · exact C1020.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O1024)
    · exact C1025.down
    · exact C1026.down
    · exact C1027.down
    · exact C1028.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 3 3 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T1030 : PLift (qloop (gBB 2) 3 99982 69 142710585304 13233561600 7007188695 = true) := ⟨by decide +kernel⟩
private def S1031 : PLift (segQ (gBB 2) 3 142710585304 13233561600 7007188695 8 53 = true) := ⟨by decide +kernel⟩
private def S1032 : PLift (segQ (gBB 2) 3 142710585304 13233561600 7007188695 5 43 = true) := ⟨by decide +kernel⟩
private def S1033 : PLift (segQ (gBB 2) 3 142710585304 13233561600 7007188695 1 41 = true) := ⟨by decide +kernel⟩
private def S1034 : PLift (segQ (gBB 2) 3 142710585304 13233561600 7007188695 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1035 : gBB 3 33 142710585304 13233561600 7007188695 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 142710585304 13233561600 7007188695 4 99996 33 S1034.down (qloop_seg (gBB 2) 3 142710585304 13233561600 7007188695 1 99995 41 S1033.down (qloop_seg (gBB 2) 3 142710585304 13233561600 7007188695 5 99990 43 S1032.down (qloop_seg (gBB 2) 3 142710585304 13233561600 7007188695 8 99982 53 S1031.down T1030.down))))

private def T1036 : PLift (qloop (gBB 2) 3 99982 69 4603567267 410653958400 217222849545 = true) := ⟨by decide +kernel⟩
private def S1037 : PLift (segQ (gBB 2) 3 4603567267 410653958400 217222849545 13 43 = true) := ⟨by decide +kernel⟩
private def S1038 : PLift (segQ (gBB 2) 3 4603567267 410653958400 217222849545 5 33 = true) := ⟨by decide +kernel⟩
private lemma O1039 : gBB 3 33 4603567267 410653958400 217222849545 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 4603567267 410653958400 217222849545 5 99995 33 S1038.down (qloop_seg (gBB 2) 3 4603567267 410653958400 217222849545 13 99982 43 S1037.down T1036.down))

private def C1040 : PLift (caseOK 3 3 31 3 = true) := ⟨by decide +kernel⟩
private def C1041 : PLift (caseOK 3 3 31 4 = true) := ⟨by decide +kernel⟩
private def C1042 : PLift (caseOK 3 3 31 5 = true) := ⟨by decide +kernel⟩
private def C1043 : PLift (caseOK 3 3 31 6 = true) := ⟨by decide +kernel⟩
private def C1044 : PLift (caseOK 3 3 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH1045 : qsR 3 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1035)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O1039)
    · exact C1040.down
    · exact C1041.down
    · exact C1042.down
    · exact C1043.down
    · exact C1044.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 3 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1046 : PLift (qsR 3 3 33 34 = true) := ⟨by decide +kernel⟩
private def QS1047 : PLift (qsR 3 3 101 117 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 3 3 = true) := ⟨box_of XB998.down (qs_cut 153 (qs_split 29 1 152 QH1029 (qs_split 31 1 151 QH1045 (qs_split 33 34 117 QS1046.down QS1047.down))) (by decide +kernel))⟩

private def XB1048 : PLift (baseB 3 4 = true) := ⟨by decide +kernel⟩
private def T1049 : PLift (qloop (gBB 1) 2 99953 127 259002877 7543184947200 3860960970945 = true) := ⟨by decide +kernel⟩
private def S1050 : PLift (segQ (gBB 1) 2 259002877 7543184947200 3860960970945 34 59 = true) := ⟨by decide +kernel⟩
private def S1051 : PLift (segQ (gBB 1) 2 259002877 7543184947200 3860960970945 13 33 = true) := ⟨by decide +kernel⟩
private lemma O1052 : gBB 2 33 259002877 7543184947200 3860960970945 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 259002877 7543184947200 3860960970945 13 99987 33 S1051.down (qloop_seg (gBB 1) 2 259002877 7543184947200 3860960970945 34 99953 59 S1050.down T1049.down))

private def H1053 : PLift ((gtest 234074457892800 119689790099295 || gBB 2 33 8354931 234074457892800 119689790099295) = true) := ⟨by decide +kernel⟩
private def H1054 : PLift ((gtest 7256543919206400 3710383493078145 || gBB 2 33 269513 7256543919206400 3710383493078145) = true) := ⟨by decide +kernel⟩
private def E1055 : PLift (eloop (gBB 2) 3 31 8029089191 235724529600 124547128095 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T1056 : PLift (qloop (gBB 2) 3 99980 71 8029089191 235724529600 124547128095 = true) := ⟨by decide +kernel⟩
private def S1057 : PLift (segQ (gBB 2) 3 8029089191 235724529600 124547128095 14 43 = true) := ⟨by decide +kernel⟩
private def S1058 : PLift (segQ (gBB 2) 3 8029089191 235724529600 124547128095 1 41 = true) := ⟨by decide +kernel⟩
private def S1059 : PLift (segQ (gBB 2) 3 8029089191 235724529600 124547128095 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1060 : gBB 3 31 8029089191 235724529600 124547128095 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 8029089191 235724529600 124547128095 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 8029089191) (num := 235724529600) (den := 124547128095) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 8029089191) (num := 235724529600) (den := 124547128095) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 7543184947200 3860960970945) O1052) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 8029089191) (num := 235724529600) (den := 124547128095) (n := 98) (pw := 961) (s := 993) H1053.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 8029089191) (num := 235724529600) (den := 124547128095) (n := 97) (pw := 29791) (s := 30784) H1054.down E1055.down)))) (qloop_seg (gBB 2) 3 8029089191 235724529600 124547128095 4 99995 33 S1059.down (qloop_seg (gBB 2) 3 8029089191 235724529600 124547128095 1 99994 41 S1058.down (qloop_seg (gBB 2) 3 8029089191 235724529600 124547128095 14 99980 43 S1057.down T1056.down))))

private def C1061 : PLift (caseOK 3 4 29 2 = true) := ⟨by decide +kernel⟩
private def C1062 : PLift (caseOK 3 4 29 3 = true) := ⟨by decide +kernel⟩
private def C1063 : PLift (caseOK 3 4 29 4 = true) := ⟨by decide +kernel⟩
private def C1064 : PLift (caseOK 3 4 29 5 = true) := ⟨by decide +kernel⟩
private def C1065 : PLift (caseOK 3 4 29 6 = true) := ⟨by decide +kernel⟩
private def C1066 : PLift (caseOK 3 4 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1067 : qsR 3 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1060)
    · exact C1061.down
    · exact C1062.down
    · exact C1063.down
    · exact C1064.down
    · exact C1065.down
    · exact C1066.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 3 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T1068 : PLift (qloop (gBB 2) 3 99982 69 7511083437 251439498240 133136585205 = true) := ⟨by decide +kernel⟩
private def S1069 : PLift (segQ (gBB 2) 3 7511083437 251439498240 133136585205 13 43 = true) := ⟨by decide +kernel⟩
private def S1070 : PLift (segQ (gBB 2) 3 7511083437 251439498240 133136585205 5 33 = true) := ⟨by decide +kernel⟩
private lemma O1071 : gBB 3 33 7511083437 251439498240 133136585205 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 7511083437 251439498240 133136585205 5 99995 33 S1070.down (qloop_seg (gBB 2) 3 7511083437 251439498240 133136585205 13 99982 43 S1069.down T1068.down))

private def C1072 : PLift (caseOK 3 4 31 2 = true) := ⟨by decide +kernel⟩
private def C1073 : PLift (caseOK 3 4 31 3 = true) := ⟨by decide +kernel⟩
private def C1074 : PLift (caseOK 3 4 31 4 = true) := ⟨by decide +kernel⟩
private def C1075 : PLift (caseOK 3 4 31 5 = true) := ⟨by decide +kernel⟩
private def C1076 : PLift (caseOK 3 4 31 6 = true) := ⟨by decide +kernel⟩
private def C1077 : PLift (caseOK 3 4 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH1078 : qsR 3 4 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 4 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1071)
    · exact C1072.down
    · exact C1073.down
    · exact C1074.down
    · exact C1075.down
    · exact C1076.down
    · exact C1077.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 3 4 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1079 : PLift (qsR 3 4 33 76 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 3 4 = true) := ⟨box_of XB1048.down (qs_cut 78 (qs_split 29 1 77 QH1067 (qs_split 31 1 76 QH1078 QS1079.down)) (by decide +kernel))⟩

private def XB1080 : PLift (baseB 3 5 = true) := ⟨by decide +kernel⟩
private def T1081 : PLift (qloop (gBB 2) 3 99980 71 422583641 4478767776000 2366395433805 = true) := ⟨by decide +kernel⟩
private def S1082 : PLift (segQ (gBB 2) 3 422583641 4478767776000 2366395433805 14 43 = true) := ⟨by decide +kernel⟩
private def S1083 : PLift (segQ (gBB 2) 3 422583641 4478767776000 2366395433805 6 31 = true) := ⟨by decide +kernel⟩
private lemma O1084 : gBB 3 31 422583641 4478767776000 2366395433805 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 422583641 4478767776000 2366395433805 6 99994 31 S1083.down (qloop_seg (gBB 2) 3 422583641 4478767776000 2366395433805 14 99980 43 S1082.down T1081.down))

private def C1085 : PLift (caseOK 3 5 29 2 = true) := ⟨by decide +kernel⟩
private def C1086 : PLift (caseOK 3 5 29 3 = true) := ⟨by decide +kernel⟩
private def C1087 : PLift (caseOK 3 5 29 4 = true) := ⟨by decide +kernel⟩
private def C1088 : PLift (caseOK 3 5 29 5 = true) := ⟨by decide +kernel⟩
private def C1089 : PLift (caseOK 3 5 29 6 = true) := ⟨by decide +kernel⟩
private def C1090 : PLift (caseOK 3 5 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1091 : qsR 3 5 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 5 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1084)
    · exact C1085.down
    · exact C1086.down
    · exact C1087.down
    · exact C1088.down
    · exact C1089.down
    · exact C1090.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 3 5 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1092 : PLift (qsR 3 5 31 35 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 3 5 = true) := ⟨box_of XB1080.down (qs_cut 36 (qs_split 29 1 35 QH1091 QS1092.down) (by decide +kernel))⟩

private def X20 : PLift (boxOK 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def XB1093 : PLift (baseB 4 1 = true) := ⟨by decide +kernel⟩
private def T1094 : PLift (qloop (gBB 1) 2 99959 115 136653902638 14257612800 7317756615 = true) := ⟨by decide +kernel⟩
private def S1095 : PLift (segQ (gBB 1) 2 136653902638 14257612800 7317756615 31 53 = true) := ⟨by decide +kernel⟩
private def S1096 : PLift (segQ (gBB 1) 2 136653902638 14257612800 7317756615 5 43 = true) := ⟨by decide +kernel⟩
private def S1097 : PLift (segQ (gBB 1) 2 136653902638 14257612800 7317756615 5 33 = true) := ⟨by decide +kernel⟩
private lemma O1098 : gBB 2 33 136653902638 14257612800 7317756615 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 136653902638 14257612800 7317756615 5 99995 33 S1097.down (qloop_seg (gBB 1) 2 136653902638 14257612800 7317756615 5 99990 43 S1096.down (qloop_seg (gBB 1) 2 136653902638 14257612800 7317756615 31 99959 53 S1095.down T1094.down)))

private def T1099 : PLift (qloop (gBB 1) 2 99957 119 4408190407 442431547200 226850455065 = true) := ⟨by decide +kernel⟩
private def S1100 : PLift (segQ (gBB 1) 2 4408190407 442431547200 226850455065 30 59 = true) := ⟨by decide +kernel⟩
private def S1101 : PLift (segQ (gBB 1) 2 4408190407 442431547200 226850455065 8 43 = true) := ⟨by decide +kernel⟩
private def S1102 : PLift (segQ (gBB 1) 2 4408190407 442431547200 226850455065 5 33 = true) := ⟨by decide +kernel⟩
private lemma O1103 : gBB 2 33 4408190407 442431547200 226850455065 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 4408190407 442431547200 226850455065 5 99995 33 S1102.down (qloop_seg (gBB 1) 2 4408190407 442431547200 226850455065 8 99987 43 S1101.down (qloop_seg (gBB 1) 2 4408190407 442431547200 226850455065 30 99957 59 S1100.down T1099.down)))

private def H1104 : PLift ((gtest 13715823513600 7032364107015 || gBB 2 33 142199690 13715823513600 7032364107015) = true) := ⟨by decide +kernel⟩
private def H1105 : PLift ((gtest 425190974472000 218003287317465 || gBB 2 33 4587086 425190974472000 218003287317465) = true) := ⟨by decide +kernel⟩
private def H1106 : PLift ((gtest 13180920654182400 6758101906841415 || gBB 2 33 147970 13180920654182400 6758101906841415) = true) := ⟨by decide +kernel⟩
private def E1107 : PLift (eloop (gBB 2) 3 31 4236270981800 445550400 236056665 95 887503681 917087137 = true) := ⟨by decide +kernel⟩
private def H1108 : PLift ((gtest 18713116800 9678323265 || gBB 2 43 103323682482 18713116800 9678323265) = true) := ⟨by decide +kernel⟩
private def H1109 : PLift ((gtest 767683339200 396811253865 || gBB 2 43 2520089816 767683339200 396811253865) = true) := ⟨by decide +kernel⟩
private def H1110 : PLift ((gtest 31475462457600 16269261408465 || gBB 2 43 61465605 31475462457600 16269261408465) = true) := ⟨by decide +kernel⟩
private def H1111 : PLift ((gtest 1290494406312000 667039717747065 || gBB 2 43 1499161 1290494406312000 667039717747065) = true) := ⟨by decide +kernel⟩
private def E1112 : PLift (eloop (gBB 2) 3 41 4236270981800 445550400 236056665 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def H1113 : PLift ((gtest 19604217600 10150436595 || gBB 2 45 98517929809 19604217600 10150436595) = true) := ⟨by decide +kernel⟩
private def H1114 : PLift ((gtest 843426907200 436468773585 || gBB 2 45 2291114646 843426907200 436468773585) = true) := ⟨by decide +kernel⟩
private def H1115 : PLift ((gtest 36267802560000 18768157264155 || gBB 2 45 53281735 36267802560000 18768157264155) = true) := ⟨by decide +kernel⟩
private def H1116 : PLift ((gtest 1559515955630400 807030762358665 || gBB 2 45 1239110 1559515955630400 807030762358665) = true) := ⟨by decide +kernel⟩
private def E1117 : PLift (eloop (gBB 2) 3 43 4236270981800 445550400 236056665 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def T1118 : PLift (qloop (gBB 2) 3 99982 67 4236270981800 445550400 236056665 = true) := ⟨by decide +kernel⟩
private def S1119 : PLift (segQ (gBB 2) 3 4236270981800 445550400 236056665 11 45 = true) := ⟨by decide +kernel⟩
private def S1120 : PLift (segQ (gBB 2) 3 4236270981800 445550400 236056665 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1121 : gBB 3 31 4236270981800 445550400 236056665 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 4236270981800 445550400 236056665 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 4236270981800) (num := 445550400) (den := 236056665) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 14257612800 7317756615) O1098) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 442431547200 226850455065) O1103) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 97) (pw := 29791) (s := 30784) H1104.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 96) (pw := 923521) (s := 954305) H1105.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 95) (pw := 28629151) (s := 29583456) H1106.down E1107.down)))))) (qloop_seg (gBB 2) 3 4236270981800 445550400 236056665 4 99995 33 S1120.down (qloop_seg (gBB 2) 3 4236270981800 445550400 236056665 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 4236270981800) (num := 445550400) (den := 236056665) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 99) (pw := 41) (s := 42) H1108.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 98) (pw := 1681) (s := 1723) H1109.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 97) (pw := 68921) (s := 70644) H1110.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 96) (pw := 2825761) (s := 2896405) H1111.down E1112.down))))) (qloop_seg (gBB 2) 3 4236270981800 445550400 236056665 1 99993 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 4236270981800) (num := 445550400) (den := 236056665) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 99) (pw := 43) (s := 44) H1113.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 98) (pw := 1849) (s := 1893) H1114.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 97) (pw := 79507) (s := 81400) H1115.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 4236270981800) (num := 445550400) (den := 236056665) (n := 96) (pw := 3418801) (s := 3500201) H1116.down E1117.down))))) (qloop_seg (gBB 2) 3 4236270981800 445550400 236056665 11 99982 45 S1119.down T1118.down)))))

private def C1122 : PLift (caseOK 4 1 29 2 = true) := ⟨by decide +kernel⟩
private def T1123 : PLift (qloop (gBB 1) 2 99957 119 162489777 12004909977600 6154233313215 = true) := ⟨by decide +kernel⟩
private def S1124 : PLift (segQ (gBB 1) 2 162489777 12004909977600 6154233313215 33 53 = true) := ⟨by decide +kernel⟩
private def S1125 : PLift (segQ (gBB 1) 2 162489777 12004909977600 6154233313215 10 33 = true) := ⟨by decide +kernel⟩
private lemma O1126 : gBB 2 33 162489777 12004909977600 6154233313215 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 162489777 12004909977600 6154233313215 10 99990 33 S1125.down (qloop_seg (gBB 1) 2 162489777 12004909977600 6154233313215 33 99957 53 S1124.down T1123.down))

private def H1127 : PLift ((gtest 372527362742400 190781232709665 || gBB 2 33 5241605 372527362742400 190781232709665) = true) := ⟨by decide +kernel⟩
private def H1128 : PLift ((gtest 11548723398451200 5914218213999615 || gBB 2 33 169084 11548723398451200 5914218213999615) = true) := ⟨by decide +kernel⟩
private def E1129 : PLift (eloop (gBB 2) 3 31 5037183093 375153436800 198523655265 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T1130 : PLift (qloop (gBB 2) 3 99981 69 5037183093 375153436800 198523655265 = true) := ⟨by decide +kernel⟩
private def S1131 : PLift (segQ (gBB 2) 3 5037183093 375153436800 198523655265 13 43 = true) := ⟨by decide +kernel⟩
private def S1132 : PLift (segQ (gBB 2) 3 5037183093 375153436800 198523655265 5 33 = true) := ⟨by decide +kernel⟩
private lemma O1133 : gBB 3 31 5037183093 375153436800 198523655265 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 5037183093 375153436800 198523655265 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 5037183093) (num := 375153436800) (den := 198523655265) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 5037183093) (num := 375153436800) (den := 198523655265) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 12004909977600 6154233313215) O1126) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 5037183093) (num := 375153436800) (den := 198523655265) (n := 98) (pw := 961) (s := 993) H1127.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 5037183093) (num := 375153436800) (den := 198523655265) (n := 97) (pw := 29791) (s := 30784) H1128.down E1129.down)))) (qloop_seg (gBB 2) 3 5037183093 375153436800 198523655265 5 99994 33 S1132.down (qloop_seg (gBB 2) 3 5037183093 375153436800 198523655265 13 99981 43 S1131.down T1130.down)))

private def C1134 : PLift (caseOK 4 1 29 4 = true) := ⟨by decide +kernel⟩
private def C1135 : PLift (caseOK 4 1 29 5 = true) := ⟨by decide +kernel⟩
private def C1136 : PLift (caseOK 4 1 29 6 = true) := ⟨by decide +kernel⟩
private def C1137 : PLift (caseOK 4 1 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1138 : qsR 4 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1121)
    · exact C1122.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O1133)
    · exact C1134.down
    · exact C1135.down
    · exact C1136.down
    · exact C1137.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 4 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H1139 : PLift ((gtest 19960657920 10345793835 || gBB 2 43 96657638451 19960657920 10345793835) = true) := ⟨by decide +kernel⟩
private def H1140 : PLift ((gtest 818862228480 424177547235 || gBB 2 43 2357503376 818862228480 424177547235) = true) := ⟨by decide +kernel⟩
private def H1141 : PLift ((gtest 33573826621440 17391279436635 || gBB 2 43 57500082 33573826621440 17391279436635) = true) := ⟨by decide +kernel⟩
private def H1142 : PLift ((gtest 1376527366732800 713042456902035 || gBB 2 43 1402441 1376527366732800 713042456902035) = true) := ⟨by decide +kernel⟩
private def E1143 : PLift (eloop (gBB 2) 3 41 3962963176522 475253760 252336435 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T1144 : PLift (qloop (gBB 2) 3 99984 65 3962963176522 475253760 252336435 = true) := ⟨by decide +kernel⟩
private def S1145 : PLift (segQ (gBB 2) 3 3962963176522 475253760 252336435 6 53 = true) := ⟨by decide +kernel⟩
private def S1146 : PLift (segQ (gBB 2) 3 3962963176522 475253760 252336435 5 43 = true) := ⟨by decide +kernel⟩
private def S1147 : PLift (segQ (gBB 2) 3 3962963176522 475253760 252336435 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1148 : gBB 3 33 3962963176522 475253760 252336435 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 3962963176522 475253760 252336435 4 99996 33 S1147.down (qloop_seg (gBB 2) 3 3962963176522 475253760 252336435 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 3962963176522) (num := 475253760) (den := 252336435) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 3962963176522) (num := 475253760) (den := 252336435) (n := 99) (pw := 41) (s := 42) H1139.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 3962963176522) (num := 475253760) (den := 252336435) (n := 98) (pw := 1681) (s := 1723) H1140.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 3962963176522) (num := 475253760) (den := 252336435) (n := 97) (pw := 68921) (s := 70644) H1141.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 3962963176522) (num := 475253760) (den := 252336435) (n := 96) (pw := 2825761) (s := 2896405) H1142.down E1143.down))))) (qloop_seg (gBB 2) 3 3962963176522 475253760 252336435 5 99990 43 S1146.down (qloop_seg (gBB 2) 3 3962963176522 475253760 252336435 6 99984 53 S1145.down T1144.down))))

private def T1149 : PLift (qloop (gBB 2) 3 99983 67 127837521823 14747718240 7822429485 = true) := ⟨by decide +kernel⟩
private def S1150 : PLift (segQ (gBB 2) 3 127837521823 14747718240 7822429485 12 43 = true) := ⟨by decide +kernel⟩
private def S1151 : PLift (segQ (gBB 2) 3 127837521823 14747718240 7822429485 1 41 = true) := ⟨by decide +kernel⟩
private def S1152 : PLift (segQ (gBB 2) 3 127837521823 14747718240 7822429485 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1153 : gBB 3 33 127837521823 14747718240 7822429485 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 127837521823 14747718240 7822429485 4 99996 33 S1152.down (qloop_seg (gBB 2) 3 127837521823 14747718240 7822429485 1 99995 41 S1151.down (qloop_seg (gBB 2) 3 127837521823 14747718240 7822429485 12 99983 43 S1150.down T1149.down)))

private def C1154 : PLift (caseOK 4 1 31 3 = true) := ⟨by decide +kernel⟩
private def C1155 : PLift (caseOK 4 1 31 4 = true) := ⟨by decide +kernel⟩
private def C1156 : PLift (caseOK 4 1 31 5 = true) := ⟨by decide +kernel⟩
private def C1157 : PLift (caseOK 4 1 31 6 = true) := ⟨by decide +kernel⟩
private def C1158 : PLift (caseOK 4 1 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH1159 : qsR 4 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1148)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O1153)
    · exact C1154.down
    · exact C1155.down
    · exact C1156.down
    · exact C1157.down
    · exact C1158.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 4 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1160 : PLift (qsR 4 1 33 5 = true) := ⟨by decide +kernel⟩
private def QS1161 : PLift (qsR 4 1 43 306 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 4 1 = true) := ⟨box_of XB1093.down (qs_cut 313 (qs_split 29 1 312 QH1138 (qs_split 31 1 311 QH1159 (qs_split 33 5 306 QS1160.down QS1161.down))) (by decide +kernel))⟩

private def XB1162 : PLift (baseB 4 2 = true) := ⟨by decide +kernel⟩
private def H1163 : PLift ((gtest 11950731048960 5978607154455 || gBB 1 45 167263038 11950731048960 5978607154455) = true) := ⟨by decide +kernel⟩
private def H1164 : PLift ((gtest 514153042629120 257080107641565 || gBB 1 45 3889838 514153042629120 257080107641565) = true) := ⟨by decide +kernel⟩
private def H1165 : PLift ((gtest 22108852440576000 11054444628587295 || gBB 1 45 90461 22108852440576000 11054444628587295) = true) := ⟨by decide +kernel⟩
private def H1166 : PLift ((gtest 950680926552291840 475341119029253685 || gBB 1 45 2103 950680926552291840 475341119029253685) = true) := ⟨by decide +kernel⟩
private def E1167 : PLift (eloop (gBB 1) 2 43 7192310665 271607523840 139037375685 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def T1168 : PLift (qloop (gBB 1) 2 99953 127 7192310665 271607523840 139037375685 = true) := ⟨by decide +kernel⟩
private def S1169 : PLift (segQ (gBB 1) 2 7192310665 271607523840 139037375685 27 73 = true) := ⟨by decide +kernel⟩
private def S1170 : PLift (segQ (gBB 1) 2 7192310665 271607523840 139037375685 14 45 = true) := ⟨by decide +kernel⟩
private def S1171 : PLift (segQ (gBB 1) 2 7192310665 271607523840 139037375685 5 33 = true) := ⟨by decide +kernel⟩
private lemma O1172 : gBB 2 33 7192310665 271607523840 139037375685 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 7192310665 271607523840 139037375685 5 99995 33 S1171.down (qloop_seg (gBB 1) 2 7192310665 271607523840 139037375685 1 99994 43 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 7192310665) (num := 271607523840) (den := 139037375685) (q := 43) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 7192310665) (num := 271607523840) (den := 139037375685) (n := 99) (pw := 43) (s := 44) H1163.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 7192310665) (num := 271607523840) (den := 139037375685) (n := 98) (pw := 1849) (s := 1893) H1164.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 7192310665) (num := 271607523840) (den := 139037375685) (n := 97) (pw := 79507) (s := 81400) H1165.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 43) (cap := 7192310665) (num := 271607523840) (den := 139037375685) (n := 96) (pw := 3418801) (s := 3500201) H1166.down E1167.down))))) (qloop_seg (gBB 1) 2 7192310665 271607523840 139037375685 14 99980 45 S1170.down (qloop_seg (gBB 1) 2 7192310665 271607523840 139037375685 27 99953 73 S1169.down T1168.down))))

private def T1173 : PLift (qloop (gBB 1) 2 99950 133 232010021 8428320974160 4310158646235 = true) := ⟨by decide +kernel⟩
private def S1174 : PLift (segQ (gBB 1) 2 232010021 8428320974160 4310158646235 18 97 = true) := ⟨by decide +kernel⟩
private def S1175 : PLift (segQ (gBB 1) 2 232010021 8428320974160 4310158646235 32 33 = true) := ⟨by decide +kernel⟩
private lemma O1176 : gBB 2 33 232010021 8428320974160 4310158646235 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 232010021 8428320974160 4310158646235 32 99968 33 S1175.down (qloop_seg (gBB 1) 2 232010021 8428320974160 4310158646235 18 99950 97 S1174.down T1173.down))

private def H1177 : PLift ((gtest 261286437934080 133614918033285 || gBB 2 33 7484194 261286437934080 133614918033285) = true) := ⟨by decide +kernel⟩
private def H1178 : PLift ((gtest 8099888063691600 4142062459031835 || gBB 2 33 241425 8099888063691600 4142062459031835) = true) := ⟨by decide +kernel⟩
private def E1179 : PLift (eloop (gBB 2) 3 31 222961630621 8487735120 4485076635 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def H1180 : PLift ((gtest 356484875040 183888142035 || gBB 2 43 5438088551 356484875040 183888142035) = true) := ⟨by decide +kernel⟩
private def H1181 : PLift ((gtest 14624367611760 7539413823435 || gBB 2 43 132636306 14624367611760 7539413823435) = true) := ⟨by decide +kernel⟩
private def H1182 : PLift ((gtest 599607559817280 309115966760835 || gBB 2 43 3235031 599607559817280 309115966760835) = true) := ⟨by decide +kernel⟩
private def H1183 : PLift ((gtest 24583918440243600 12673754637194235 || gBB 2 43 78903 24583918440243600 12673754637194235) = true) := ⟨by decide +kernel⟩
private def E1184 : PLift (eloop (gBB 2) 3 41 222961630621 8487735120 4485076635 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T1185 : PLift (qloop (gBB 2) 3 99980 71 222961630621 8487735120 4485076635 = true) := ⟨by decide +kernel⟩
private def S1186 : PLift (segQ (gBB 2) 3 222961630621 8487735120 4485076635 12 47 = true) := ⟨by decide +kernel⟩
private def S1187 : PLift (segQ (gBB 2) 3 222961630621 8487735120 4485076635 2 43 = true) := ⟨by decide +kernel⟩
private def S1188 : PLift (segQ (gBB 2) 3 222961630621 8487735120 4485076635 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1189 : gBB 3 31 222961630621 8487735120 4485076635 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 222961630621 8487735120 4485076635 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 222961630621) (num := 8487735120) (den := 4485076635) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 222961630621) (num := 8487735120) (den := 4485076635) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 271607523840 139037375685) O1172) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 222961630621) (num := 8487735120) (den := 4485076635) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 8428320974160 4310158646235) O1176) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 222961630621) (num := 8487735120) (den := 4485076635) (n := 97) (pw := 29791) (s := 30784) H1177.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 222961630621) (num := 8487735120) (den := 4485076635) (n := 96) (pw := 923521) (s := 954305) H1178.down E1179.down))))) (qloop_seg (gBB 2) 3 222961630621 8487735120 4485076635 4 99995 33 S1188.down (qloop_seg (gBB 2) 3 222961630621 8487735120 4485076635 1 99994 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 222961630621) (num := 8487735120) (den := 4485076635) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 222961630621) (num := 8487735120) (den := 4485076635) (n := 99) (pw := 41) (s := 42) H1180.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 222961630621) (num := 8487735120) (den := 4485076635) (n := 98) (pw := 1681) (s := 1723) H1181.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 222961630621) (num := 8487735120) (den := 4485076635) (n := 97) (pw := 68921) (s := 70644) H1182.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 222961630621) (num := 8487735120) (den := 4485076635) (n := 96) (pw := 2825761) (s := 2896405) H1183.down E1184.down))))) (qloop_seg (gBB 2) 3 222961630621 8487735120 4485076635 2 99992 43 S1187.down (qloop_seg (gBB 2) 3 222961630621 8487735120 4485076635 12 99980 47 S1186.down T1185.down)))))

private def C1190 : PLift (caseOK 4 2 29 2 = true) := ⟨by decide +kernel⟩
private def T1191 : PLift (qloop (gBB 2) 3 99979 73 265114899 7146672971040 3771949450035 = true) := ⟨by decide +kernel⟩
private def S1192 : PLift (segQ (gBB 2) 3 265114899 7146672971040 3771949450035 15 43 = true) := ⟨by decide +kernel⟩
private def S1193 : PLift (segQ (gBB 2) 3 265114899 7146672971040 3771949450035 6 31 = true) := ⟨by decide +kernel⟩
private lemma O1194 : gBB 3 31 265114899 7146672971040 3771949450035 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 265114899 7146672971040 3771949450035 6 99994 31 S1193.down (qloop_seg (gBB 2) 3 265114899 7146672971040 3771949450035 15 99979 43 S1192.down T1191.down))

private def C1195 : PLift (caseOK 4 2 29 4 = true) := ⟨by decide +kernel⟩
private def C1196 : PLift (caseOK 4 2 29 5 = true) := ⟨by decide +kernel⟩
private def C1197 : PLift (caseOK 4 2 29 6 = true) := ⟨by decide +kernel⟩
private def C1198 : PLift (caseOK 4 2 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1199 : qsR 4 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1189)
    · exact C1190.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O1194)
    · exact C1195.down
    · exact C1196.down
    · exact C1197.down
    · exact C1198.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 4 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T1200 : PLift (qloop (gBB 2) 3 99982 69 208577009290 9053584128 4794392265 = true) := ⟨by decide +kernel⟩
private def S1201 : PLift (segQ (gBB 2) 3 208577009290 9053584128 4794392265 8 53 = true) := ⟨by decide +kernel⟩
private def S1202 : PLift (segQ (gBB 2) 3 208577009290 9053584128 4794392265 5 43 = true) := ⟨by decide +kernel⟩
private def S1203 : PLift (segQ (gBB 2) 3 208577009290 9053584128 4794392265 1 41 = true) := ⟨by decide +kernel⟩
private def S1204 : PLift (segQ (gBB 2) 3 208577009290 9053584128 4794392265 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1205 : gBB 3 33 208577009290 9053584128 4794392265 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 208577009290 9053584128 4794392265 4 99996 33 S1204.down (qloop_seg (gBB 2) 3 208577009290 9053584128 4794392265 1 99995 41 S1203.down (qloop_seg (gBB 2) 3 208577009290 9053584128 4794392265 5 99990 43 S1202.down (qloop_seg (gBB 2) 3 208577009290 9053584128 4794392265 8 99982 53 S1201.down T1200.down))))

private def T1206 : PLift (qloop (gBB 2) 3 99982 69 6728290622 280944032472 148626160215 = true) := ⟨by decide +kernel⟩
private def S1207 : PLift (segQ (gBB 2) 3 6728290622 280944032472 148626160215 13 43 = true) := ⟨by decide +kernel⟩
private def S1208 : PLift (segQ (gBB 2) 3 6728290622 280944032472 148626160215 5 33 = true) := ⟨by decide +kernel⟩
private lemma O1209 : gBB 3 33 6728290622 280944032472 148626160215 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 6728290622 280944032472 148626160215 5 99995 33 S1208.down (qloop_seg (gBB 2) 3 6728290622 280944032472 148626160215 13 99982 43 S1207.down T1206.down))

private def C1210 : PLift (caseOK 4 2 31 3 = true) := ⟨by decide +kernel⟩
private def C1211 : PLift (caseOK 4 2 31 4 = true) := ⟨by decide +kernel⟩
private def C1212 : PLift (caseOK 4 2 31 5 = true) := ⟨by decide +kernel⟩
private def C1213 : PLift (caseOK 4 2 31 6 = true) := ⟨by decide +kernel⟩
private def C1214 : PLift (caseOK 4 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH1215 : qsR 4 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1205)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O1209)
    · exact C1210.down
    · exact C1211.down
    · exact C1212.down
    · exact C1213.down
    · exact C1214.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 4 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1216 : PLift (qsR 4 2 33 42 = true) := ⟨by decide +kernel⟩
private def QS1217 : PLift (qsR 4 2 117 122 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 4 2 = true) := ⟨box_of XB1162.down (qs_cut 166 (qs_split 29 1 165 QH1199 (qs_split 31 1 164 QH1215 (qs_split 33 42 122 QS1216.down QS1217.down))) (by decide +kernel))⟩

private def XB1218 : PLift (baseB 4 3 = true) := ⟨by decide +kernel⟩
private def T1219 : PLift (qloop (gBB 1) 2 99953 127 378542666 5161255833600 2641710138015 = true) := ⟨by decide +kernel⟩
private def S1220 : PLift (segQ (gBB 1) 2 378542666 5161255833600 2641710138015 37 53 = true) := ⟨by decide +kernel⟩
private def S1221 : PLift (segQ (gBB 1) 2 378542666 5161255833600 2641710138015 10 33 = true) := ⟨by decide +kernel⟩
private lemma O1222 : gBB 2 33 378542666 5161255833600 2641710138015 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 378542666 5161255833600 2641710138015 10 99990 33 S1221.down (qloop_seg (gBB 1) 2 378542666 5161255833600 2641710138015 37 99953 53 S1220.down T1219.down))

private def H1223 : PLift ((gtest 160160220086400 81893014278465 || gBB 2 33 12211053 160160220086400 81893014278465) = true) := ⟨by decide +kernel⟩
private def H1224 : PLift ((gtest 4965128111923200 2538683442632415 || gBB 2 33 393904 4965128111923200 2538683442632415) = true) := ⟨by decide +kernel⟩
private def E1225 : PLift (eloop (gBB 2) 3 31 11734822664 161289244800 85216456065 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T1226 : PLift (qloop (gBB 2) 3 99980 71 11734822664 161289244800 85216456065 = true) := ⟨by decide +kernel⟩
private def S1227 : PLift (segQ (gBB 2) 3 11734822664 161289244800 85216456065 14 43 = true) := ⟨by decide +kernel⟩
private def S1228 : PLift (segQ (gBB 2) 3 11734822664 161289244800 85216456065 1 41 = true) := ⟨by decide +kernel⟩
private def S1229 : PLift (segQ (gBB 2) 3 11734822664 161289244800 85216456065 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1230 : gBB 3 31 11734822664 161289244800 85216456065 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 11734822664 161289244800 85216456065 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 11734822664) (num := 161289244800) (den := 85216456065) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 11734822664) (num := 161289244800) (den := 85216456065) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 5161255833600 2641710138015) O1222) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 11734822664) (num := 161289244800) (den := 85216456065) (n := 98) (pw := 961) (s := 993) H1223.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 11734822664) (num := 161289244800) (den := 85216456065) (n := 97) (pw := 29791) (s := 30784) H1224.down E1225.down)))) (qloop_seg (gBB 2) 3 11734822664 161289244800 85216456065 4 99995 33 S1229.down (qloop_seg (gBB 2) 3 11734822664 161289244800 85216456065 1 99994 41 S1228.down (qloop_seg (gBB 2) 3 11734822664 161289244800 85216456065 14 99980 43 S1227.down T1226.down))))

private def C1231 : PLift (caseOK 4 3 29 2 = true) := ⟨by decide +kernel⟩
private def C1232 : PLift (caseOK 4 3 29 3 = true) := ⟨by decide +kernel⟩
private def C1233 : PLift (caseOK 4 3 29 4 = true) := ⟨by decide +kernel⟩
private def C1234 : PLift (caseOK 4 3 29 5 = true) := ⟨by decide +kernel⟩
private def C1235 : PLift (caseOK 4 3 29 6 = true) := ⟨by decide +kernel⟩
private def C1236 : PLift (caseOK 4 3 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1237 : qsR 4 3 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 3 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1230)
    · exact C1231.down
    · exact C1232.down
    · exact C1233.down
    · exact C1234.down
    · exact C1235.down
    · exact C1236.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 4 3 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T1238 : PLift (qloop (gBB 2) 3 99982 69 10977737331 172041861120 91093453035 = true) := ⟨by decide +kernel⟩
private def S1239 : PLift (segQ (gBB 2) 3 10977737331 172041861120 91093453035 13 43 = true) := ⟨by decide +kernel⟩
private def S1240 : PLift (segQ (gBB 2) 3 10977737331 172041861120 91093453035 5 33 = true) := ⟨by decide +kernel⟩
private lemma O1241 : gBB 3 33 10977737331 172041861120 91093453035 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 10977737331 172041861120 91093453035 5 99995 33 S1240.down (qloop_seg (gBB 2) 3 10977737331 172041861120 91093453035 13 99982 43 S1239.down T1238.down))

private def C1242 : PLift (caseOK 4 3 31 2 = true) := ⟨by decide +kernel⟩
private def C1243 : PLift (caseOK 4 3 31 3 = true) := ⟨by decide +kernel⟩
private def C1244 : PLift (caseOK 4 3 31 4 = true) := ⟨by decide +kernel⟩
private def C1245 : PLift (caseOK 4 3 31 5 = true) := ⟨by decide +kernel⟩
private def C1246 : PLift (caseOK 4 3 31 6 = true) := ⟨by decide +kernel⟩
private def C1247 : PLift (caseOK 4 3 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH1248 : qsR 4 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1241)
    · exact C1242.down
    · exact C1243.down
    · exact C1244.down
    · exact C1245.down
    · exact C1246.down
    · exact C1247.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 4 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1249 : PLift (qsR 4 3 33 83 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 4 3 = true) := ⟨box_of XB1218.down (qs_cut 85 (qs_split 29 1 84 QH1237 (qs_split 31 1 83 QH1248 QS1249.down)) (by decide +kernel))⟩

private def XB1250 : PLift (baseB 4 4 = true) := ⟨by decide +kernel⟩
private def T1251 : PLift (qloop (gBB 2) 3 99980 71 617622245 3064517928720 1619112665235 = true) := ⟨by decide +kernel⟩
private def S1252 : PLift (segQ (gBB 2) 3 617622245 3064517928720 1619112665235 15 41 = true) := ⟨by decide +kernel⟩
private def S1253 : PLift (segQ (gBB 2) 3 617622245 3064517928720 1619112665235 5 31 = true) := ⟨by decide +kernel⟩
private lemma O1254 : gBB 3 31 617622245 3064517928720 1619112665235 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 617622245 3064517928720 1619112665235 5 99995 31 S1253.down (qloop_seg (gBB 2) 3 617622245 3064517928720 1619112665235 15 99980 41 S1252.down T1251.down))

private def C1255 : PLift (caseOK 4 4 29 2 = true) := ⟨by decide +kernel⟩
private def C1256 : PLift (caseOK 4 4 29 3 = true) := ⟨by decide +kernel⟩
private def C1257 : PLift (caseOK 4 4 29 4 = true) := ⟨by decide +kernel⟩
private def C1258 : PLift (caseOK 4 4 29 5 = true) := ⟨by decide +kernel⟩
private def C1259 : PLift (caseOK 4 4 29 6 = true) := ⟨by decide +kernel⟩
private def C1260 : PLift (caseOK 4 4 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1261 : qsR 4 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1254)
    · exact C1255.down
    · exact C1256.down
    · exact C1257.down
    · exact C1258.down
    · exact C1259.down
    · exact C1260.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 4 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1262 : PLift (qsR 4 4 31 39 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 4 4 = true) := ⟨box_of XB1250.down (qs_cut 40 (qs_split 29 1 39 QH1261 QS1262.down) (by decide +kernel))⟩

private def XB1263 : PLift (baseB 4 5 = true) := ⟨by decide +kernel⟩
private def QS1264 : PLift (qsR 4 5 29 8 = true) := ⟨by decide +kernel⟩
private def QS1265 : PLift (qsR 4 5 45 7 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 4 5 = true) := ⟨box_of XB1263.down (qs_cut 15 (qs_split 29 8 7 QS1264.down QS1265.down) (by decide +kernel))⟩

private def X26 : PLift (boxOK 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB1266 : PLift (baseB 5 1 = true) := ⟨by decide +kernel⟩
private def T1267 : PLift (qloop (gBB 1) 2 99959 115 10511838664 185349427200 95130835995 = true) := ⟨by decide +kernel⟩
private def S1268 : PLift (segQ (gBB 1) 2 10511838664 185349427200 95130835995 34 47 = true) := ⟨by decide +kernel⟩
private def S1269 : PLift (segQ (gBB 1) 2 10511838664 185349427200 95130835995 7 33 = true) := ⟨by decide +kernel⟩
private lemma O1270 : gBB 2 33 10511838664 185349427200 95130835995 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 10511838664 185349427200 95130835995 7 99993 33 S1269.down (qloop_seg (gBB 1) 2 10511838664 185349427200 95130835995 34 99959 47 S1268.down T1267.down))

private def T1271 : PLift (qloop (gBB 1) 2 99957 119 339091569 5751624412800 2949055915845 = true) := ⟨by decide +kernel⟩
private def S1272 : PLift (segQ (gBB 1) 2 339091569 5751624412800 2949055915845 33 53 = true) := ⟨by decide +kernel⟩
private def S1273 : PLift (segQ (gBB 1) 2 339091569 5751624412800 2949055915845 10 33 = true) := ⟨by decide +kernel⟩
private lemma O1274 : gBB 2 33 339091569 5751624412800 2949055915845 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 339091569 5751624412800 2949055915845 10 99990 33 S1273.down (qloop_seg (gBB 1) 2 339091569 5751624412800 2949055915845 33 99957 53 S1272.down T1271.down))

private def H1275 : PLift ((gtest 178306148966400 91420733391195 || gBB 2 33 10938437 178306148966400 91420733391195) = true) := ⟨by decide +kernel⟩
private def H1276 : PLift ((gtest 5527496410128000 2834042735127045 || gBB 2 33 352852 5527496410128000 2834042735127045) = true) := ⟨by decide +kernel⟩
private def E1277 : PLift (eloop (gBB 2) 3 31 325866998600 5792169600 3068736645 96 28629151 29583456 = true) := ⟨by decide +kernel⟩
private def T1278 : PLift (qloop (gBB 2) 3 99982 67 325866998600 5792169600 3068736645 = true) := ⟨by decide +kernel⟩
private def S1279 : PLift (segQ (gBB 2) 3 325866998600 5792169600 3068736645 7 53 = true) := ⟨by decide +kernel⟩
private def S1280 : PLift (segQ (gBB 2) 3 325866998600 5792169600 3068736645 5 43 = true) := ⟨by decide +kernel⟩
private def S1281 : PLift (segQ (gBB 2) 3 325866998600 5792169600 3068736645 1 41 = true) := ⟨by decide +kernel⟩
private def S1282 : PLift (segQ (gBB 2) 3 325866998600 5792169600 3068736645 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1283 : gBB 3 31 325866998600 5792169600 3068736645 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 325866998600 5792169600 3068736645 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 325866998600) (num := 5792169600) (den := 3068736645) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 325866998600) (num := 5792169600) (den := 3068736645) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 185349427200 95130835995) O1270) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 325866998600) (num := 5792169600) (den := 3068736645) (n := 98) (pw := 961) (s := 993) (rec_ok (a := gtest 5751624412800 2949055915845) O1274) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 325866998600) (num := 5792169600) (den := 3068736645) (n := 97) (pw := 29791) (s := 30784) H1275.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 325866998600) (num := 5792169600) (den := 3068736645) (n := 96) (pw := 923521) (s := 954305) H1276.down E1277.down))))) (qloop_seg (gBB 2) 3 325866998600 5792169600 3068736645 4 99995 33 S1282.down (qloop_seg (gBB 2) 3 325866998600 5792169600 3068736645 1 99994 41 S1281.down (qloop_seg (gBB 2) 3 325866998600 5792169600 3068736645 5 99989 43 S1280.down (qloop_seg (gBB 2) 3 325866998600 5792169600 3068736645 7 99982 53 S1279.down T1278.down)))))

private def C1284 : PLift (caseOK 5 1 29 2 = true) := ⟨by decide +kernel⟩
private def T1285 : PLift (qloop (gBB 2) 3 99981 69 387475622 4877006803200 2580807518445 = true) := ⟨by decide +kernel⟩
private def S1286 : PLift (segQ (gBB 2) 3 387475622 4877006803200 2580807518445 13 43 = true) := ⟨by decide +kernel⟩
private def S1287 : PLift (segQ (gBB 2) 3 387475622 4877006803200 2580807518445 6 31 = true) := ⟨by decide +kernel⟩
private lemma O1288 : gBB 3 31 387475622 4877006803200 2580807518445 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 387475622 4877006803200 2580807518445 6 99994 31 S1287.down (qloop_seg (gBB 2) 3 387475622 4877006803200 2580807518445 13 99981 43 S1286.down T1285.down))

private def C1289 : PLift (caseOK 5 1 29 4 = true) := ⟨by decide +kernel⟩
private def C1290 : PLift (caseOK 5 1 29 5 = true) := ⟨by decide +kernel⟩
private def C1291 : PLift (caseOK 5 1 29 6 = true) := ⟨by decide +kernel⟩
private def C1292 : PLift (caseOK 5 1 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1293 : qsR 5 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 5 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1283)
    · exact C1284.down
    · exact (caseOK_of (q := 29) (e := 3) (by norm_num [PF]) O1288)
    · exact C1289.down
    · exact C1290.down
    · exact C1291.down
    · exact C1292.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 5 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T1294 : PLift (qloop (gBB 2) 3 99984 65 304843321270 6178314240 3280373655 = true) := ⟨by decide +kernel⟩
private def S1295 : PLift (segQ (gBB 2) 3 304843321270 6178314240 3280373655 11 43 = true) := ⟨by decide +kernel⟩
private def S1296 : PLift (segQ (gBB 2) 3 304843321270 6178314240 3280373655 1 41 = true) := ⟨by decide +kernel⟩
private def S1297 : PLift (segQ (gBB 2) 3 304843321270 6178314240 3280373655 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1298 : gBB 3 33 304843321270 6178314240 3280373655 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 304843321270 6178314240 3280373655 4 99996 33 S1297.down (qloop_seg (gBB 2) 3 304843321270 6178314240 3280373655 1 99995 41 S1296.down (qloop_seg (gBB 2) 3 304843321270 6178314240 3280373655 11 99984 43 S1295.down T1294.down)))

private def T1299 : PLift (qloop (gBB 2) 3 99983 67 9833655524 191720813760 101691583305 = true) := ⟨by decide +kernel⟩
private def S1300 : PLift (segQ (gBB 2) 3 9833655524 191720813760 101691583305 10 47 = true) := ⟨by decide +kernel⟩
private def S1301 : PLift (segQ (gBB 2) 3 9833655524 191720813760 101691583305 7 33 = true) := ⟨by decide +kernel⟩
private lemma O1302 : gBB 3 33 9833655524 191720813760 101691583305 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 9833655524 191720813760 101691583305 7 99993 33 S1301.down (qloop_seg (gBB 2) 3 9833655524 191720813760 101691583305 10 99983 47 S1300.down T1299.down))

private def C1303 : PLift (caseOK 5 1 31 3 = true) := ⟨by decide +kernel⟩
private def C1304 : PLift (caseOK 5 1 31 4 = true) := ⟨by decide +kernel⟩
private def C1305 : PLift (caseOK 5 1 31 5 = true) := ⟨by decide +kernel⟩
private def C1306 : PLift (caseOK 5 1 31 6 = true) := ⟨by decide +kernel⟩
private def C1307 : PLift (caseOK 5 1 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH1308 : qsR 5 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 5 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1298)
    · exact (caseOK_of (q := 31) (e := 2) (by norm_num [PF]) O1302)
    · exact C1303.down
    · exact C1304.down
    · exact C1305.down
    · exact C1306.down
    · exact C1307.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 5 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1309 : PLift (qsR 5 1 33 179 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 5 1 = true) := ⟨box_of XB1266.down (qs_cut 181 (qs_split 29 1 180 QH1293 (qs_split 31 1 179 QH1308 QS1309.down)) (by decide +kernel))⟩

private def XB1310 : PLift (baseB 5 2 = true) := ⟨by decide +kernel⟩
private def T1311 : PLift (qloop (gBB 1) 2 99953 127 553254666 3530906588160 1807485883905 = true) := ⟨by decide +kernel⟩
private def S1312 : PLift (segQ (gBB 1) 2 553254666 3530906588160 1807485883905 9 109 = true) := ⟨by decide +kernel⟩
private def S1313 : PLift (segQ (gBB 1) 2 553254666 3530906588160 1807485883905 31 47 = true) := ⟨by decide +kernel⟩
private def S1314 : PLift (segQ (gBB 1) 2 553254666 3530906588160 1807485883905 7 33 = true) := ⟨by decide +kernel⟩
private lemma O1315 : gBB 2 33 553254666 3530906588160 1807485883905 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 553254666 3530906588160 1807485883905 7 99993 33 S1314.down (qloop_seg (gBB 1) 2 553254666 3530906588160 1807485883905 31 99962 47 S1313.down (qloop_seg (gBB 1) 2 553254666 3530906588160 1807485883905 9 99953 109 S1312.down T1311.down)))

private def H1316 : PLift ((gtest 109568445063840 56032062401055 || gBB 2 33 17846924 109568445063840 56032062401055) = true) := ⟨by decide +kernel⟩
private def H1317 : PLift ((gtest 3396732137809920 1736993934432705 || gBB 2 33 575707 3396732137809920 1736993934432705) = true) := ⟨by decide +kernel⟩
private def E1318 : PLift (eloop (gBB 2) 3 31 17150894663 110340830880 58305996255 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T1319 : PLift (qloop (gBB 2) 3 99980 71 17150894663 110340830880 58305996255 = true) := ⟨by decide +kernel⟩
private def S1320 : PLift (segQ (gBB 2) 3 17150894663 110340830880 58305996255 14 43 = true) := ⟨by decide +kernel⟩
private def S1321 : PLift (segQ (gBB 2) 3 17150894663 110340830880 58305996255 1 41 = true) := ⟨by decide +kernel⟩
private def S1322 : PLift (segQ (gBB 2) 3 17150894663 110340830880 58305996255 4 33 = true) := ⟨by decide +kernel⟩
private lemma O1323 : gBB 3 31 17150894663 110340830880 58305996255 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 17150894663 110340830880 58305996255 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 17150894663) (num := 110340830880) (den := 58305996255) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 17150894663) (num := 110340830880) (den := 58305996255) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 3530906588160 1807485883905) O1315) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 17150894663) (num := 110340830880) (den := 58305996255) (n := 98) (pw := 961) (s := 993) H1316.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 17150894663) (num := 110340830880) (den := 58305996255) (n := 97) (pw := 29791) (s := 30784) H1317.down E1318.down)))) (qloop_seg (gBB 2) 3 17150894663 110340830880 58305996255 4 99995 33 S1322.down (qloop_seg (gBB 2) 3 17150894663 110340830880 58305996255 1 99994 41 S1321.down (qloop_seg (gBB 2) 3 17150894663 110340830880 58305996255 14 99980 43 S1320.down T1319.down))))

private def C1324 : PLift (caseOK 5 2 29 2 = true) := ⟨by decide +kernel⟩
private def C1325 : PLift (caseOK 5 2 29 3 = true) := ⟨by decide +kernel⟩
private def C1326 : PLift (caseOK 5 2 29 4 = true) := ⟨by decide +kernel⟩
private def C1327 : PLift (caseOK 5 2 29 5 = true) := ⟨by decide +kernel⟩
private def C1328 : PLift (caseOK 5 2 29 6 = true) := ⟨by decide +kernel⟩
private def C1329 : PLift (caseOK 5 2 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1330 : qsR 5 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 5 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1323)
    · exact C1324.down
    · exact C1325.down
    · exact C1326.down
    · exact C1327.down
    · exact C1328.down
    · exact C1329.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 5 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T1331 : PLift (qloop (gBB 2) 3 99982 69 16044385330 117696886272 62327099445 = true) := ⟨by decide +kernel⟩
private def S1332 : PLift (segQ (gBB 2) 3 16044385330 117696886272 62327099445 13 43 = true) := ⟨by decide +kernel⟩
private def S1333 : PLift (segQ (gBB 2) 3 16044385330 117696886272 62327099445 5 33 = true) := ⟨by decide +kernel⟩
private lemma O1334 : gBB 3 33 16044385330 117696886272 62327099445 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 16044385330 117696886272 62327099445 5 99995 33 S1333.down (qloop_seg (gBB 2) 3 16044385330 117696886272 62327099445 13 99982 43 S1332.down T1331.down))

private def C1335 : PLift (caseOK 5 2 31 2 = true) := ⟨by decide +kernel⟩
private def C1336 : PLift (caseOK 5 2 31 3 = true) := ⟨by decide +kernel⟩
private def C1337 : PLift (caseOK 5 2 31 4 = true) := ⟨by decide +kernel⟩
private def C1338 : PLift (caseOK 5 2 31 5 = true) := ⟨by decide +kernel⟩
private def C1339 : PLift (caseOK 5 2 31 6 = true) := ⟨by decide +kernel⟩
private def C1340 : PLift (caseOK 5 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH1341 : qsR 5 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 5 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1334)
    · exact C1335.down
    · exact C1336.down
    · exact C1337.down
    · exact C1338.down
    · exact C1339.down
    · exact C1340.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 5 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1342 : PLift (qsR 5 2 33 91 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 5 2 = true) := ⟨box_of XB1310.down (qs_cut 93 (qs_split 29 1 92 QH1330 (qs_split 31 1 91 QH1341 QS1342.down)) (by decide +kernel))⟩

private def XB1343 : PLift (baseB 5 3 = true) := ⟨by decide +kernel⟩
private def T1344 : PLift (qloop (gBB 2) 3 99980 71 902678666 2096765395200 1107813928845 = true) := ⟨by decide +kernel⟩
private def S1345 : PLift (segQ (gBB 2) 3 902678666 2096765395200 1107813928845 15 41 = true) := ⟨by decide +kernel⟩
private def S1346 : PLift (segQ (gBB 2) 3 902678666 2096765395200 1107813928845 5 31 = true) := ⟨by decide +kernel⟩
private lemma O1347 : gBB 3 31 902678666 2096765395200 1107813928845 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 902678666 2096765395200 1107813928845 5 99995 31 S1346.down (qloop_seg (gBB 2) 3 902678666 2096765395200 1107813928845 15 99980 41 S1345.down T1344.down))

private def C1348 : PLift (caseOK 5 3 29 2 = true) := ⟨by decide +kernel⟩
private def C1349 : PLift (caseOK 5 3 29 3 = true) := ⟨by decide +kernel⟩
private def C1350 : PLift (caseOK 5 3 29 4 = true) := ⟨by decide +kernel⟩
private def C1351 : PLift (caseOK 5 3 29 5 = true) := ⟨by decide +kernel⟩
private def C1352 : PLift (caseOK 5 3 29 6 = true) := ⟨by decide +kernel⟩
private def C1353 : PLift (caseOK 5 3 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1354 : qsR 5 3 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 5 3 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1347)
    · exact C1348.down
    · exact C1349.down
    · exact C1350.down
    · exact C1351.down
    · exact C1352.down
    · exact C1353.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 5 3 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1355 : PLift (qsR 5 3 31 5 = true) := ⟨by decide +kernel⟩
private def QS1356 : PLift (qsR 5 3 41 39 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 5 3 = true) := ⟨box_of XB1343.down (qs_cut 45 (qs_split 29 1 44 QH1354 (qs_split 31 5 39 QS1355.down QS1356.down)) (by decide +kernel))⟩

private def XB1357 : PLift (baseB 5 4 = true) := ⟨by decide +kernel⟩
private def QS1358 : PLift (qsR 5 4 29 1 = true) := ⟨by decide +kernel⟩
private def QS1359 : PLift (qsR 5 4 31 17 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 5 4 = true) := ⟨box_of XB1357.down (qs_cut 18 (qs_split 29 1 17 QS1358.down QS1359.down) (by decide +kernel))⟩

private def X31 : PLift (boxOK 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB1360 : PLift (baseB 6 1 = true) := ⟨by decide +kernel⟩
private def T1361 : PLift (qloop (gBB 1) 2 99959 115 808602974 2409543014400 1236700867935 = true) := ⟨by decide +kernel⟩
private def S1362 : PLift (segQ (gBB 1) 2 808602974 2409543014400 1236700867935 28 59 = true) := ⟨by decide +kernel⟩
private def S1363 : PLift (segQ (gBB 1) 2 808602974 2409543014400 1236700867935 13 33 = true) := ⟨by decide +kernel⟩
private lemma O1364 : gBB 2 33 808602974 2409543014400 1236700867935 = true :=
  gBB_succ (k := 1) (qloop_seg (gBB 1) 2 808602974 2409543014400 1236700867935 13 99987 33 S1363.down (qloop_seg (gBB 1) 2 808602974 2409543014400 1236700867935 28 99959 59 S1362.down T1361.down))

private def H1365 : PLift ((gtest 74771131665600 38337726905985 || gBB 2 33 26083966 74771131665600 38337726905985) = true) := ⟨by decide +kernel⟩
private def H1366 : PLift ((gtest 2317980379852800 1188469534085535 || gBB 2 33 841418 2317980379852800 1188469534085535) = true) := ⟨by decide +kernel⟩
private def E1367 : PLift (eloop (gBB 2) 3 31 25066692200 75298219200 39893576385 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T1368 : PLift (qloop (gBB 2) 3 99982 67 25066692200 75298219200 39893576385 = true) := ⟨by decide +kernel⟩
private def S1369 : PLift (segQ (gBB 2) 3 25066692200 75298219200 39893576385 12 43 = true) := ⟨by decide +kernel⟩
private def S1370 : PLift (segQ (gBB 2) 3 25066692200 75298219200 39893576385 5 33 = true) := ⟨by decide +kernel⟩
private lemma O1371 : gBB 3 31 25066692200 75298219200 39893576385 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 25066692200 75298219200 39893576385 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 25066692200) (num := 75298219200) (den := 39893576385) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25066692200) (num := 75298219200) (den := 39893576385) (n := 99) (pw := 31) (s := 32) (rec_ok (a := gtest 2409543014400 1236700867935) O1364) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25066692200) (num := 75298219200) (den := 39893576385) (n := 98) (pw := 961) (s := 993) H1365.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 25066692200) (num := 75298219200) (den := 39893576385) (n := 97) (pw := 29791) (s := 30784) H1366.down E1367.down)))) (qloop_seg (gBB 2) 3 25066692200 75298219200 39893576385 5 99994 33 S1370.down (qloop_seg (gBB 2) 3 25066692200 75298219200 39893576385 12 99982 43 S1369.down T1368.down)))

private def C1372 : PLift (caseOK 6 1 29 2 = true) := ⟨by decide +kernel⟩
private def C1373 : PLift (caseOK 6 1 29 3 = true) := ⟨by decide +kernel⟩
private def C1374 : PLift (caseOK 6 1 29 4 = true) := ⟨by decide +kernel⟩
private def C1375 : PLift (caseOK 6 1 29 5 = true) := ⟨by decide +kernel⟩
private def C1376 : PLift (caseOK 6 1 29 6 = true) := ⟨by decide +kernel⟩
private def C1377 : PLift (caseOK 6 1 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1378 : qsR 6 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1371)
    · exact C1372.down
    · exact C1373.down
    · exact C1374.down
    · exact C1375.down
    · exact C1376.down
    · exact C1377.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 6 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T1379 : PLift (qloop (gBB 2) 3 99984 65 23449486251 80318100480 42644857515 = true) := ⟨by decide +kernel⟩
private def S1380 : PLift (segQ (gBB 2) 3 23449486251 80318100480 42644857515 9 47 = true) := ⟨by decide +kernel⟩
private def S1381 : PLift (segQ (gBB 2) 3 23449486251 80318100480 42644857515 7 33 = true) := ⟨by decide +kernel⟩
private lemma O1382 : gBB 3 33 23449486251 80318100480 42644857515 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 23449486251 80318100480 42644857515 7 99993 33 S1381.down (qloop_seg (gBB 2) 3 23449486251 80318100480 42644857515 9 99984 47 S1380.down T1379.down))

private def C1383 : PLift (caseOK 6 1 31 2 = true) := ⟨by decide +kernel⟩
private def C1384 : PLift (caseOK 6 1 31 3 = true) := ⟨by decide +kernel⟩
private def C1385 : PLift (caseOK 6 1 31 4 = true) := ⟨by decide +kernel⟩
private def C1386 : PLift (caseOK 6 1 31 5 = true) := ⟨by decide +kernel⟩
private def C1387 : PLift (caseOK 6 1 31 6 = true) := ⟨by decide +kernel⟩
private def C1388 : PLift (caseOK 6 1 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH1389 : qsR 6 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) (by norm_num [PF]) O1382)
    · exact C1383.down
    · exact C1384.down
    · exact C1385.down
    · exact C1386.down
    · exact C1387.down
    · exact C1388.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 6 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1390 : PLift (qsR 6 1 33 100 = true) := ⟨by decide +kernel⟩
private def X32 : PLift (boxOK 6 1 = true) := ⟨box_of XB1360.down (qs_cut 102 (qs_split 29 1 101 QH1378 (qs_split 31 1 100 QH1389 QS1390.down)) (by decide +kernel))⟩

private def XB1391 : PLift (baseB 6 2 = true) := ⟨by decide +kernel⟩
private def H1392 : PLift ((gtest 45901794424320 23497316490765 || gBB 2 33 42558051 45901794424320 23497316490765) = true) := ⟨by decide +kernel⟩
private def H1393 : PLift ((gtest 1424390058229680 728416811213715 || gBB 2 33 1372840 1424390058229680 728416811213715) = true) := ⟨by decide +kernel⟩
private def H1394 : PLift ((gtest 44157526236195840 22580921147625165 || gBB 2 33 44285 44157526236195840 22580921147625165) = true) := ⟨by decide +kernel⟩
private def E1395 : PLift (eloop (gBB 2) 3 31 1319299589 1434431075760 757977951315 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T1396 : PLift (qloop (gBB 2) 3 99980 71 1319299589 1434431075760 757977951315 = true) := ⟨by decide +kernel⟩
private def S1397 : PLift (segQ (gBB 2) 3 1319299589 1434431075760 757977951315 12 47 = true) := ⟨by decide +kernel⟩
private def S1398 : PLift (segQ (gBB 2) 3 1319299589 1434431075760 757977951315 7 33 = true) := ⟨by decide +kernel⟩
private lemma O1399 : gBB 3 31 1319299589 1434431075760 757977951315 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1319299589 1434431075760 757977951315 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1319299589) (num := 1434431075760) (den := 757977951315) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1319299589) (num := 1434431075760) (den := 757977951315) (n := 99) (pw := 31) (s := 32) H1392.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1319299589) (num := 1434431075760) (den := 757977951315) (n := 98) (pw := 961) (s := 993) H1393.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1319299589) (num := 1434431075760) (den := 757977951315) (n := 97) (pw := 29791) (s := 30784) H1394.down E1395.down)))) (qloop_seg (gBB 2) 3 1319299589 1434431075760 757977951315 7 99992 33 S1398.down (qloop_seg (gBB 2) 3 1319299589 1434431075760 757977951315 12 99980 47 S1397.down T1396.down)))

private def C1400 : PLift (caseOK 6 2 29 2 = true) := ⟨by decide +kernel⟩
private def C1401 : PLift (caseOK 6 2 29 3 = true) := ⟨by decide +kernel⟩
private def C1402 : PLift (caseOK 6 2 29 4 = true) := ⟨by decide +kernel⟩
private def C1403 : PLift (caseOK 6 2 29 5 = true) := ⟨by decide +kernel⟩
private def C1404 : PLift (caseOK 6 2 29 6 = true) := ⟨by decide +kernel⟩
private def C1405 : PLift (caseOK 6 2 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1406 : qsR 6 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1399)
    · exact C1400.down
    · exact C1401.down
    · exact C1402.down
    · exact C1403.down
    · exact C1404.down
    · exact C1405.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 6 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C1407 : PLift (caseOK 6 2 31 1 = true) := ⟨by decide +kernel⟩
private def C1408 : PLift (caseOK 6 2 31 2 = true) := ⟨by decide +kernel⟩
private def C1409 : PLift (caseOK 6 2 31 3 = true) := ⟨by decide +kernel⟩
private def C1410 : PLift (caseOK 6 2 31 4 = true) := ⟨by decide +kernel⟩
private def C1411 : PLift (caseOK 6 2 31 5 = true) := ⟨by decide +kernel⟩
private def C1412 : PLift (caseOK 6 2 31 6 = true) := ⟨by decide +kernel⟩
private def C1413 : PLift (caseOK 6 2 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH1414 : qsR 6 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C1407.down
    · exact C1408.down
    · exact C1409.down
    · exact C1410.down
    · exact C1411.down
    · exact C1412.down
    · exact C1413.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 6 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1415 : PLift (qsR 6 2 33 47 = true) := ⟨by decide +kernel⟩
private def X33 : PLift (boxOK 6 2 = true) := ⟨box_of XB1391.down (qs_cut 49 (qs_split 29 1 48 QH1406 (qs_split 31 1 47 QH1414 QS1415.down)) (by decide +kernel))⟩

private def XB1416 : PLift (baseB 6 3 = true) := ⟨by decide +kernel⟩
private def QS1417 : PLift (qsR 6 3 29 1 = true) := ⟨by decide +kernel⟩
private def QS1418 : PLift (qsR 6 3 31 19 = true) := ⟨by decide +kernel⟩
private def X34 : PLift (boxOK 6 3 = true) := ⟨box_of XB1416.down (qs_cut 20 (qs_split 29 1 19 QS1417.down QS1418.down) (by decide +kernel))⟩

private def X35 : PLift (boxOK 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def XB1419 : PLift (baseB 7 1 = true) := ⟨by decide +kernel⟩
private def H1420 : PLift ((gtest 31324059648000 16077111283155 || gBB 2 33 62200228 31324059648000 16077111283155) = true) := ⟨by decide +kernel⟩
private def H1421 : PLift ((gtest 972024725952000 498390449777805 || gBB 2 33 2006458 972024725952000 498390449777805) = true) := ⟨by decide +kernel⟩
private def H1422 : PLift ((gtest 30133745381376000 15450103943111955 || gBB 2 33 64724 30133745381376000 15450103943111955) = true) := ⟨by decide +kernel⟩
private def E1423 : PLift (eloop (gBB 2) 3 31 1928207092 978876864000 518616493005 97 923521 954305 = true) := ⟨by decide +kernel⟩
private def T1424 : PLift (qloop (gBB 2) 3 99982 67 1928207092 978876864000 518616493005 = true) := ⟨by decide +kernel⟩
private def S1425 : PLift (segQ (gBB 2) 3 1928207092 978876864000 518616493005 10 47 = true) := ⟨by decide +kernel⟩
private def S1426 : PLift (segQ (gBB 2) 3 1928207092 978876864000 518616493005 7 33 = true) := ⟨by decide +kernel⟩
private lemma O1427 : gBB 3 31 1928207092 978876864000 518616493005 = true :=
  gBB_succ (k := 2) (qloop_seg (gBB 2) 3 1928207092 978876864000 518616493005 1 99999 31 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1928207092) (num := 978876864000) (den := 518616493005) (q := 31) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1928207092) (num := 978876864000) (den := 518616493005) (n := 99) (pw := 31) (s := 32) H1420.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1928207092) (num := 978876864000) (den := 518616493005) (n := 98) (pw := 961) (s := 993) H1421.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 31) (cap := 1928207092) (num := 978876864000) (den := 518616493005) (n := 97) (pw := 29791) (s := 30784) H1422.down E1423.down)))) (qloop_seg (gBB 2) 3 1928207092 978876864000 518616493005 7 99992 33 S1426.down (qloop_seg (gBB 2) 3 1928207092 978876864000 518616493005 10 99982 47 S1425.down T1424.down)))

private def C1428 : PLift (caseOK 7 1 29 2 = true) := ⟨by decide +kernel⟩
private def C1429 : PLift (caseOK 7 1 29 3 = true) := ⟨by decide +kernel⟩
private def C1430 : PLift (caseOK 7 1 29 4 = true) := ⟨by decide +kernel⟩
private def C1431 : PLift (caseOK 7 1 29 5 = true) := ⟨by decide +kernel⟩
private def C1432 : PLift (caseOK 7 1 29 6 = true) := ⟨by decide +kernel⟩
private def C1433 : PLift (caseOK 7 1 29 7 = true) := ⟨by decide +kernel⟩
private lemma QH1434 : qsR 7 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 7 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) (by norm_num [PF]) O1427)
    · exact C1428.down
    · exact C1429.down
    · exact C1430.down
    · exact C1431.down
    · exact C1432.down
    · exact C1433.down
  show (smallDiv 29 || (List.range' 1 7).all (fun e => caseOK 7 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C1435 : PLift (caseOK 7 1 31 1 = true) := ⟨by decide +kernel⟩
private def C1436 : PLift (caseOK 7 1 31 2 = true) := ⟨by decide +kernel⟩
private def C1437 : PLift (caseOK 7 1 31 3 = true) := ⟨by decide +kernel⟩
private def C1438 : PLift (caseOK 7 1 31 4 = true) := ⟨by decide +kernel⟩
private def C1439 : PLift (caseOK 7 1 31 5 = true) := ⟨by decide +kernel⟩
private def C1440 : PLift (caseOK 7 1 31 6 = true) := ⟨by decide +kernel⟩
private def C1441 : PLift (caseOK 7 1 31 7 = true) := ⟨by decide +kernel⟩
private lemma QH1442 : qsR 7 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 7 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C1435.down
    · exact C1436.down
    · exact C1437.down
    · exact C1438.down
    · exact C1439.down
    · exact C1440.down
    · exact C1441.down
  show (smallDiv 31 || (List.range' 1 7).all (fun e => caseOK 7 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS1443 : PLift (qsR 7 1 33 53 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 7 1 = true) := ⟨box_of XB1419.down (qs_cut 55 (qs_split 29 1 54 QH1434 (qs_split 31 1 53 QH1442 QS1443.down)) (by decide +kernel))⟩

private def XB1444 : PLift (baseB 7 2 = true) := ⟨by decide +kernel⟩
private def QS1445 : PLift (qsR 7 2 29 1 = true) := ⟨by decide +kernel⟩
private def QS1446 : PLift (qsR 7 2 31 22 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 7 2 = true) := ⟨box_of XB1444.down (qs_cut 23 (qs_split 29 1 22 QS1445.down QS1446.down) (by decide +kernel))⟩

private def X38 : PLift (boxOK 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def XB1447 : PLift (baseB 8 1 = true) := ⟨by decide +kernel⟩
private def QS1448 : PLift (qsR 8 1 29 1 = true) := ⟨by decide +kernel⟩
private def QS1449 : PLift (qsR 8 1 31 25 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 8 1 = true) := ⟨box_of XB1447.down (qs_cut 26 (qs_split 29 1 25 QS1448.down QS1449.down) (by decide +kernel))⟩

private def X40 : PLift (boxOK 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 9 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b2, b3] => boxOK b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b2, b3] => decide (PF b2 b3 * 38418765 < 10 ^ 21) && !decide (2 * PF b2 b3 ≤ SF b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (List.range' 1 8).map (fun b3 => [1, b3])

private def cover1 : PLift ((allB1).filter liveP = liveL0) := ⟨by decide +kernel⟩

private lemma boxv1 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 1 b3 < 2 * PF 1 b3) (hs : PF 1 b3 * 38418765 < 10 ^ 21) : boxOK 1 b3 = true := by
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 1 9 ≤ PF 1 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 9 * 38418765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 38418765 k1
    omega
  have hm : [1, b3] ∈ allB1 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [1, b3] ∈ liveL0 := by
    rw [← cover1.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC0 [1, b3] hlv

private def liveL1 : List (List ℕ) :=
  [[2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6], [2, 7]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 7).map (fun b3 => [2, b3])

private def cover2 : PLift ((allB2).filter liveP = liveL1) := ⟨by decide +kernel⟩

private lemma boxv2 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 2 b3 < 2 * PF 2 b3) (hs : PF 2 b3 * 38418765 < 10 ^ 21) : boxOK 2 b3 = true := by
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 2 8 ≤ PF 2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 8 * 38418765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 38418765 k1
    omega
  have hm : [2, b3] ∈ allB2 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [2, b3] ∈ liveL1 := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC1 [2, b3] hlv

private def liveL2 : List (List ℕ) :=
  [[3, 1], [3, 2], [3, 3], [3, 4], [3, 5], [3, 6]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 6).map (fun b3 => [3, b3])

private def cover3 : PLift ((allB3).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv3 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 3 b3 < 2 * PF 3 b3) (hs : PF 3 b3 * 38418765 < 10 ^ 21) : boxOK 3 b3 = true := by
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 3 7 ≤ PF 3 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 7 * 38418765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 38418765 k1
    omega
  have hm : [3, b3] ∈ allB3 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [3, b3] ∈ liveL2 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 [3, b3] hlv

private def liveL3 : List (List ℕ) :=
  [[4, 1], [4, 2], [4, 3], [4, 4], [4, 5], [4, 6]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 6).map (fun b3 => [4, b3])

private def cover4 : PLift ((allB4).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv4 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 4 b3 < 2 * PF 4 b3) (hs : PF 4 b3 * 38418765 < 10 ^ 21) : boxOK 4 b3 = true := by
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 4 7 ≤ PF 4 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 7 * 38418765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 38418765 k1
    omega
  have hm : [4, b3] ∈ allB4 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [4, b3] ∈ liveL3 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [4, b3] hlv

private def liveL4 : List (List ℕ) :=
  [[5, 1], [5, 2], [5, 3], [5, 4], [5, 5]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 5).map (fun b3 => [5, b3])

private def cover5 : PLift ((allB5).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv5 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 5 b3 < 2 * PF 5 b3) (hs : PF 5 b3 * 38418765 < 10 ^ 21) : boxOK 5 b3 = true := by
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 6 ≤ PF 5 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 6 * 38418765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 38418765 k1
    omega
  have hm : [5, b3] ∈ allB5 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [5, b3] ∈ liveL4 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [5, b3] hlv

private def liveL5 : List (List ℕ) :=
  [[6, 1], [6, 2], [6, 3], [6, 4]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 4).map (fun b3 => [6, b3])

private def cover6 : PLift ((allB6).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv6 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 6 b3 < 2 * PF 6 b3) (hs : PF 6 b3 * 38418765 < 10 ^ 21) : boxOK 6 b3 = true := by
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 6 5 ≤ PF 6 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 5 * 38418765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 38418765 k1
    omega
  have hm : [6, b3] ∈ allB6 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [6, b3] ∈ liveL5 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [6, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[7, 1], [7, 2], [7, 3]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, fun _ h => nomatch h⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 3).map (fun b3 => [7, b3])

private def cover7 : PLift ((allB7).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv7 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 7 b3 < 2 * PF 7 b3) (hs : PF 7 b3 * 38418765 < 10 ^ 21) : boxOK 7 b3 = true := by
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 7 4 ≤ PF 7 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 4 * 38418765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 38418765 k1
    omega
  have hm : [7, b3] ∈ allB7 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [7, b3] ∈ liveL6 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [7, b3] hlv

private def liveL7 : List (List ℕ) :=
  [[8, 1], [8, 2]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X39.down, List.forall_mem_cons.mpr ⟨X40.down, fun _ h => nomatch h⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 2).map (fun b3 => [8, b3])

private def cover8 : PLift ((allB8).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv8 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 8 b3 < 2 * PF 8 b3) (hs : PF 8 b3 * 38418765 < 10 ^ 21) : boxOK 8 b3 = true := by
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 8 3 ≤ PF 8 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 3 * 38418765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 38418765 k1
    omega
  have hm : [8, b3] ∈ allB8 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [8, b3] ∈ liveL7 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [8, b3] hlv

private def liveL8 : List (List ℕ) :=
  [[9, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X41.down, fun _ h => nomatch h⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 1).map (fun b3 => [9, b3])

private def cover9 : PLift ((allB9).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv9 {b3 : ℕ} (hb3 : 1 ≤ b3) (hna : SF 9 b3 < 2 * PF 9 b3) (hs : PF 9 b3 * 38418765 < 10 ^ 21) : boxOK 9 b3 = true := by
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 9 2 ≤ PF 9 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 2 * 38418765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 38418765 k1
    omega
  have hm : [9, b3] ∈ allB9 := List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩
  have hlv : [9, b3] ∈ liveL8 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [9, b3] hlv

private lemma box_all {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b2 b3 * 38418765 < 10 ^ 21) : boxOK b2 b3 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 10 1 ≤ PF b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 * 38418765 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 38418765 k1
    omega
  rcases Nat.lt_or_ge (SF b2 b3) (2 * PF b2 b3) with hna | hab
  · interval_cases b2
    · exact boxv1 hb3 hna hs
    · exact boxv2 hb3 hna hs
    · exact boxv3 hb3 hna hs
    · exact boxv4 hb3 hna hs
    · exact boxv5 hb3 hna hs
    · exact boxv6 hb3 hna hs
    · exact boxv7 hb3 hna hs
    · exact boxv8 hb3 hna hs
    · exact boxv9 hb3 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b2 b3 q e : ℕ} (h : qsOK b2 b3 = true) (hq : q.Prime) (hlo : 29 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 3705 ≤ PF b2 b3) : caseOK b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 3059 := by
    by_contra hc
    have k1 : 3060 * RQ 3060 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 3705 * (q * RQ q) ≤ PF b2 b3 * q ^ e * RQ q := by
      calc 3705 * (q * RQ q) = 3705 * q * RQ q := by ring
        _ ≤ PF b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 3705 * (3060 * RQ 3060) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 3705 k1
    omega
  have heq : e ≤ 7 := by
    by_contra hc
    have k1 : 29 ^ 8 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 3705 * 29 ^ 8 * RQ 29 ≤ PF b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 3705 * 29 ^ 8 * RQ 29 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 29 1516 2 := List.mem_range'.mpr ⟨(q - 29) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b2 b3 q e : ℕ} (h : caseOK b2 b3 q e = true) (hs : PF b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b2 b3 q = false) :
    SF b2 b3 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b2 b3 * q ^ e) * tD (q + 2) 3 ∨ (5 * q + 122 ≤ PF b2 b3 ∧ (
    (78 ≤ Nat.gcd (SF b2 b3 * sigmaPE q e) (2 * (PF b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b2 b3 * sigmaPE q e) (2 * (PF b2 b3 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b2 b3 * q ^ e)) (SF b2 b3 * sigmaPE q e) (PF b2 b3 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b2 b3 : ℕ} (h : boxOK b2 b3 = true) (hs : PF b2 b3 * 38418765 < 10 ^ 21) :
    2 * PF b2 b3 ≤ SF b2 b3 ∨ (baseOK (PF b2 b3) (SF b2 b3) [(3, 1), (5, 1), (13, b2), (19, b3)] = true ∧ qsOK b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b2 b3 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 29 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b2 b3 q1 = false)
    (hlt : PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 31 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 33 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 35 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 37 ≤ q5 := by omega
  have hP := P0_le hb2 hb3
  have hPd := P0_dvd hb2 hb3
  have hPpos : 0 < PF b2 b3 := by omega
  have s0 : PF b2 b3 * 38418765 < 10 ^ 21 := by
    calc PF b2 b3 * 38418765 = PF b2 b3 * (29 * 31 * 33 * 35 * 37) := by norm_num
      _ ≤ PF b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 29 ≤ q1 ^ f1 by omega)) (show 31 ≤ q2 ^ f2 by omega)) (show 33 ≤ q3 ^ f3 by omega)) (show 35 ≤ q4 ^ f4 by omega)) (show 37 ≤ q5 ^ f5 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b2 b3 * q1 ^ f1 * RQ q1 = PF b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) := by rfl
      _ ≤ PF b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b2 b3 * q1 ^ 5 < 10 ^ 21 := by
    calc PF b2 b3 * q1 ^ 5 = PF b2 b3 * (q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b2 b3 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b2 b3 * q1 ^ f1 * q2 ^ 4 = PF b2 b3 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 3705 * 29 ≤ PF b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 29 ≤ q1 ^ f1 by omega)
  have M2 : 3705 * 29 * 31 ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 31 ≤ q2 ^ f2 by omega)
  have M3 : 3705 * 29 * 31 * 33 ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 33 ≤ q3 ^ f3 by omega)
  have M4 : 3705 * 29 * 31 * 33 * 35 ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 35 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b2 b3 ∣ PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb2 hb3 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b2 b3) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b2 b3 * q1 ^ f1).divisors, d = SF b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 3 (q1 + 2) (PF b2 b3 * q1 ^ f1) (PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b2 b3 * sigmaPE q1 f1) (2 * (PF b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b2 b3 * sigmaPE q1 f1) (2 * (PF b2 b3 * q1 ^ f1)) ∣ 2 * (PF b2 b3 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 9823) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 66961) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 3016263) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 9823) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 66961) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 3016263) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b2 b3 * q1 ^ f1) (PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S210A101

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, -, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0 hb1
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S210A101.covB b2 b3 q1 = true
  · simp only [Erdos470S210A101.covB, beq_iff_eq] at hcv
    have hx0 := hcv
    subst hx0
    exact prem0 [(3, 1), (5, 1), (13, b2), (19, b3), (37, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
  · have hcv' : Erdos470S210A101.covB b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S210A101.PF b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S210A101.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S210A101.mainC hb2 hb3 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
