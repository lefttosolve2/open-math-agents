import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 5 more primes, the first at least 31. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 19, small sums other than 2, 5, 6, 14, 15, 18 come from divisors of 798399) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 42 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. A branch also stops when the current prefix is already non-deficient, and the loop over the next prime starts past every prime q for which the prefix times q is non-deficient (s223). At the top level, the first-prime loop stops at the same abundance cut (s223). In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). -/
namespace Erdos470S223A184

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


private def nlt (a b : ℕ) : Bool := Nat.blt a b

private def nle (a b : ℕ) : Bool := Nat.ble a b

private def neq (a b : ℕ) : Bool := Nat.beq a b

private def nne (a b : ℕ) : Bool := !Nat.beq a b

private lemma nlt_eq (a b : ℕ) : nlt a b = decide (a < b) := by
  unfold nlt; rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]

private lemma nle_eq (a b : ℕ) : nle a b = decide (a ≤ b) := by
  unfold nle; rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]

private lemma neq_eq (a b : ℕ) : neq a b = (a == b) := by
  unfold neq; rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]

private lemma nne_eq (a b : ℕ) : nne a b = (a != b) := by
  unfold nne; rw [bne, ← neq_eq]; rfl

private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 19) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t + 19 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 14, 15, 18]

private def bad (b : ℕ) : Bool := holes.any (fun h => neq h b)

private lemma bad_contains (b : ℕ) : bad b = holes.contains b := by
  unfold bad
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h, hm, he⟩
    rw [neq_eq, beq_iff_eq] at he
    exact he ▸ hm
  · intro hm
    exact ⟨b, hm, by rw [neq_eq, beq_iff_eq]⟩

private def holesOK (g : ℕ) : Bool := holes.all (fun h => nne (h % g) 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [1, 3, 7]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 14 => 1
  | 15 => 2
  | 18 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 19 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 798399 % x = 0 ∧ x < 798399 := by decide

private lemma shift_ok : ∀ b, b < 19 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp ((bad_contains _).symm.trans hb)
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 798399 ∣ B) (hB : 798399 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 798399 ≤ A) (hP0 : 798399 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 19 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 19) q
  have hml := Nat.mod_lt (t - 19) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 19 ≤ a ∧ a ≤ 3 * q + 18 ∧
      (b < 19 → bad b = false) ∧ q * b + 19 ≤ t := by
    by_cases hbad : (t - 19) / q < 19 ∧ bad ((t - 19) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 19) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 19) / q) ≤ q * ((t - 19) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 19) / q - shf ((t - 19) / q)) =
          q * ((t - 19) / q) - q * shf ((t - 19) / q) := Nat.mul_sub _ _ _
      exact ⟨19 + (t - 19) % q + q * shf ((t - 19) / q), (t - 19) / q - shf ((t - 19) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨19 + (t - 19) % q, (t - 19) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 19) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 19 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 19 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 798399 ≤ A) (hP0 : 798399 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1875/1000 -/

private lemma grow' {A q : ℕ} (hA : 798399 ≤ A) (hP0 : 798399 ∣ A) (hP : PP A)
    (hr : 1875 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1875 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1875 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 31 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 798399 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1875 * A) = 1875 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1875 * (A * q ^ e) = (1875 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 798399 ≤ A) (hP0 : 798399 ∣ A) (hP : PP A)
    (hr : 1875 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q) (hs : 4 * q + 43 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1875 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 43 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 43 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 798399 ≤ A) (hP0 : 798399 ∣ A) (hP : PP A)
    (hr0 : 1875 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 39 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 42 ≤ g) (hho : holesOK g = true)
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
  have k3 : r * 42 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 37 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 798399 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 798399 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 19 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
  (decide (S < P + 38) ||
    containedB [(19, S - P - 19)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1875 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1875 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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

private def svL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private def svP : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

private lemma svP_eq : svP = svL.prod := by decide +kernel

private lemma svL_le : svL.all (fun a => decide (0 < a) && decide (a ≤ 1000)) = true := by decide +kernel

private def sv (q : ℕ) : Bool :=
  (nlt 1000 q && nne (Nat.gcd q svP) 1) ||
  (nle q 1000 && [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => nlt d q && neq (q % d) 0))

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  have h1 : (nlt 1000 q && nne (Nat.gcd q svP) 1) = false := by
    rw [nlt_eq, nne_eq]
    by_contra hc
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨hlt, hg⟩ := hc
    have hgq : Nat.gcd q svP = q := by
      rcases hq.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left q svP) with h | h
      · exact absurd h hg
      · exact h
    have hdv : q ∣ svL.prod := by
      have := Nat.gcd_dvd_right q svP
      rw [hgq, svP_eq] at this
      exact this
    obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp hdv
    have ha2 := List.all_eq_true.mp svL_le a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha2
    have := Nat.le_of_dvd ha2.1 hqa
    omega
  have h2 : [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => nlt d q && neq (q % d) 0) = false := by
    simp only [nlt_eq, neq_eq]
    rw [List.any_eq_false]
    intro d hd hc
    have h2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hdq', hm⟩ := hc
    have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
    rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega
  unfold sv
  rw [h1, h2]
  simp

private def gtest (num den : ℕ) : Bool :=
  nle (2 * den) (num) || (nle (42) (Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (3 * min cap ((2 * A - 1) / d) + 37 + A) (S) &&
    holes.all (fun h => nle (S) (h) || nne ((S - h) % d) 0 || nlt ((S - h) / d) (lo) ||
      nlt (cap) ((S - h) / d)) &&
    (neq (S % d) 0 || nlt (S / d + 1) (lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw * q ^ j) ||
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
  | n + 1, q, cap, num, den => nlt (cap) (q ^ (j + 1)) || nle (num * tN q j) (2 * den * tD q j) ||
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def jmp (lo num den : ℕ) : ℕ := max lo (2 * ((num / (2 * den - num) + 1) / 2) + 1)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => nle (2 * den) (num) || qloop (gBB k) (k + 1) 100000 (jmp lo num den) cap num den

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

private lemma gBB_succ {k lo cap num den J : ℕ} (hJ : jmp lo num den = J)
    (h : qloop (gBB k) (k + 1) 100000 J cap num den = true) :
    gBB (k + 1) lo cap num den = true := by
  rw [gBB, hJ, h]; simp

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1875 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 798399 ≤ A → 798399 ∣ A → 39 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 42 ≤ g → holesOK g = true →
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
    simp only [floop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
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
    3 * r + 37 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
  unfold leafD at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, neq_eq, nne_eq, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := Nat.mul_le_mul_left 3 hmin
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
      have hm : gap ∈ holes := List.contains_iff_mem.mp ((bad_contains _).symm.trans hb)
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 798399 ≤ A) (hP0 : 798399 ∣ A) (hP : PP A)
    (hr0 : 1875 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 31 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 798399 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 798399 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 19 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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

private lemma jmp_props {lo num den : ℕ} (hodd : lo % 2 = 1) :
    lo ≤ jmp lo num den ∧ jmp lo num den % 2 = 1 ∧
    ∀ q, q % 2 = 1 → lo ≤ q → q < jmp lo num den → q ≤ num / (2 * den - num) := by
  unfold jmp
  generalize num / (2 * den - num) = t
  rcases le_total lo (2 * ((t + 1) / 2) + 1) with h | h
  · rw [max_eq_right h]; exact ⟨h, by omega, fun q h1 h2 h3 => by omega⟩
  · rw [max_eq_left h]; exact ⟨le_rfl, hodd, fun q h1 h2 h3 => by omega⟩

private lemma jmp_nd {A q S : ℕ} (hS : S < 2 * A) (h : q ≤ S / (2 * A - S)) :
    2 * (A * q) ≤ S * (q + 1) := by
  have hpos : 0 < 2 * A - S := by omega
  have h1 := (Nat.le_div_iff_mul_le hpos).mp h
  obtain ⟨d, hd⟩ : ∃ d, 2 * A = S + d := ⟨2 * A - S, by omega⟩
  rw [show 2 * A - S = d by omega] at h1
  have e1 : 2 * (A * q) = S * q + q * d := by rw [← mul_assoc, hd]; ring
  have e2 : S * (q + 1) = S * q + S := by ring
  rw [e1, e2]
  omega

private lemma tNtD_base {a b : ℕ} (h : a ≤ b) (h1 : 1 ≤ a) : b * (a - 1) ≤ a * (b - 1) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = x + 1 + y := ⟨b - (x + 1), by omega⟩
  rw [show x + 1 + y - 1 = x + y by omega, Nat.add_sub_cancel]
  nlinarith

private lemma tNtD_mono : ∀ (k a b : ℕ), a ≤ b → 1 ≤ a → tN b k * tD a k ≤ tN a k * tD b k
  | 0, a, b, h, h1 => by
    simp only [tN, tD]
    exact tNtD_base h h1
  | k + 1, a, b, h, h1 => by
    simp only [tN, tD]
    have ih := tNtD_mono k (a + 2) (b + 2) (by omega) (by omega)
    have h0 := tNtD_base h h1
    calc b * tN (b + 2) k * ((a - 1) * tD (a + 2) k)
        = (b * (a - 1)) * (tN (b + 2) k * tD (a + 2) k) := by ring
      _ ≤ (a * (b - 1)) * (tN (a + 2) k * tD (b + 2) k) := Nat.mul_le_mul h0 ih
      _ = a * tN (a + 2) k * ((b - 1) * tD (b + 2) k) := by ring

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 798399 ≤ A → 798399 ∣ A → 31 ≤ lo → 39 ≤ lo + 2 * k →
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
    have hAq : 798399 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [Bool.or_eq_true, Bool.and_eq_true, nle_eq, decide_eq_true_eq] at hg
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
        simp only [eloop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, decide_eq_true_eq] at h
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
        simp only [qloop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, decide_eq_true_eq] at h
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
    simp only [Bool.or_eq_true, nle_eq, decide_eq_true_eq] at h
    have hAdv : A ∣ N := Dvd.dvd.trans (dvd_mul_right A (q ^ e)) hdvN
    have hAlt : A < N := lt_of_le_of_lt (Nat.le_mul_of_pos_right A hpos) hltN
    by_cases hA2 : 2 * A ≤ ∑ d ∈ A.divisors, d
    · exact (nd_contra hdef hAdv hAlt hA2).elim
    rcases h with h | h
    · exact absurd h hA2
    obtain ⟨hj1, hj2, hj3⟩ := jmp_props (num := ∑ d ∈ A.divisors, d) (den := A) hodd
    by_cases hqj : q < jmp lo (∑ d ∈ A.divisors, d) A
    · exfalso
      have hq1 := jmp_nd (by omega) (hj3 q hqodd hqlo hqj)
      have hσ1 := sig_mul_pow hq hqA 1
      rw [pow_one, sigmaPE_one] at hσ1
      have hd1 : A * q ∣ N := Dvd.dvd.trans (Nat.mul_dvd_mul_left A (dvd_pow_self q he.ne')) hdvN
      have hl1 : A * q < N := lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.le_self_pow he.ne' q)) hltN
      exact nd_contra hdef hd1 hl1 (by rw [hσ1]; exact hq1)
    · exact keyQ 100000 _ hj2 hj1 (by omega) h

/- The link: n = 3^2 * 7^e * 19^e * 23^e * 29^e times 5 further primes, the first at least 31. -/

private def PF (b1 b2 b3 b4 : ℕ) : ℕ := 3 ^ 2 * 7 ^ b1 * 19 ^ b2 * 23 ^ b3 * 29 ^ b4

private def SF (b1 b2 b3 b4 : ℕ) : ℕ := sigmaPE 3 2 * sigmaPE 7 b1 * sigmaPE 19 b2 * sigmaPE 23 b3 * sigmaPE 29 b4

private lemma sigPF (b1 b2 b3 b4 : ℕ) : ∑ d ∈ (PF b1 b2 b3 b4).divisors, d = SF b1 b2 b3 b4 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 2 * 7 ^ b1 * 19 ^ b2 * 23 ^ b3) (q := 29) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b4,
    sig_mul_pow (A := 3 ^ 2 * 7 ^ b1 * 19 ^ b2) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 2 * 7 ^ b1) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 2) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 b4 q : ℕ} (hq : q.Prime) (h : 29 < q) : ¬ q ∣ PF b1 b2 b3 b4 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 b4 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : 798399 ≤ PF b1 b2 b3 b4 := by
  unfold PF
  calc (798399 : ℕ) = 3 ^ 2 * 7 ^ 1 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1 := by norm_num
    _ ≤ 3 ^ 2 * 7 ^ b1 * 19 ^ b2 * 23 ^ b3 * 29 ^ b4 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 b3 b4 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : 798399 ∣ PF b1 b2 b3 b4 := by
  unfold PF
  rw [show (798399 : ℕ) = 3 ^ 2 * 7 ^ 1 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 19 hb2)) (pow_dvd_pow 23 hb3)) (pow_dvd_pow 29 hb4))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b1 _b2 _b3 _b4 q : ℕ) : Bool :=
  (decide (33 ≤ q))

private def caseOK (b1 b2 b3 b4 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 b4 q ||
  (decide (42 ≤ Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 * q ^ e)) (SF b1 b2 b3 b4 * sigmaPE q e) (PF b1 b2 b3 b4 * q ^ e) ||
  decide (SF b1 b2 b3 b4 * tN q 4 ≤ 2 * PF b1 b2 b3 b4 * tD q 4)

private def qsR (b1 b2 b3 b4 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 5).all (fun e => caseOK b1 b2 b3 b4 q e))

private def qsOK (b1 b2 b3 b4 : ℕ) : Bool := qsR b1 b2 b3 b4 31 506

private def boxOK (b1 b2 b3 b4 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 b4 * 51666615 < 10 ^ 21) || decide (2 * PF b1 b2 b3 b4 ≤ SF b1 b2 b3 b4) ||
    qsOK b1 b2 b3 b4

private lemma box_of {b1 b2 b3 b4 : ℕ} (hq : qsOK b1 b2 b3 b4 = true) : boxOK b1 b2 b3 b4 = true := by
  simp only [boxOK, hq, Bool.or_true]

private lemma qs_cut {b1 b2 b3 b4 : ℕ} (c : ℕ) (h1 : qsR b1 b2 b3 b4 31 c = true)
    (hout : 10 ^ 21 ≤ PF b1 b2 b3 b4 * (31 + 2 * c) * RQ (31 + 2 * c)) : qsOK b1 b2 b3 b4 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 31 + 2 * c ≤ 31 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 31 + 2 * i ≤ (31 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b1 b2 b3 b4 * (31 + 2 * c) * RQ (31 + 2 * c) ≤ PF b1 b2 b3 b4 * (31 + 2 * i) ^ e * RQ (31 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b1 b2 b3 b4 * (31 + 2 * i) ^ e * RQ (31 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private lemma qs_cutA {b1 b2 b3 b4 : ℕ} (c : ℕ) (h1 : qsR b1 b2 b3 b4 31 c = true)
    (hcut : SF b1 b2 b3 b4 * tN (31 + 2 * c) 4 ≤ 2 * PF b1 b2 b3 b4 * tD (31 + 2 * c) 4) : qsOK b1 b2 b3 b4 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 31 + 2 * c ≤ 31 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    have hm := tNtD_mono 4 _ _ hqq (by omega)
    have hD := tD_pos 4 (31 + 2 * c) (by omega)
    have k1 : SF b1 b2 b3 b4 * tN (31 + 2 * i) 4 ≤ 2 * PF b1 b2 b3 b4 * tD (31 + 2 * i) 4 := by
      have k2 := Nat.mul_le_mul_right (tD (31 + 2 * i) 4) hcut
      refine Nat.le_of_mul_le_mul_right ?_ hD
      calc SF b1 b2 b3 b4 * tN (31 + 2 * i) 4 * tD (31 + 2 * c) 4
          = SF b1 b2 b3 b4 * (tN (31 + 2 * i) 4 * tD (31 + 2 * c) 4) := by ring
        _ ≤ SF b1 b2 b3 b4 * (tN (31 + 2 * c) 4 * tD (31 + 2 * i) 4) := Nat.mul_le_mul_left _ hm
        _ = SF b1 b2 b3 b4 * tN (31 + 2 * c) 4 * tD (31 + 2 * i) 4 := by ring
        _ ≤ 2 * PF b1 b2 b3 b4 * tD (31 + 2 * c) 4 * tD (31 + 2 * i) 4 := k2
        _ = 2 * PF b1 b2 b3 b4 * tD (31 + 2 * i) 4 * tD (31 + 2 * c) 4 := by ring
    unfold caseOK
    simp only [k1, decide_true, Bool.or_true]

/- ### s206: growing PP by one more power of a prime already present (no per-box tables) -/

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 19 + 19 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 38 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
    PP (m * q ^ (a + 1)) := by
  have hq2 := hq.two_le
  have hApos : 0 < m * q ^ a := Nat.mul_pos hm (pow_pos hq.pos _)
  have hN : m * q ^ (a + 1) = q * (m * q ^ a) := by rw [pow_succ]; ring
  have hσN : ∑ d ∈ (q * (m * q ^ a)).divisors, d =
      (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d := by
    rw [← hN, sig_mul_pow hq hqm (a + 1), sigmaPE_succ_eq, sig_mul_pow hq hqm a]; ring
  have hsA := sum_div_split hApos
  have hsN := sum_div_split (Nat.mul_pos hq.pos hApos)
  have hsub : (m * q ^ a).properDivisors ⊆ (q * (m * q ^ a)).properDivisors := by
    intro x hx
    rw [Nat.mem_properDivisors] at hx ⊢
    exact ⟨dvd_trans hx.1 (dvd_mul_left _ _), lt_of_lt_of_le hx.2 (Nat.le_mul_of_pos_left _ hq.pos)⟩
  have low : ∀ t, 19 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 19 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - w) q
      have hmod := Nat.mod_lt (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 19 ≤ (t - w) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]; omega
      have hs1hi : (t - w) / q + 19 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 19 + m * q ^ a) = q * ((t - w) / q) + 19 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 19 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
          rw [e1]; omega
        exact Nat.le_of_mul_le_mul_left k1 hq.pos
      obtain ⟨V, hV, hVs⟩ := hP _ hs1lo hs1hi
      obtain ⟨T, hT, hTs⟩ := combine hm hq hqm (dvd_mul_right m _) hApos hU hV
      exact ⟨T, hT, by rw [hTs, hUs, hVs]; omega⟩
  intro t ht htle
  rw [hN] at htle ⊢
  rw [hσN] at htle
  rw [hσN] at hsN
  by_cases hh : 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d
  · exact low t ht hh
  · obtain ⟨U, hU, hUs⟩ := low ((∑ d ∈ m.divisors, d) + q * (∑ d ∈ (m * q ^ a).divisors, d) - q * (m * q ^ a) - t)
      (by omega) (by omega)
    refine ⟨(q * (m * q ^ a)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
    omega

private lemma run_of {M lo hi : ℕ} {ds : List ℕ} (hM : 0 < M)
    (hok : (descB ds && ds.all (fun d => decide (M % d = 0)) &&
      containedB [(lo, hi)] (subsetSumIvs ds)) = true) :
    ∀ s, lo ≤ s → s ≤ hi → ∃ U ⊆ M.divisors, ∑ d ∈ U, d = s := by
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hnd, hdv⟩, hc⟩ := hok
  have hv : ValidIvs M.divisors (subsetSumIvs ds) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (nodup_of_descB hnd))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hM.ne'⟩
  intro s h1 h2
  exact validIvs_contained hv hc _ (List.mem_singleton_self _) s h1 h2

private lemma run7 : ∀ s, 26 ≤ s → s ≤ 26 + 7 - 1 → ∃ U ⊆ (114057 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [29, 23, 19, 9, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp7 {m a : ℕ} (hqm : ¬ 7 ∣ m) (hm0 : 114057 ∣ m) (ha : 1 ≤ a) (hA : 798399 ≤ m * 7 ^ a)
    (hP : PP (m * 7 ^ a)) (hr : 1875 * (m * 7 ^ a) ≤ 1000 * ∑ d ∈ (m * 7 ^ a).divisors, d) :
    PP (m * 7 ^ (a + 1)) ∧ 1875 * (m * 7 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 7 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 7) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 7 k
  have k1 : (∑ d ∈ m.divisors, d) * (7 + 1) ≤ ∑ d ∈ (m * 7 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 7 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 7 * ∑ d ∈ (m * 7 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 7 ^ (k + 1 + 1) = 7 * (m * 7 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 26 ≤ s → s ≤ 26 + 7 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run7 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run19 : ∀ s, 19 ≤ s → s ≤ 19 + 19 - 1 → ∃ U ⊆ (42021 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [23, 21, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp19 {m a : ℕ} (hqm : ¬ 19 ∣ m) (hm0 : 42021 ∣ m) (ha : 1 ≤ a) (hA : 798399 ≤ m * 19 ^ a)
    (hP : PP (m * 19 ^ a)) (hr : 1875 * (m * 19 ^ a) ≤ 1000 * ∑ d ∈ (m * 19 ^ a).divisors, d) :
    PP (m * 19 ^ (a + 1)) ∧ 1875 * (m * 19 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 19 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 19) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 19 k
  have k1 : (∑ d ∈ m.divisors, d) * (19 + 1) ≤ ∑ d ∈ (m * 19 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 19 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 19 * ∑ d ∈ (m * 19 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 19 ^ (k + 1 + 1) = 19 * (m * 19 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 19 ≤ s → s ≤ 19 + 19 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run19 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run23 : ∀ s, 19 ≤ s → s ≤ 19 + 23 - 1 → ∃ U ⊆ (34713 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [21, 19, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp23 {m a : ℕ} (hqm : ¬ 23 ∣ m) (hm0 : 34713 ∣ m) (ha : 1 ≤ a) (hA : 798399 ≤ m * 23 ^ a)
    (hP : PP (m * 23 ^ a)) (hr : 1875 * (m * 23 ^ a) ≤ 1000 * ∑ d ∈ (m * 23 ^ a).divisors, d) :
    PP (m * 23 ^ (a + 1)) ∧ 1875 * (m * 23 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 23 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 23) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 23 k
  have k1 : (∑ d ∈ m.divisors, d) * (23 + 1) ≤ ∑ d ∈ (m * 23 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 23 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 23 * ∑ d ∈ (m * 23 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 23 ^ (k + 1 + 1) = 23 * (m * 23 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 19 ≤ s → s ≤ 19 + 23 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run23 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run29 : ∀ s, 19 ≤ s → s ≤ 19 + 29 - 1 → ∃ U ⊆ (27531 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [23, 21, 19, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp29 {m a : ℕ} (hqm : ¬ 29 ∣ m) (hm0 : 27531 ∣ m) (ha : 1 ≤ a) (hA : 798399 ≤ m * 29 ^ a)
    (hP : PP (m * 29 ^ a)) (hr : 1875 * (m * 29 ^ a) ≤ 1000 * ∑ d ∈ (m * 29 ^ a).divisors, d) :
    PP (m * 29 ^ (a + 1)) ∧ 1875 * (m * 29 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 29 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 29) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 29 k
  have k1 : (∑ d ∈ m.divisors, d) * (29 + 1) ≤ ∑ d ∈ (m * 29 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 29 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 29 * ∑ d ∈ (m * 29 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 29 ^ (k + 1 + 1) = 29 * (m * 29 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 19 ≤ s → s ≤ 19 + 29 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run29 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma ppS0 : PP (PF 1 1 1 1) ∧ 1875 * PF 1 1 1 1 ≤ 1000 * ∑ d ∈ (PF 1 1 1 1).divisors, d :=
  pp_of_baseOK (sigPF 1 1 1 1) (fs := [(3, 2), (7, 1), (19, 1), (23, 1), (29, 1)]) (by decide +kernel)

private lemma ppS1 {b1 : ℕ} (hb1 : 1 ≤ b1) : PP (PF b1 1 1 1) ∧ 1875 * PF b1 1 1 1 ≤ 1000 * ∑ d ∈ (PF b1 1 1 1).divisors, d := by
  induction b1, hb1 using Nat.le_induction with
  | base => exact ppS0 
  | succ n hn ih =>
    have e1 : ∀ x, PF x 1 1 1 = (3 ^ 2 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1) * 7 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 114057 ∣ 3 ^ 2 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1 := by norm_num
    have hA : 798399 ≤ (3 ^ 2 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1) * 7 ^ n := by rw [← e1]; exact P0_le hn (le_refl _) (le_refl _) (le_refl _)
    exact bp7 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 3 ^ 2) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 19 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 23 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS2 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : PP (PF b1 b2 1 1) ∧ 1875 * PF b1 b2 1 1 ≤ 1000 * ∑ d ∈ (PF b1 b2 1 1).divisors, d := by
  induction b2, hb2 using Nat.le_induction with
  | base => exact ppS1 hb1
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 x 1 1 = (3 ^ 2 * 7 ^ b1 * 23 ^ 1 * 29 ^ 1) * 19 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 42021 ∣ 3 ^ 2 * 7 ^ b1 * 23 ^ 1 * 29 ^ 1 := by
      rw [show (42021 : ℕ) = 3 ^ 2 * 7 ^ 1 * 23 ^ 1 * 29 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (dvd_refl _)) (dvd_refl _))
    have hA : 798399 ≤ (3 ^ 2 * 7 ^ b1 * 23 ^ 1 * 29 ^ 1) * 19 ^ n := by rw [← e1]; exact P0_le hb1 hn (le_refl _) (le_refl _)
    exact bp19 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 3 ^ 2) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 23 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS3 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : PP (PF b1 b2 b3 1) ∧ 1875 * PF b1 b2 b3 1 ≤ 1000 * ∑ d ∈ (PF b1 b2 b3 1).divisors, d := by
  induction b3, hb3 using Nat.le_induction with
  | base => exact ppS2 hb1 hb2
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 b2 x 1 = (3 ^ 2 * 7 ^ b1 * 19 ^ b2 * 29 ^ 1) * 23 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 34713 ∣ 3 ^ 2 * 7 ^ b1 * 19 ^ b2 * 29 ^ 1 := by
      rw [show (34713 : ℕ) = 3 ^ 2 * 7 ^ 1 * 19 ^ 1 * 29 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 19 hb2)) (dvd_refl _))
    have hA : 798399 ≤ (3 ^ 2 * 7 ^ b1 * 19 ^ b2 * 29 ^ 1) * 23 ^ n := by rw [← e1]; exact P0_le hb1 hb2 hn (le_refl _)
    exact bp23 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 3 ^ 2) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 19 ^ b2)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS4 {b1 b2 b3 b4 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : PP (PF b1 b2 b3 b4) ∧ 1875 * PF b1 b2 b3 b4 ≤ 1000 * ∑ d ∈ (PF b1 b2 b3 b4).divisors, d := by
  induction b4, hb4 using Nat.le_induction with
  | base => exact ppS3 hb1 hb2 hb3
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 b2 b3 x = (3 ^ 2 * 7 ^ b1 * 19 ^ b2 * 23 ^ b3) * 29 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 27531 ∣ 3 ^ 2 * 7 ^ b1 * 19 ^ b2 * 23 ^ b3 := by
      rw [show (27531 : ℕ) = 3 ^ 2 * 7 ^ 1 * 19 ^ 1 * 23 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 19 hb2)) (pow_dvd_pow 23 hb3))
    have hA : 798399 ≤ (3 ^ 2 * 7 ^ b1 * 19 ^ b2 * 23 ^ b3) * 29 ^ n := by rw [← e1]; exact P0_le hb1 hb2 hb3 hn
    exact bp29 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 3 ^ 2) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 19 ^ b2)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 23 ^ b3)) hd (by omega) hA ih.1 ih.2

private lemma qs_split {b1 b2 b3 b4 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 b4 lo a = true) (h2 : qsR b1 b2 b3 b4 (lo + 2 * a) c = true) : qsR b1 b2 b3 b4 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 b3 b4 q e : ℕ} (h : gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 * q ^ e)) (SF b1 b2 b3 b4 * sigmaPE q e) (PF b1 b2 b3 b4 * q ^ e) = true) : caseOK b1 b2 b3 b4 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true, Bool.true_or]

private def H2 : PLift ((gtest 2012774400 1014765129 || gBB 2 43 985449707939 2012774400 1014765129) = true) := ⟨by decide +kernel⟩
private def T3 : PLift (qloop (gBB 1) 2 99871 389 24035358730 82571673600 41605370289 = true) := ⟨by decide +kernel⟩
private def S4 : PLift (segQ (gBB 1) 2 24035358730 82571673600 41605370289 95 199 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 1) 2 24035358730 82571673600 41605370289 34 131 = true) := ⟨by decide +kernel⟩
private lemma O6 : gBB 2 43 24035358730 82571673600 41605370289 = true :=
  gBB_succ (k := 1) (J := 131) (by decide +kernel) (qloop_seg (gBB 1) 2 24035358730 82571673600 41605370289 34 99966 131 S5.down (qloop_seg (gBB 1) 2 24035358730 82571673600 41605370289 95 99871 199 S4.down T3.down))

private def H7 : PLift ((gtest 3385486540800 1705820181849 || gBB 2 43 586228261 3385486540800 1705820181849) = true) := ⟨by decide +kernel⟩
private def H8 : PLift ((gtest 138804996096000 69938627455809 || gBB 2 43 14298250 138804996096000 69938627455809) = true) := ⟨by decide +kernel⟩
private def H9 : PLift ((gtest 5691004887859200 2867483725688169 || gBB 2 43 348737 5691004887859200 2867483725688169) = true) := ⟨by decide +kernel⟩
private def E10 : PLift (eloop (gBB 2) 3 41 40403438025509 47923200 24750369 95 4750104241 4868856847 = true) := ⟨by decide +kernel⟩
private def T11 : PLift (qloop (gBB 0) 1 94788 20847 8781447082 227731046400 113876447769 = true) := ⟨by decide +kernel⟩
private def S12 : PLift (segQ (gBB 0) 1 8781447082 227731046400 113876447769 5212 10423 = true) := ⟨by decide +kernel⟩
private lemma O13 : gBB 1 109 8781447082 227731046400 113876447769 = true :=
  gBB_succ (k := 0) (J := 10423) (by decide +kernel) (qloop_seg (gBB 0) 1 8781447082 227731046400 113876447769 5212 94788 10423 S12.down T11.down)

private def H14 : PLift ((gtest 24369330585600 12184779911283 || gBB 1 109 82069598 24369330585600 12184779911283) = true) := ⟨by decide +kernel⟩
private def H15 : PLift ((gtest 2607520481280000 1303771450507281 || gBB 1 109 767005 2607520481280000 1303771450507281) = true) := ⟨by decide +kernel⟩
private def E16 : PLift (eloop (gBB 1) 2 107 939614837802 2108620800 1064265867 97 131079601 132316201 = true) := ⟨by decide +kernel⟩
private def T17 : PLift (qloop (gBB 1) 2 99894 319 939614837802 2108620800 1064265867 = true) := ⟨by decide +kernel⟩
private def S18 : PLift (segQ (gBB 1) 2 939614837802 2108620800 1064265867 85 149 = true) := ⟨by decide +kernel⟩
private def S19 : PLift (segQ (gBB 1) 2 939614837802 2108620800 1064265867 20 109 = true) := ⟨by decide +kernel⟩
private lemma O20 : gBB 2 45 939614837802 2108620800 1064265867 = true :=
  gBB_succ (k := 1) (J := 107) (by decide +kernel) (qloop_seg (gBB 1) 2 939614837802 2108620800 1064265867 1 99999 107 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 939614837802) (num := 2108620800) (den := 1064265867) (q := 107) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 107) (cap := 939614837802) (num := 2108620800) (den := 1064265867) (n := 99) (pw := 107) (s := 108) (rec_ok (a := gtest 227731046400 113876447769) O13) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 107) (cap := 939614837802) (num := 2108620800) (den := 1064265867) (n := 98) (pw := 11449) (s := 11557) H14.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 107) (cap := 939614837802) (num := 2108620800) (den := 1064265867) (n := 97) (pw := 1225043) (s := 1236600) H15.down E16.down)))) (qloop_seg (gBB 1) 2 939614837802 2108620800 1064265867 20 99979 109 S19.down (qloop_seg (gBB 1) 2 939614837802 2108620800 1064265867 85 99894 149 S18.down T17.down)))

private def T21 : PLift (qloop (gBB 1) 2 99888 337 21851507855 90718617600 45763432281 = true) := ⟨by decide +kernel⟩
private def S22 : PLift (segQ (gBB 1) 2 21851507855 90718617600 45763432281 49 239 = true) := ⟨by decide +kernel⟩
private def S23 : PLift (segQ (gBB 1) 2 21851507855 90718617600 45763432281 63 113 = true) := ⟨by decide +kernel⟩
private lemma O24 : gBB 2 45 21851507855 90718617600 45763432281 = true :=
  gBB_succ (k := 1) (J := 113) (by decide +kernel) (qloop_seg (gBB 1) 2 21851507855 90718617600 45763432281 63 99937 113 S23.down (qloop_seg (gBB 1) 2 21851507855 90718617600 45763432281 49 99888 239 S22.down T21.down))

private def H25 : PLift ((gtest 3900948480000 1967827588083 || gBB 2 45 508174601 3900948480000 1967827588083) = true) := ⟨by decide +kernel⟩
private def H26 : PLift ((gtest 167740832563200 84616586287569 || gBB 2 45 11818013 167740832563200 84616586287569) = true) := ⟨by decide +kernel⟩
private def H27 : PLift ((gtest 7212855848140800 3638513210365467 || gBB 2 45 274837 7212855848140800 3638513210365467) = true) := ⟨by decide +kernel⟩
private def E28 : PLift (eloop (gBB 2) 3 43 40403438025509 47923200 24750369 95 6321363049 6471871693 = true) := ⟨by decide +kernel⟩
private def T29 : PLift (qloop (gBB 1) 2 99912 265 859647617564 2300313600 1163267343 = true) := ⟨by decide +kernel⟩
private def S30 : PLift (segQ (gBB 1) 2 859647617564 2300313600 1163267343 37 191 = true) := ⟨by decide +kernel⟩
private def S31 : PLift (segQ (gBB 1) 2 859647617564 2300313600 1163267343 44 103 = true) := ⟨by decide +kernel⟩
private def S32 : PLift (segQ (gBB 1) 2 859647617564 2300313600 1163267343 7 89 = true) := ⟨by decide +kernel⟩
private lemma O33 : gBB 2 49 859647617564 2300313600 1163267343 = true :=
  gBB_succ (k := 1) (J := 89) (by decide +kernel) (qloop_seg (gBB 1) 2 859647617564 2300313600 1163267343 7 99993 89 S32.down (qloop_seg (gBB 1) 2 859647617564 2300313600 1163267343 44 99949 103 S31.down (qloop_seg (gBB 1) 2 859647617564 2300313600 1163267343 37 99912 191 S30.down T29.down)))

private def T34 : PLift (qloop (gBB 1) 2 99909 275 18290374841 108162662400 54673565121 = true) := ⟨by decide +kernel⟩
private def S35 : PLift (segQ (gBB 1) 2 18290374841 108162662400 54673565121 32 211 = true) := ⟨by decide +kernel⟩
private def S36 : PLift (segQ (gBB 1) 2 18290374841 108162662400 54673565121 59 93 = true) := ⟨by decide +kernel⟩
private lemma O37 : gBB 2 49 18290374841 108162662400 54673565121 = true :=
  gBB_succ (k := 1) (J := 93) (by decide +kernel) (qloop_seg (gBB 1) 2 18290374841 108162662400 54673565121 59 99941 93 S36.down (qloop_seg (gBB 1) 2 18290374841 108162662400 54673565121 32 99909 211 S35.down T34.down))

private def H38 : PLift ((gtest 5083693056000 2569657560687 || gBB 2 49 389156911 5083693056000 2569657560687) = true) := ⟨by decide +kernel⟩
private def H39 : PLift ((gtest 238933621555200 120773905352289 || gBB 2 49 8279934 238933621555200 120773905352289) = true) := ⟨by decide +kernel⟩
private def H40 : PLift ((gtest 11229880261017600 5676373551557583 || gBB 2 49 176168 11229880261017600 5676373551557583) = true) := ⟨by decide +kernel⟩
private def E41 : PLift (eloop (gBB 2) 3 47 40403438025509 47923200 24750369 95 10779215329 11013546097 = true) := ⟨by decide +kernel⟩
private def T42 : PLift (qloop (gBB 0) 1 94448 22207 10442863278 191501107200 95759177661 = true) := ⟨by decide +kernel⟩
private def S43 : PLift (segQ (gBB 0) 1 10442863278 191501107200 95759177661 5552 11103 = true) := ⟨by decide +kernel⟩
private lemma O44 : gBB 1 75 10442863278 191501107200 95759177661 = true :=
  gBB_succ (k := 0) (J := 11103) (by decide +kernel) (qloop_seg (gBB 0) 1 10442863278 191501107200 95759177661 5552 94448 11103 S43.down T42.down)

private def H45 : PLift ((gtest 13982168678400 6990419969253 || gBB 1 75 143052921 13982168678400 6990419969253) = true) := ⟨by decide +kernel⟩
private def H46 : PLift ((gtest 1020700901376000 510300657755469 || gBB 1 75 1959629 1020700901376000 510300657755469) = true) := ⟨by decide +kernel⟩
private def H47 : PLift ((gtest 74511168388300800 37251948016149237 || gBB 1 75 26844 74511168388300800 37251948016149237) = true) := ⟨by decide +kernel⟩
private def E48 : PLift (eloop (gBB 1) 2 73 762329019349 2587852800 1311769557 96 2073071593 2101864254 = true) := ⟨by decide +kernel⟩
private def T49 : PLift (qloop (gBB 1) 2 99927 219 762329019349 2587852800 1311769557 = true) := ⟨by decide +kernel⟩
private def S50 : PLift (segQ (gBB 1) 2 762329019349 2587852800 1311769557 28 163 = true) := ⟨by decide +kernel⟩
private def S51 : PLift (segQ (gBB 1) 2 762329019349 2587852800 1311769557 44 75 = true) := ⟨by decide +kernel⟩
private lemma O52 : gBB 2 55 762329019349 2587852800 1311769557 = true :=
  gBB_succ (k := 1) (J := 73) (by decide +kernel) (qloop_seg (gBB 1) 2 762329019349 2587852800 1311769557 1 99999 73 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 762329019349) (num := 2587852800) (den := 1311769557) (q := 73) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 73) (cap := 762329019349) (num := 2587852800) (den := 1311769557) (n := 99) (pw := 73) (s := 74) (rec_ok (a := gtest 191501107200 95759177661) O44) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 73) (cap := 762329019349) (num := 2587852800) (den := 1311769557) (n := 98) (pw := 5329) (s := 5403) H45.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 73) (cap := 762329019349) (num := 2587852800) (den := 1311769557) (n := 97) (pw := 389017) (s := 394420) H46.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 73) (cap := 762329019349) (num := 2587852800) (den := 1311769557) (n := 96) (pw := 28398241) (s := 28792661) H47.down E48.down))))) (qloop_seg (gBB 1) 2 762329019349 2587852800 1311769557 44 99955 75 S51.down (qloop_seg (gBB 1) 2 762329019349 2587852800 1311769557 28 99927 163 S50.down T49.down)))

private def H53 : PLift ((gtest 137204121600 69523786521 || gBB 2 55 14383566402 137204121600 69523786521) = true) := ⟨by decide +kernel⟩
private def H54 : PLift ((gtest 7271866368000 3684760685613 || gBB 2 55 271388045 7271866368000 3684760685613) = true) := ⟨by decide +kernel⟩
private def H55 : PLift ((gtest 385408965427200 195292316337489 || gBB 2 55 5120529 385408965427200 195292316337489) = true) := ⟨by decide +kernel⟩
private def E56 : PLift (eloop (gBB 2) 3 53 40403438025509 47923200 24750369 96 418195493 426237714 = true) := ⟨by decide +kernel⟩
private def T57 : PLift (qloop (gBB 1) 2 99936 193 684804034330 2875392000 1460271771 = true) := ⟨by decide +kernel⟩
private def S58 : PLift (segQ (gBB 1) 2 684804034330 2875392000 1460271771 43 107 = true) := ⟨by decide +kernel⟩
private def S59 : PLift (segQ (gBB 1) 2 684804034330 2875392000 1460271771 21 65 = true) := ⟨by decide +kernel⟩
private lemma O60 : gBB 2 61 684804034330 2875392000 1460271771 = true :=
  gBB_succ (k := 1) (J := 65) (by decide +kernel) (qloop_seg (gBB 1) 2 684804034330 2875392000 1460271771 21 99979 65 S59.down (qloop_seg (gBB 1) 2 684804034330 2875392000 1460271771 43 99936 107 S58.down T57.down))

private def H61 : PLift ((gtest 169696051200 86156034489 || gBB 2 61 11606848039 169696051200 86156034489) = true) := ⟨by decide +kernel⟩
private def H62 : PLift ((gtest 10012114944000 5083206034851 || gBB 2 61 196726237 10012114944000 5083206034851) = true) := ⟨by decide +kernel⟩
private def H63 : PLift ((gtest 590714829619200 299909156056209 || gBB 2 61 3334343 590714829619200 299909156056209) = true) := ⟨by decide +kernel⟩
private def E64 : PLift (eloop (gBB 2) 3 59 40403438025509 47923200 24750369 96 714924299 727250580 = true) := ⟨by decide +kernel⟩
private def T65 : PLift (qloop (gBB 2) 3 99955 123 40403438025509 47923200 24750369 = true) := ⟨by decide +kernel⟩
private def S66 : PLift (segQ (gBB 2) 3 40403438025509 47923200 24750369 22 79 = true) := ⟨by decide +kernel⟩
private def S67 : PLift (segQ (gBB 2) 3 40403438025509 47923200 24750369 3 73 = true) := ⟨by decide +kernel⟩
private def S68 : PLift (segQ (gBB 2) 3 40403438025509 47923200 24750369 1 71 = true) := ⟨by decide +kernel⟩
private def S69 : PLift (segQ (gBB 2) 3 40403438025509 47923200 24750369 2 67 = true) := ⟨by decide +kernel⟩
private def S70 : PLift (segQ (gBB 2) 3 40403438025509 47923200 24750369 3 61 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segQ (gBB 2) 3 40403438025509 47923200 24750369 2 55 = true) := ⟨by decide +kernel⟩
private def S72 : PLift (segQ (gBB 2) 3 40403438025509 47923200 24750369 2 49 = true) := ⟨by decide +kernel⟩
private def S73 : PLift (segQ (gBB 2) 3 40403438025509 47923200 24750369 1 45 = true) := ⟨by decide +kernel⟩
private def S74 : PLift (segQ (gBB 2) 3 40403438025509 47923200 24750369 4 33 = true) := ⟨by decide +kernel⟩
private lemma O75 : gBB 3 33 40403438025509 47923200 24750369 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 4 99996 33 S74.down (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 40403438025509) (num := 47923200) (den := 24750369) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 99) (pw := 41) (s := 42) H2.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 98) (pw := 1681) (s := 1723) (rec_ok (a := gtest 82571673600 41605370289) O6) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 97) (pw := 68921) (s := 70644) H7.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 96) (pw := 2825761) (s := 2896405) H8.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 95) (pw := 115856201) (s := 118752606) H9.down E10.down)))))) (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 1 99994 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 40403438025509) (num := 47923200) (den := 24750369) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 2108620800 1064265867) O20) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 98) (pw := 1849) (s := 1893) (rec_ok (a := gtest 90718617600 45763432281) O24) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 97) (pw := 79507) (s := 81400) H25.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 96) (pw := 3418801) (s := 3500201) H26.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 95) (pw := 147008443) (s := 150508644) H27.down E28.down)))))) (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 1 99993 45 S73.down (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 1 99992 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 40403438025509) (num := 47923200) (den := 24750369) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 2300313600 1163267343) O33) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 98) (pw := 2209) (s := 2257) (rec_ok (a := gtest 108162662400 54673565121) O37) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 97) (pw := 103823) (s := 106080) H38.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 96) (pw := 4879681) (s := 4985761) H39.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 95) (pw := 229345007) (s := 234330768) H40.down E41.down)))))) (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 2 99990 49 S72.down (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 1 99989 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 40403438025509) (num := 47923200) (den := 24750369) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 99) (pw := 53) (s := 54) (rec_ok (a := gtest 2587852800 1311769557) O52) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 98) (pw := 2809) (s := 2863) H53.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 97) (pw := 148877) (s := 151740) H54.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 96) (pw := 7890481) (s := 8042221) H55.down E56.down))))) (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 2 99987 55 S71.down (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 1 99986 59 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 40403438025509) (num := 47923200) (den := 24750369) (q := 59) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 99) (pw := 59) (s := 60) (rec_ok (a := gtest 2875392000 1460271771) O60) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 98) (pw := 3481) (s := 3541) H61.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 97) (pw := 205379) (s := 208920) H62.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 40403438025509) (num := 47923200) (den := 24750369) (n := 96) (pw := 12117361) (s := 12326281) H63.down E64.down))))) (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 3 99983 61 S70.down (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 2 99981 67 S69.down (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 1 99980 71 S68.down (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 3 99977 73 S67.down (qloop_seg (gBB 2) 3 40403438025509 47923200 24750369 22 99955 79 S66.down T65.down))))))))))))))

private def H76 : PLift ((gtest 62458905600 31457718999 || gBB 2 43 31788700256 62458905600 31457718999) = true) := ⟨by decide +kernel⟩
private def T77 : PLift (qloop (gBB 1) 2 99851 447 775334152 2562302246400 1289766478959 = true) := ⟨by decide +kernel⟩
private def S78 : PLift (segQ (gBB 1) 2 775334152 2562302246400 1289766478959 44 359 = true) := ⟨by decide +kernel⟩
private def S79 : PLift (segQ (gBB 1) 2 775334152 2562302246400 1289766478959 105 149 = true) := ⟨by decide +kernel⟩
private lemma O80 : gBB 2 43 775334152 2562302246400 1289766478959 = true :=
  gBB_succ (k := 1) (J := 149) (by decide +kernel) (qloop_seg (gBB 1) 2 775334152 2562302246400 1289766478959 105 99895 149 S79.down (qloop_seg (gBB 1) 2 775334152 2562302246400 1289766478959 44 99851 359 S78.down T77.down))

private def H81 : PLift ((gtest 105055879219200 52880425637319 || gBB 2 43 18910589 105055879219200 52880425637319) = true) := ⟨by decide +kernel⟩
private def H82 : PLift ((gtest 4307292535104000 2168097451130079 || gBB 2 43 461233 4307292535104000 2168097451130079) = true) := ⟨by decide +kernel⟩
private def E83 : PLift (eloop (gBB 2) 3 41 1303336710500 1487116800 767261439 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T84 : PLift (qloop (gBB 1) 2 99881 357 30310156058 65433139200 32992241877 = true) := ⟨by decide +kernel⟩
private def S85 : PLift (segQ (gBB 1) 2 30310156058 65433139200 32992241877 73 211 = true) := ⟨by decide +kernel⟩
private def S86 : PLift (segQ (gBB 1) 2 30310156058 65433139200 32992241877 46 119 = true) := ⟨by decide +kernel⟩
private lemma O87 : gBB 2 45 30310156058 65433139200 32992241877 = true :=
  gBB_succ (k := 1) (J := 119) (by decide +kernel) (qloop_seg (gBB 1) 2 30310156058 65433139200 32992241877 46 99954 119 S86.down (qloop_seg (gBB 1) 2 30310156058 65433139200 32992241877 73 99881 211 S85.down T84.down))

private def H88 : PLift ((gtest 2815112102400 1418666400711 || gBB 2 45 704887350 2815112102400 1418666400711) = true) := ⟨by decide +kernel⟩
private def H89 : PLift ((gtest 121051307520000 61002655230573 || gBB 2 45 16392729 121051307520000 61002655230573) = true) := ⟨by decide +kernel⟩
private def H90 : PLift ((gtest 5205207710476800 2623114174914639 || gBB 2 45 381226 5205207710476800 2623114174914639) = true) := ⟨by decide +kernel⟩
private def E91 : PLift (eloop (gBB 2) 3 43 1303336710500 1487116800 767261439 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def T92 : PLift (qloop (gBB 1) 2 99903 291 27730568308 71381606400 36061287633 = true) := ⟨by decide +kernel⟩
private def S93 : PLift (segQ (gBB 1) 2 27730568308 71381606400 36061287633 64 163 = true) := ⟨by decide +kernel⟩
private def S94 : PLift (segQ (gBB 1) 2 27730568308 71381606400 36061287633 33 97 = true) := ⟨by decide +kernel⟩
private lemma O95 : gBB 2 49 27730568308 71381606400 36061287633 = true :=
  gBB_succ (k := 1) (J := 97) (by decide +kernel) (qloop_seg (gBB 1) 2 27730568308 71381606400 36061287633 33 99967 97 S94.down (qloop_seg (gBB 1) 2 27730568308 71381606400 36061287633 64 99903 163 S93.down T92.down))

private def H96 : PLift ((gtest 3356422617600 1694880518751 || gBB 2 49 590012091 3356422617600 1694880518751) = true) := ⟨by decide +kernel⟩
private def H97 : PLift ((gtest 157753350144000 79659384381297 || gBB 2 49 12553448 157753350144000 79659384381297) = true) := ⟨by decide +kernel⟩
private def H98 : PLift ((gtest 7414408943884800 3743991065920959 || gBB 2 49 267094 7414408943884800 3743991065920959) = true) := ⟨by decide +kernel⟩
private def E99 : PLift (eloop (gBB 2) 3 47 1303336710500 1487116800 767261439 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def T100 : PLift (qloop (gBB 1) 2 99922 235 24591258688 80304307200 40664856267 = true) := ⟨by decide +kernel⟩
private def S101 : PLift (segQ (gBB 1) 2 24591258688 80304307200 40664856267 69 97 = true) := ⟨by decide +kernel⟩
private def S102 : PLift (segQ (gBB 1) 2 24591258688 80304307200 40664856267 9 79 = true) := ⟨by decide +kernel⟩
private lemma O103 : gBB 2 55 24591258688 80304307200 40664856267 = true :=
  gBB_succ (k := 1) (J := 79) (by decide +kernel) (qloop_seg (gBB 1) 2 24591258688 80304307200 40664856267 9 99991 79 S102.down (qloop_seg (gBB 1) 2 24591258688 80304307200 40664856267 69 99922 97 S101.down T100.down))

private def H104 : PLift ((gtest 4257615398400 2155237382151 || gBB 2 55 463986012 4257615398400 2155237382151) = true) := ⟨by decide +kernel⟩
private def H105 : PLift ((gtest 225655103232000 114227581254003 || gBB 2 55 8754453 225655103232000 114227581254003) = true) := ⟨by decide +kernel⟩
private def H106 : PLift ((gtest 11959721958412800 6054061806462159 || gBB 2 55 165178 11959721958412800 6054061806462159) = true) := ⟨by decide +kernel⟩
private def E107 : PLift (eloop (gBB 2) 3 53 1303336710500 1487116800 767261439 96 418195493 426237714 = true) := ⟨by decide +kernel⟩
private def H108 : PLift ((gtest 89227008000 45268424901 || gBB 2 61 22090452720 89227008000 45268424901) = true) := ⟨by decide +kernel⟩
private def H109 : PLift ((gtest 5265880588800 2670837069159 || gBB 2 61 374414452 5265880588800 2670837069159) = true) := ⟨by decide +kernel⟩
private def H110 : PLift ((gtest 310688441856000 157579387080381 || gBB 2 61 6346007 310688441856000 157579387080381) = true) := ⟨by decide +kernel⟩
private def E111 : PLift (eloop (gBB 2) 3 59 1303336710500 1487116800 767261439 97 12117361 12326281 = true) := ⟨by decide +kernel⟩
private def T112 : PLift (qloop (gBB 2) 3 99953 127 1303336710500 1487116800 767261439 = true) := ⟨by decide +kernel⟩
private def S113 : PLift (segQ (gBB 2) 3 1303336710500 1487116800 767261439 13 101 = true) := ⟨by decide +kernel⟩
private def S114 : PLift (segQ (gBB 2) 3 1303336710500 1487116800 767261439 14 73 = true) := ⟨by decide +kernel⟩
private def S115 : PLift (segQ (gBB 2) 3 1303336710500 1487116800 767261439 1 71 = true) := ⟨by decide +kernel⟩
private def S116 : PLift (segQ (gBB 2) 3 1303336710500 1487116800 767261439 2 67 = true) := ⟨by decide +kernel⟩
private def S117 : PLift (segQ (gBB 2) 3 1303336710500 1487116800 767261439 3 61 = true) := ⟨by decide +kernel⟩
private def S118 : PLift (segQ (gBB 2) 3 1303336710500 1487116800 767261439 2 55 = true) := ⟨by decide +kernel⟩
private def S119 : PLift (segQ (gBB 2) 3 1303336710500 1487116800 767261439 2 49 = true) := ⟨by decide +kernel⟩
private def S120 : PLift (segQ (gBB 2) 3 1303336710500 1487116800 767261439 1 45 = true) := ⟨by decide +kernel⟩
private def S121 : PLift (segQ (gBB 2) 3 1303336710500 1487116800 767261439 4 33 = true) := ⟨by decide +kernel⟩
private lemma O122 : gBB 3 33 1303336710500 1487116800 767261439 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 4 99996 33 S121.down (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 99) (pw := 41) (s := 42) H76.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 98) (pw := 1681) (s := 1723) (rec_ok (a := gtest 2562302246400 1289766478959) O80) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 97) (pw := 68921) (s := 70644) H81.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 96) (pw := 2825761) (s := 2896405) H82.down E83.down))))) (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 1 99994 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 65433139200 32992241877) O87) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 98) (pw := 1849) (s := 1893) H88.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 97) (pw := 79507) (s := 81400) H89.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 96) (pw := 3418801) (s := 3500201) H90.down E91.down))))) (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 1 99993 45 S120.down (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 1 99992 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 71381606400 36061287633) O95) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 98) (pw := 2209) (s := 2257) H96.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 97) (pw := 103823) (s := 106080) H97.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 96) (pw := 4879681) (s := 4985761) H98.down E99.down))))) (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 2 99990 49 S119.down (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 1 99989 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 99) (pw := 53) (s := 54) (rec_ok (a := gtest 80304307200 40664856267) O103) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 98) (pw := 2809) (s := 2863) H104.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 97) (pw := 148877) (s := 151740) H105.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 96) (pw := 7890481) (s := 8042221) H106.down E107.down))))) (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 2 99987 55 S118.down (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 1 99986 59 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (q := 59) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 99) (pw := 59) (s := 60) H108.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 98) (pw := 3481) (s := 3541) H109.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 1303336710500) (num := 1487116800) (den := 767261439) (n := 97) (pw := 205379) (s := 208920) H110.down E111.down)))) (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 3 99983 61 S117.down (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 2 99981 67 S116.down (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 1 99980 71 S115.down (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 14 99966 73 S114.down (qloop_seg (gBB 2) 3 1303336710500 1487116800 767261439 13 99953 101 S113.down T112.down))))))))))))))

private def T123 : PLift (qloop (gBB 2) 3 99953 127 42043119693 46102118400 23785104609 = true) := ⟨by decide +kernel⟩
private def S124 : PLift (segQ (gBB 2) 3 42043119693 46102118400 23785104609 27 73 = true) := ⟨by decide +kernel⟩
private def S125 : PLift (segQ (gBB 2) 3 42043119693 46102118400 23785104609 3 67 = true) := ⟨by decide +kernel⟩
private def S126 : PLift (segQ (gBB 2) 3 42043119693 46102118400 23785104609 4 59 = true) := ⟨by decide +kernel⟩
private def S127 : PLift (segQ (gBB 2) 3 42043119693 46102118400 23785104609 3 53 = true) := ⟨by decide +kernel⟩
private def S128 : PLift (segQ (gBB 2) 3 42043119693 46102118400 23785104609 3 47 = true) := ⟨by decide +kernel⟩
private def S129 : PLift (segQ (gBB 2) 3 42043119693 46102118400 23785104609 7 33 = true) := ⟨by decide +kernel⟩
private lemma O130 : gBB 3 33 42043119693 46102118400 23785104609 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 42043119693 46102118400 23785104609 7 99993 33 S129.down (qloop_seg (gBB 2) 3 42043119693 46102118400 23785104609 3 99990 47 S128.down (qloop_seg (gBB 2) 3 42043119693 46102118400 23785104609 3 99987 53 S127.down (qloop_seg (gBB 2) 3 42043119693 46102118400 23785104609 4 99983 59 S126.down (qloop_seg (gBB 2) 3 42043119693 46102118400 23785104609 3 99980 67 S125.down (qloop_seg (gBB 2) 3 42043119693 46102118400 23785104609 27 99953 73 S124.down T123.down))))))

private def T131 : PLift (qloop (gBB 2) 3 99953 127 1356229667 1429167168000 737338242879 = true) := ⟨by decide +kernel⟩
private def S132 : PLift (segQ (gBB 2) 3 1356229667 1429167168000 737338242879 30 67 = true) := ⟨by decide +kernel⟩
private def S133 : PLift (segQ (gBB 2) 3 1356229667 1429167168000 737338242879 17 33 = true) := ⟨by decide +kernel⟩
private lemma O134 : gBB 3 33 1356229667 1429167168000 737338242879 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 1356229667 1429167168000 737338242879 17 99983 33 S133.down (qloop_seg (gBB 2) 3 1356229667 1429167168000 737338242879 30 99953 67 S132.down T131.down))

private def C135 : PLift (caseOK 1 1 1 1 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH136 : qsR 1 1 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 1 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O75)
    · exact (caseOK_of (q := 31) (e := 2) O122)
    · exact (caseOK_of (q := 31) (e := 3) O130)
    · exact (caseOK_of (q := 31) (e := 4) O134)
    · exact C135.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 1 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS137 : PLift (qsR 1 1 1 1 33 21 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 1 1 1 1 = true) := ⟨box_of (qs_cutA 22 (qs_split 31 1 21 QH136 QS137.down) (by decide +kernel))⟩

private def H139 : PLift ((gtest 58437550080 29428188741 || gBB 2 43 33981024411 58437550080 29428188741) = true) := ⟨by decide +kernel⟩
private def T140 : PLift (qloop (gBB 1) 2 99848 457 828805473 2397330923520 1206555738381 = true) := ⟨by decide +kernel⟩
private def S141 : PLift (segQ (gBB 1) 2 828805473 2397330923520 1206555738381 70 317 = true) := ⟨by decide +kernel⟩
private def S142 : PLift (segQ (gBB 1) 2 828805473 2397330923520 1206555738381 82 153 = true) := ⟨by decide +kernel⟩
private lemma O143 : gBB 2 43 828805473 2397330923520 1206555738381 = true :=
  gBB_succ (k := 1) (J := 153) (by decide +kernel) (qloop_seg (gBB 1) 2 828805473 2397330923520 1206555738381 82 99918 153 S142.down (qloop_seg (gBB 1) 2 828805473 2397330923520 1206555738381 70 99848 317 S141.down T140.down))

private def H144 : PLift ((gtest 98291959234560 49468785273621 || gBB 2 43 20214767 98291959234560 49468785273621) = true) := ⟨by decide +kernel⟩
private def H145 : PLift ((gtest 4029971719987200 2028220196218461 || gBB 2 43 493043 4029971719987200 2028220196218461) = true) := ⟨by decide +kernel⟩
private def E146 : PLift (eloop (gBB 2) 3 41 1393222000879 1391370240 717760701 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T147 : PLift (qloop (gBB 1) 2 99879 363 32400511648 61220290560 30863710143 = true) := ⟨by decide +kernel⟩
private def S148 : PLift (segQ (gBB 1) 2 32400511648 61220290560 30863710143 83 197 = true) := ⟨by decide +kernel⟩
private def S149 : PLift (segQ (gBB 1) 2 32400511648 61220290560 30863710143 38 121 = true) := ⟨by decide +kernel⟩
private lemma O150 : gBB 2 45 32400511648 61220290560 30863710143 = true :=
  gBB_succ (k := 1) (J := 121) (by decide +kernel) (qloop_seg (gBB 1) 2 32400511648 61220290560 30863710143 38 99962 121 S149.down (qloop_seg (gBB 1) 2 32400511648 61220290560 30863710143 83 99879 197 S148.down T147.down))

private def H151 : PLift ((gtest 2633863864320 1327139536149 || gBB 2 45 753500270 2633863864320 1327139536149) = true) := ⟨by decide +kernel⟩
private def H152 : PLift ((gtest 113257537536000 57067000054407 || gBB 2 45 17523262 113257537536000 57067000054407) = true) := ⟨by decide +kernel⟩
private def H153 : PLift ((gtest 4870075505418240 2453881002339501 || gBB 2 45 407517 4870075505418240 2453881002339501) = true) := ⟨by decide +kernel⟩
private def E154 : PLift (eloop (gBB 2) 3 43 1393222000879 1391370240 717760701 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def T155 : PLift (qloop (gBB 1) 2 99902 295 29643021295 66785771520 33734752947 = true) := ⟨by decide +kernel⟩
private def S156 : PLift (segQ (gBB 1) 2 29643021295 66785771520 33734752947 82 131 = true) := ⟨by decide +kernel⟩
private def S157 : PLift (segQ (gBB 1) 2 29643021295 66785771520 33734752947 16 99 = true) := ⟨by decide +kernel⟩
private lemma O158 : gBB 2 49 29643021295 66785771520 33734752947 = true :=
  gBB_succ (k := 1) (J := 99) (by decide +kernel) (qloop_seg (gBB 1) 2 29643021295 66785771520 33734752947 16 99984 99 S157.down (qloop_seg (gBB 1) 2 29643021295 66785771520 33734752947 82 99902 131 S156.down T155.down))

private def H159 : PLift ((gtest 3140322631680 1585533388509 || gBB 2 49 630702580 3140322631680 1585533388509) = true) := ⟨by decide +kernel⟩
private def H160 : PLift ((gtest 147596555059200 74520069259923 || gBB 2 49 13419203 147596555059200 74520069259923) = true) := ⟨by decide +kernel⟩
private def H161 : PLift ((gtest 6937039479152640 3502443255216381 || gBB 2 49 285514 6937039479152640 3502443255216381) = true) := ⟨by decide +kernel⟩
private def E162 : PLift (eloop (gBB 2) 3 47 1393222000879 1391370240 717760701 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def T163 : PLift (qloop (gBB 1) 2 99931 207 23613932218 83482214400 42347881359 = true) := ⟨by decide +kernel⟩
private def S164 : PLift (segQ (gBB 1) 2 23613932218 83482214400 42347881359 69 69 = true) := ⟨by decide +kernel⟩
private lemma O165 : gBB 2 61 23613932218 83482214400 42347881359 = true :=
  gBB_succ (k := 1) (J := 69) (by decide +kernel) (qloop_seg (gBB 1) 2 23613932218 83482214400 42347881359 69 99931 69 S164.down T163.down)

private def H166 : PLift ((gtest 4926842019840 2498525000181 || gBB 2 61 400236139 4926842019840 2498525000181) = true) := ⟨by decide +kernel⟩
private def H167 : PLift ((gtest 290685070540800 147412975010679 || gBB 2 61 6783663 290685070540800 147412975010679) = true) := ⟨by decide +kernel⟩
private def E168 : PLift (eloop (gBB 2) 3 59 1393222000879 1391370240 717760701 97 12117361 12326281 = true) := ⟨by decide +kernel⟩
private def T169 : PLift (qloop (gBB 2) 3 99953 127 1393222000879 1391370240 717760701 = true) := ⟨by decide +kernel⟩
private def S170 : PLift (segQ (gBB 2) 3 1393222000879 1391370240 717760701 15 97 = true) := ⟨by decide +kernel⟩
private def S171 : PLift (segQ (gBB 2) 3 1393222000879 1391370240 717760701 12 73 = true) := ⟨by decide +kernel⟩
private def S172 : PLift (segQ (gBB 2) 3 1393222000879 1391370240 717760701 1 71 = true) := ⟨by decide +kernel⟩
private def S173 : PLift (segQ (gBB 2) 3 1393222000879 1391370240 717760701 5 61 = true) := ⟨by decide +kernel⟩
private def S174 : PLift (segQ (gBB 2) 3 1393222000879 1391370240 717760701 5 49 = true) := ⟨by decide +kernel⟩
private def S175 : PLift (segQ (gBB 2) 3 1393222000879 1391370240 717760701 1 45 = true) := ⟨by decide +kernel⟩
private def S176 : PLift (segQ (gBB 2) 3 1393222000879 1391370240 717760701 4 33 = true) := ⟨by decide +kernel⟩
private lemma O177 : gBB 3 33 1393222000879 1391370240 717760701 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 1393222000879 1391370240 717760701 4 99996 33 S176.down (qloop_seg (gBB 2) 3 1393222000879 1391370240 717760701 1 99995 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 99) (pw := 41) (s := 42) H139.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 98) (pw := 1681) (s := 1723) (rec_ok (a := gtest 2397330923520 1206555738381) O143) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 97) (pw := 68921) (s := 70644) H144.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 96) (pw := 2825761) (s := 2896405) H145.down E146.down))))) (qloop_seg (gBB 2) 3 1393222000879 1391370240 717760701 1 99994 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 61220290560 30863710143) O150) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 98) (pw := 1849) (s := 1893) H151.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 97) (pw := 79507) (s := 81400) H152.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 96) (pw := 3418801) (s := 3500201) H153.down E154.down))))) (qloop_seg (gBB 2) 3 1393222000879 1391370240 717760701 1 99993 45 S175.down (qloop_seg (gBB 2) 3 1393222000879 1391370240 717760701 1 99992 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 66785771520 33734752947) O158) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 98) (pw := 2209) (s := 2257) H159.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 97) (pw := 103823) (s := 106080) H160.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 96) (pw := 4879681) (s := 4985761) H161.down E162.down))))) (qloop_seg (gBB 2) 3 1393222000879 1391370240 717760701 5 99987 49 S174.down (qloop_seg (gBB 2) 3 1393222000879 1391370240 717760701 1 99986 59 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (q := 59) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 99) (pw := 59) (s := 60) (rec_ok (a := gtest 83482214400 42347881359) O165) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 98) (pw := 3481) (s := 3541) H166.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 1393222000879) (num := 1391370240) (den := 717760701) (n := 97) (pw := 205379) (s := 208920) H167.down E168.down)))) (qloop_seg (gBB 2) 3 1393222000879 1391370240 717760701 5 99981 61 S173.down (qloop_seg (gBB 2) 3 1393222000879 1391370240 717760701 1 99980 71 S172.down (qloop_seg (gBB 2) 3 1393222000879 1391370240 717760701 12 99968 73 S171.down (qloop_seg (gBB 2) 3 1393222000879 1391370240 717760701 15 99953 97 S170.down T169.down)))))))))))

private def T178 : PLift (qloop (gBB 1) 2 99863 413 1045177795 1899742141440 956775014433 = true) := ⟨by decide +kernel⟩
private def S179 : PLift (segQ (gBB 1) 2 1045177795 1899742141440 956775014433 48 317 = true) := ⟨by decide +kernel⟩
private def S180 : PLift (segQ (gBB 1) 2 1045177795 1899742141440 956775014433 89 139 = true) := ⟨by decide +kernel⟩
private lemma O181 : gBB 2 45 1045177795 1899742141440 956775014433 = true :=
  gBB_succ (k := 1) (J := 139) (by decide +kernel) (qloop_seg (gBB 1) 2 1045177795 1899742141440 956775014433 89 99911 139 S180.down (qloop_seg (gBB 1) 2 1045177795 1899742141440 956775014433 48 99863 317 S179.down T178.down))

private def H182 : PLift ((gtest 81732088039680 41141325620619 || gBB 2 45 24306460 81732088039680 41141325620619) = true) := ⟨by decide +kernel⟩
private def H183 : PLift ((gtest 3514522961664000 1769077001686617 || gBB 2 45 565266 3514522961664000 1769077001686617) = true) := ⟨by decide +kernel⟩
private def E184 : PLift (eloop (gBB 2) 3 43 44942645189 43175957760 22250581731 97 3418801 3500201 = true) := ⟨by decide +kernel⟩
private def T185 : PLift (qloop (gBB 2) 3 99951 131 44942645189 43175957760 22250581731 = true) := ⟨by decide +kernel⟩
private def S186 : PLift (segQ (gBB 2) 3 44942645189 43175957760 22250581731 26 79 = true) := ⟨by decide +kernel⟩
private def S187 : PLift (segQ (gBB 2) 3 44942645189 43175957760 22250581731 4 71 = true) := ⟨by decide +kernel⟩
private def S188 : PLift (segQ (gBB 2) 3 44942645189 43175957760 22250581731 6 59 = true) := ⟨by decide +kernel⟩
private def S189 : PLift (segQ (gBB 2) 3 44942645189 43175957760 22250581731 3 53 = true) := ⟨by decide +kernel⟩
private def S190 : PLift (segQ (gBB 2) 3 44942645189 43175957760 22250581731 4 45 = true) := ⟨by decide +kernel⟩
private def S191 : PLift (segQ (gBB 2) 3 44942645189 43175957760 22250581731 5 33 = true) := ⟨by decide +kernel⟩
private lemma O192 : gBB 3 33 44942645189 43175957760 22250581731 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 44942645189 43175957760 22250581731 5 99995 33 S191.down (qloop_seg (gBB 2) 3 44942645189 43175957760 22250581731 1 99994 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 44942645189) (num := 43175957760) (den := 22250581731) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 44942645189) (num := 43175957760) (den := 22250581731) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 1899742141440 956775014433) O181) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 44942645189) (num := 43175957760) (den := 22250581731) (n := 98) (pw := 1849) (s := 1893) H182.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 44942645189) (num := 43175957760) (den := 22250581731) (n := 97) (pw := 79507) (s := 81400) H183.down E184.down)))) (qloop_seg (gBB 2) 3 44942645189 43175957760 22250581731 4 99990 45 S190.down (qloop_seg (gBB 2) 3 44942645189 43175957760 22250581731 3 99987 53 S189.down (qloop_seg (gBB 2) 3 44942645189 43175957760 22250581731 6 99981 59 S188.down (qloop_seg (gBB 2) 3 44942645189 43175957760 22250581731 4 99977 71 S187.down (qloop_seg (gBB 2) 3 44942645189 43175957760 22250581731 26 99951 79 S186.down T185.down)))))))

private def T193 : PLift (qloop (gBB 2) 3 99951 131 1449762748 1338498170880 689768033661 = true) := ⟨by decide +kernel⟩
private def S194 : PLift (segQ (gBB 2) 3 1449762748 1338498170880 689768033661 30 71 = true) := ⟨by decide +kernel⟩
private def S195 : PLift (segQ (gBB 2) 3 1449762748 1338498170880 689768033661 19 33 = true) := ⟨by decide +kernel⟩
private lemma O196 : gBB 3 33 1449762748 1338498170880 689768033661 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 1449762748 1338498170880 689768033661 19 99981 33 S195.down (qloop_seg (gBB 2) 3 1449762748 1338498170880 689768033661 30 99951 71 S194.down T193.down))

private def C197 : PLift (caseOK 1 1 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C198 : PLift (caseOK 1 1 1 2 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH199 : qsR 1 1 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 1 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O177)
    · exact (caseOK_of (q := 31) (e := 2) O192)
    · exact (caseOK_of (q := 31) (e := 3) O196)
    · exact C197.down
    · exact C198.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 1 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS200 : PLift (qsR 1 1 1 2 33 22 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 1 1 1 2 = true) := ⟨box_of (qs_cutA 23 (qs_split 31 1 22 QH199 QS200.down) (by decide +kernel))⟩

private def T202 : PLift (qloop (gBB 2) 3 99953 127 48042137961 40351334400 20815060329 = true) := ⟨by decide +kernel⟩
private def S203 : PLift (segQ (gBB 2) 3 48042137961 40351334400 20815060329 27 73 = true) := ⟨by decide +kernel⟩
private def S204 : PLift (segQ (gBB 2) 3 48042137961 40351334400 20815060329 3 67 = true) := ⟨by decide +kernel⟩
private def S205 : PLift (segQ (gBB 2) 3 48042137961 40351334400 20815060329 4 59 = true) := ⟨by decide +kernel⟩
private def S206 : PLift (segQ (gBB 2) 3 48042137961 40351334400 20815060329 3 53 = true) := ⟨by decide +kernel⟩
private def S207 : PLift (segQ (gBB 2) 3 48042137961 40351334400 20815060329 3 47 = true) := ⟨by decide +kernel⟩
private def S208 : PLift (segQ (gBB 2) 3 48042137961 40351334400 20815060329 7 33 = true) := ⟨by decide +kernel⟩
private lemma O209 : gBB 3 33 48042137961 40351334400 20815060329 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 48042137961 40351334400 20815060329 7 99993 33 S208.down (qloop_seg (gBB 2) 3 48042137961 40351334400 20815060329 3 99990 47 S207.down (qloop_seg (gBB 2) 3 48042137961 40351334400 20815060329 3 99987 53 S206.down (qloop_seg (gBB 2) 3 48042137961 40351334400 20815060329 4 99983 59 S205.down (qloop_seg (gBB 2) 3 48042137961 40351334400 20815060329 3 99980 67 S204.down (qloop_seg (gBB 2) 3 48042137961 40351334400 20815060329 27 99953 73 S203.down T202.down))))))

private def T210 : PLift (qloop (gBB 2) 3 99951 131 1549746385 1252152345600 645266870199 = true) := ⟨by decide +kernel⟩
private def S211 : PLift (segQ (gBB 2) 3 1549746385 1252152345600 645266870199 32 67 = true) := ⟨by decide +kernel⟩
private def S212 : PLift (segQ (gBB 2) 3 1549746385 1252152345600 645266870199 17 33 = true) := ⟨by decide +kernel⟩
private lemma O213 : gBB 3 33 1549746385 1252152345600 645266870199 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 1549746385 1252152345600 645266870199 17 99983 33 S212.down (qloop_seg (gBB 2) 3 1549746385 1252152345600 645266870199 32 99951 67 S211.down T210.down))

private def C214 : PLift (caseOK 1 1 1 3 31 3 = true) := ⟨by decide +kernel⟩
private def C215 : PLift (caseOK 1 1 1 3 31 4 = true) := ⟨by decide +kernel⟩
private def C216 : PLift (caseOK 1 1 1 3 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH217 : qsR 1 1 1 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 1 1 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O209)
    · exact (caseOK_of (q := 31) (e := 2) O213)
    · exact C214.down
    · exact C215.down
    · exact C216.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 1 1 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS218 : PLift (qsR 1 1 1 3 33 22 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 1 1 1 3 = true) := ⟨box_of (qs_cutA 23 (qs_split 31 1 22 QH217 QS218.down) (by decide +kernel))⟩

private def T220 : PLift (qloop (gBB 2) 3 99953 127 1656625446 1170190295040 603636749541 = true) := ⟨by decide +kernel⟩
private def S221 : PLift (segQ (gBB 2) 3 1656625446 1170190295040 603636749541 9 109 = true) := ⟨by decide +kernel⟩
private def S222 : PLift (segQ (gBB 2) 3 1656625446 1170190295040 603636749541 25 59 = true) := ⟨by decide +kernel⟩
private def S223 : PLift (segQ (gBB 2) 3 1656625446 1170190295040 603636749541 13 33 = true) := ⟨by decide +kernel⟩
private lemma O224 : gBB 3 33 1656625446 1170190295040 603636749541 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 1656625446 1170190295040 603636749541 13 99987 33 S223.down (qloop_seg (gBB 2) 3 1656625446 1170190295040 603636749541 25 99962 59 S222.down (qloop_seg (gBB 2) 3 1656625446 1170190295040 603636749541 9 99953 109 S221.down T220.down)))

private def C225 : PLift (caseOK 1 1 1 4 31 2 = true) := ⟨by decide +kernel⟩
private def C226 : PLift (caseOK 1 1 1 4 31 3 = true) := ⟨by decide +kernel⟩
private def C227 : PLift (caseOK 1 1 1 4 31 4 = true) := ⟨by decide +kernel⟩
private def C228 : PLift (caseOK 1 1 1 4 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH229 : qsR 1 1 1 4 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 1 1 4 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O224)
    · exact C225.down
    · exact C226.down
    · exact C227.down
    · exact C228.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 1 1 4 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS230 : PLift (qsR 1 1 1 4 33 22 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 1 1 1 4 = true) := ⟨box_of (qs_cutA 23 (qs_split 31 1 22 QH229 QS230.down) (by decide +kernel))⟩

private def X4 : PLift (boxOK 1 1 1 5 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 1 1 1 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 1 1 2 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def T232 : PLift (qloop (gBB 2) 3 99950 135 60574869603 32059489280 16508496123 = true) := ⟨by decide +kernel⟩
private def S233 : PLift (segQ (gBB 2) 3 60574869603 32059489280 16508496123 38 59 = true) := ⟨by decide +kernel⟩
private def S234 : PLift (segQ (gBB 2) 3 60574869603 32059489280 16508496123 12 35 = true) := ⟨by decide +kernel⟩
private lemma O235 : gBB 3 33 60574869603 32059489280 16508496123 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 60574869603 32059489280 16508496123 12 99988 35 S234.down (qloop_seg (gBB 2) 3 60574869603 32059489280 16508496123 38 99950 59 S233.down T232.down))

private def C236 : PLift (caseOK 1 1 2 2 31 2 = true) := ⟨by decide +kernel⟩
private def C237 : PLift (caseOK 1 1 2 2 31 3 = true) := ⟨by decide +kernel⟩
private def C238 : PLift (caseOK 1 1 2 2 31 4 = true) := ⟨by decide +kernel⟩
private def C239 : PLift (caseOK 1 1 2 2 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH240 : qsR 1 1 2 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 1 2 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O235)
    · exact C236.down
    · exact C237.down
    · exact C238.down
    · exact C239.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 1 2 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS241 : PLift (qsR 1 1 2 2 33 23 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 1 1 2 2 = true) := ⟨box_of (qs_cutA 24 (qs_split 31 1 23 QH240 QS241.down) (by decide +kernel))⟩

private def X8 : PLift (boxOK 1 1 2 3 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 1 1 2 4 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X10 : PLift (boxOK 1 1 2 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def T243 : PLift (qloop (gBB 1) 2 99867 399 1776209523 1117569024000 562996643643 = true) := ⟨by decide +kernel⟩
private def S244 : PLift (segQ (gBB 1) 2 1776209523 1117569024000 562996643643 133 133 = true) := ⟨by decide +kernel⟩
private lemma O245 : gBB 2 45 1776209523 1117569024000 562996643643 = true :=
  gBB_succ (k := 1) (J := 133) (by decide +kernel) (qloop_seg (gBB 1) 2 1776209523 1117569024000 562996643643 133 99867 133 S244.down T243.down)

private def H246 : PLift ((gtest 48080867328000 24208855676649 || gBB 2 45 41307198 48080867328000 24208855676649) = true) := ⟨by decide +kernel⟩
private def H247 : PLift ((gtest 2067502694400000 1040980794095907 || gBB 2 45 960632 2067502694400000 1040980794095907) = true) := ⟨by decide +kernel⟩
private def E248 : PLift (eloop (gBB 2) 3 43 76377009500 25399296000 13092945201 97 3418801 3500201 = true) := ⟨by decide +kernel⟩
private def T249 : PLift (qloop (gBB 2) 3 99952 129 76377009500 25399296000 13092945201 = true) := ⟨by decide +kernel⟩
private def S250 : PLift (segQ (gBB 2) 3 76377009500 25399296000 13092945201 14 101 = true) := ⟨by decide +kernel⟩
private def S251 : PLift (segQ (gBB 2) 3 76377009500 25399296000 13092945201 14 73 = true) := ⟨by decide +kernel⟩
private def S252 : PLift (segQ (gBB 2) 3 76377009500 25399296000 13092945201 1 71 = true) := ⟨by decide +kernel⟩
private def S253 : PLift (segQ (gBB 2) 3 76377009500 25399296000 13092945201 2 67 = true) := ⟨by decide +kernel⟩
private def S254 : PLift (segQ (gBB 2) 3 76377009500 25399296000 13092945201 4 59 = true) := ⟨by decide +kernel⟩
private def S255 : PLift (segQ (gBB 2) 3 76377009500 25399296000 13092945201 7 45 = true) := ⟨by decide +kernel⟩
private def S256 : PLift (segQ (gBB 2) 3 76377009500 25399296000 13092945201 5 33 = true) := ⟨by decide +kernel⟩
private lemma O257 : gBB 3 33 76377009500 25399296000 13092945201 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 76377009500 25399296000 13092945201 5 99995 33 S256.down (qloop_seg (gBB 2) 3 76377009500 25399296000 13092945201 1 99994 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 76377009500) (num := 25399296000) (den := 13092945201) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 76377009500) (num := 25399296000) (den := 13092945201) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 1117569024000 562996643643) O245) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 76377009500) (num := 25399296000) (den := 13092945201) (n := 98) (pw := 1849) (s := 1893) H246.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 76377009500) (num := 25399296000) (den := 13092945201) (n := 97) (pw := 79507) (s := 81400) H247.down E248.down)))) (qloop_seg (gBB 2) 3 76377009500 25399296000 13092945201 7 99987 45 S255.down (qloop_seg (gBB 2) 3 76377009500 25399296000 13092945201 4 99983 59 S254.down (qloop_seg (gBB 2) 3 76377009500 25399296000 13092945201 2 99981 67 S253.down (qloop_seg (gBB 2) 3 76377009500 25399296000 13092945201 1 99980 71 S252.down (qloop_seg (gBB 2) 3 76377009500 25399296000 13092945201 14 99966 73 S251.down (qloop_seg (gBB 2) 3 76377009500 25399296000 13092945201 14 99952 101 S250.down T249.down))))))))

private def T258 : PLift (qloop (gBB 2) 3 99950 135 2463774500 788171904000 405881301231 = true) := ⟨by decide +kernel⟩
private def S259 : PLift (segQ (gBB 2) 3 2463774500 788171904000 405881301231 4 127 = true) := ⟨by decide +kernel⟩
private def S260 : PLift (segQ (gBB 2) 3 2463774500 788171904000 405881301231 30 67 = true) := ⟨by decide +kernel⟩
private def S261 : PLift (segQ (gBB 2) 3 2463774500 788171904000 405881301231 16 35 = true) := ⟨by decide +kernel⟩
private lemma O262 : gBB 3 33 2463774500 788171904000 405881301231 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 2463774500 788171904000 405881301231 16 99984 35 S261.down (qloop_seg (gBB 2) 3 2463774500 788171904000 405881301231 30 99954 67 S260.down (qloop_seg (gBB 2) 3 2463774500 788171904000 405881301231 4 99950 127 S259.down T258.down)))

private def C263 : PLift (caseOK 1 1 3 1 31 3 = true) := ⟨by decide +kernel⟩
private def C264 : PLift (caseOK 1 1 3 1 31 4 = true) := ⟨by decide +kernel⟩
private def C265 : PLift (caseOK 1 1 3 1 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH266 : qsR 1 1 3 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 1 3 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O257)
    · exact (caseOK_of (q := 31) (e := 2) O262)
    · exact C263.down
    · exact C264.down
    · exact C265.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 1 3 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS267 : PLift (qsR 1 1 3 1 33 22 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 1 1 3 1 = true) := ⟨box_of (qs_cutA 23 (qs_split 31 1 22 QH266 QS267.down) (by decide +kernel))⟩

private def T269 : PLift (qloop (gBB 2) 3 99950 135 2633689982 737426227200 379695410829 = true) := ⟨by decide +kernel⟩
private def S270 : PLift (segQ (gBB 2) 3 2633689982 737426227200 379695410829 32 71 = true) := ⟨by decide +kernel⟩
private def S271 : PLift (segQ (gBB 2) 3 2633689982 737426227200 379695410829 18 35 = true) := ⟨by decide +kernel⟩
private lemma O272 : gBB 3 33 2633689982 737426227200 379695410829 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 2633689982 737426227200 379695410829 18 99982 35 S271.down (qloop_seg (gBB 2) 3 2633689982 737426227200 379695410829 32 99950 71 S270.down T269.down))

private def C273 : PLift (caseOK 1 1 3 2 31 2 = true) := ⟨by decide +kernel⟩
private def C274 : PLift (caseOK 1 1 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C275 : PLift (caseOK 1 1 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C276 : PLift (caseOK 1 1 3 2 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH277 : qsR 1 1 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 1 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O272)
    · exact C273.down
    · exact C274.down
    · exact C275.down
    · exact C276.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 1 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS278 : PLift (qsR 1 1 3 2 33 23 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 1 1 3 2 = true) := ⟨box_of (qs_cutA 24 (qs_split 31 1 23 QH277 QS278.down) (by decide +kernel))⟩

private def X13 : PLift (boxOK 1 1 3 3 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 1 1 3 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def T280 : PLift (qloop (gBB 2) 3 99952 129 3320739543 584185804800 301137739623 = true) := ⟨by decide +kernel⟩
private def S281 : PLift (segQ (gBB 2) 3 3320739543 584185804800 301137739623 29 71 = true) := ⟨by decide +kernel⟩
private def S282 : PLift (segQ (gBB 2) 3 3320739543 584185804800 301137739623 9 53 = true) := ⟨by decide +kernel⟩
private def S283 : PLift (segQ (gBB 2) 3 3320739543 584185804800 301137739623 10 33 = true) := ⟨by decide +kernel⟩
private lemma O284 : gBB 3 33 3320739543 584185804800 301137739623 = true :=
  gBB_succ (k := 2) (J := 33) (by decide +kernel) (qloop_seg (gBB 2) 3 3320739543 584185804800 301137739623 10 99990 33 S283.down (qloop_seg (gBB 2) 3 3320739543 584185804800 301137739623 9 99981 53 S282.down (qloop_seg (gBB 2) 3 3320739543 584185804800 301137739623 29 99952 71 S281.down T280.down)))

private def C285 : PLift (caseOK 1 1 4 1 31 2 = true) := ⟨by decide +kernel⟩
private def C286 : PLift (caseOK 1 1 4 1 31 3 = true) := ⟨by decide +kernel⟩
private def C287 : PLift (caseOK 1 1 4 1 31 4 = true) := ⟨by decide +kernel⟩
private def C288 : PLift (caseOK 1 1 4 1 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH289 : qsR 1 1 4 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 1 4 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O284)
    · exact C285.down
    · exact C286.down
    · exact C287.down
    · exact C288.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 1 4 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS290 : PLift (qsR 1 1 4 1 33 22 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 1 1 4 1 = true) := ⟨box_of (qs_cutA 23 (qs_split 31 1 22 QH289 QS290.down) (by decide +kernel))⟩

private def X16 : PLift (boxOK 1 1 4 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 1 1 4 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 1 1 5 1 = true) := ⟨box_of (qs_cutA 23 (by decide +kernel) (by decide +kernel))⟩
private def X19 : PLift (boxOK 1 1 5 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X20 : PLift (boxOK 1 1 6 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def H292 : PLift ((gtest 38343352320 19280537451 || gBB 2 43 51865774102 38343352320 19280537451) = true) := ⟨by decide +kernel⟩
private def T293 : PLift (qloop (gBB 1) 2 99804 589 1265018880 1572990382080 790502035491 = true) := ⟨by decide +kernel⟩
private def S294 : PLift (segQ (gBB 1) 2 1265018880 1572990382080 790502035491 138 313 = true) := ⟨by decide +kernel⟩
private def S295 : PLift (segQ (gBB 1) 2 1265018880 1572990382080 790502035491 58 197 = true) := ⟨by decide +kernel⟩
private lemma O296 : gBB 2 43 1265018880 1572990382080 790502035491 = true :=
  gBB_succ (k := 1) (J := 197) (by decide +kernel) (qloop_seg (gBB 1) 2 1265018880 1572990382080 790502035491 58 99942 197 S295.down (qloop_seg (gBB 1) 2 1265018880 1572990382080 790502035491 138 99804 313 S294.down T293.down))

private def H297 : PLift ((gtest 64493518602240 32410583455131 || gBB 2 43 30854119 64493518602240 32410583455131) = true) := ⟨by decide +kernel⟩
private def H298 : PLift ((gtest 2644235175628800 1328833921660371 || gBB 2 43 752539 2644235175628800 1328833921660371) = true) := ⟨by decide +kernel⟩
private def E299 : PLift (eloop (gBB 2) 3 41 2126496738184 912936960 470257011 96 115856201 118752606 = true) := ⟨by decide +kernel⟩
private def T300 : PLift (qloop (gBB 1) 2 99853 443 49453412515 40169226240 20221051473 = true) := ⟨by decide +kernel⟩
private def S301 : PLift (segQ (gBB 1) 2 49453412515 40169226240 20221051473 87 269 = true) := ⟨by decide +kernel⟩
private def S302 : PLift (segQ (gBB 1) 2 49453412515 40169226240 20221051473 48 173 = true) := ⟨by decide +kernel⟩
private def S303 : PLift (segQ (gBB 1) 2 49453412515 40169226240 20221051473 12 149 = true) := ⟨by decide +kernel⟩
private lemma O304 : gBB 2 45 49453412515 40169226240 20221051473 = true :=
  gBB_succ (k := 1) (J := 149) (by decide +kernel) (qloop_seg (gBB 1) 2 49453412515 40169226240 20221051473 12 99988 149 S303.down (qloop_seg (gBB 1) 2 49453412515 40169226240 20221051473 48 99940 173 S302.down (qloop_seg (gBB 1) 2 49453412515 40169226240 20221051473 87 99853 269 S301.down T300.down)))

private def T305 : PLift (qloop (gBB 1) 2 99840 481 1150079360 1728189665280 869505213339 = true) := ⟨by decide +kernel⟩
private def S306 : PLift (segQ (gBB 1) 2 1150079360 1728189665280 869505213339 99 283 = true) := ⟨by decide +kernel⟩
private def S307 : PLift (segQ (gBB 1) 2 1150079360 1728189665280 869505213339 61 161 = true) := ⟨by decide +kernel⟩
private lemma O308 : gBB 2 45 1150079360 1728189665280 869505213339 = true :=
  gBB_succ (k := 1) (J := 161) (by decide +kernel) (qloop_seg (gBB 1) 2 1150079360 1728189665280 869505213339 61 99939 161 S307.down (qloop_seg (gBB 1) 2 1150079360 1728189665280 869505213339 99 99840 283 S306.down T305.down))

private def H309 : PLift ((gtest 74313068544000 37388724173577 || gBB 2 45 26746031 74313068544000 37388724173577) = true) := ⟨by decide +kernel⟩
private def H310 : PLift ((gtest 3195462860328960 1607715139463811 || gBB 2 45 622000 3195462860328960 1607715139463811) = true) := ⟨by decide +kernel⟩
private def E311 : PLift (eloop (gBB 2) 3 43 2126496738184 912936960 470257011 96 147008443 150508644 = true) := ⟨by decide +kernel⟩
private def T312 : PLift (qloop (gBB 1) 2 99885 345 45244611450 43820974080 22102079517 = true) := ⟨by decide +kernel⟩
private def S313 : PLift (segQ (gBB 1) 2 45244611450 43820974080 22102079517 53 239 = true) := ⟨by decide +kernel⟩
private def S314 : PLift (segQ (gBB 1) 2 45244611450 43820974080 22102079517 62 115 = true) := ⟨by decide +kernel⟩
private lemma O315 : gBB 2 49 45244611450 43820974080 22102079517 = true :=
  gBB_succ (k := 1) (J := 115) (by decide +kernel) (qloop_seg (gBB 1) 2 45244611450 43820974080 22102079517 62 99938 115 S314.down (qloop_seg (gBB 1) 2 45244611450 43820974080 22102079517 53 99885 239 S313.down T312.down))

private def H316 : PLift ((gtest 2060498718720 1038797737299 || gBB 2 49 962651307 2060498718720 1038797737299) = true) := ⟨by decide +kernel⟩
private def H317 : PLift ((gtest 96844352716800 48823493653053 || gBB 2 49 20481942 96844352716800 48823493653053) = true) := ⟨by decide +kernel⟩
private def H318 : PLift ((gtest 4551685490626560 2294704201693491 || gBB 2 49 435786 4551685490626560 2294704201693491) = true) := ⟨by decide +kernel⟩
private def E319 : PLift (eloop (gBB 2) 3 47 2126496738184 912936960 470257011 96 229345007 234330768 = true) := ⟨by decide +kernel⟩
private def T320 : PLift (qloop (gBB 1) 2 99910 271 40122579965 49298595840 24923621583 = true) := ⟨by decide +kernel⟩
private def S321 : PLift (segQ (gBB 1) 2 40122579965 49298595840 24923621583 36 199 = true) := ⟨by decide +kernel⟩
private def S322 : PLift (segQ (gBB 1) 2 40122579965 49298595840 24923621583 54 91 = true) := ⟨by decide +kernel⟩
private lemma O323 : gBB 2 55 40122579965 49298595840 24923621583 = true :=
  gBB_succ (k := 1) (J := 91) (by decide +kernel) (qloop_seg (gBB 1) 2 40122579965 49298595840 24923621583 54 99946 91 S322.down (qloop_seg (gBB 1) 2 40122579965 49298595840 24923621583 36 99910 199 S321.down T320.down))

private def H324 : PLift ((gtest 2613738516480 1320951943899 || gBB 2 55 757029810 2613738516480 1320951943899) = true) := ⟨by decide +kernel⟩
private def H325 : PLift ((gtest 138529054310400 70010453026647 || gBB 2 55 14283581 138529054310400 70010453026647) = true) := ⟨by decide +kernel⟩
private def H326 : PLift ((gtest 7342040791388160 3710554010412291 || gBB 2 55 269501 7342040791388160 3710554010412291) = true) := ⟨by decide +kernel⟩
private def E327 : PLift (eloop (gBB 2) 3 53 2126496738184 912936960 470257011 96 418195493 426237714 = true) := ⟨by decide +kernel⟩
private def T328 : PLift (qloop (gBB 1) 2 99923 231 36042317596 54776217600 27745163649 = true) := ⟨by decide +kernel⟩
private def S329 : PLift (segQ (gBB 1) 2 36042317596 54776217600 27745163649 10 211 = true) := ⟨by decide +kernel⟩
private def S330 : PLift (segQ (gBB 1) 2 36042317596 54776217600 27745163649 67 77 = true) := ⟨by decide +kernel⟩
private lemma O331 : gBB 2 61 36042317596 54776217600 27745163649 = true :=
  gBB_succ (k := 1) (J := 77) (by decide +kernel) (qloop_seg (gBB 1) 2 36042317596 54776217600 27745163649 67 99933 77 S330.down (qloop_seg (gBB 1) 2 36042317596 54776217600 27745163649 10 99923 211 S329.down T328.down))

private def H332 : PLift ((gtest 3232709775360 1636964655291 || gBB 2 61 610886738 3232709775360 1636964655291) = true) := ⟨by decide +kernel⟩
private def H333 : PLift ((gtest 190730789683200 96580914662169 || gBB 2 61 10354012 190730789683200 96580914662169) = true) := ⟨by decide +kernel⟩
private def E334 : PLift (eloop (gBB 2) 3 59 2126496738184 912936960 470257011 97 12117361 12326281 = true) := ⟨by decide +kernel⟩
private def T335 : PLift (qloop (gBB 2) 3 99951 133 2126496738184 912936960 470257011 = true) := ⟨by decide +kernel⟩
private def S336 : PLift (segQ (gBB 2) 3 2126496738184 912936960 470257011 22 89 = true) := ⟨by decide +kernel⟩
private def S337 : PLift (segQ (gBB 2) 3 2126496738184 912936960 470257011 8 73 = true) := ⟨by decide +kernel⟩
private def S338 : PLift (segQ (gBB 2) 3 2126496738184 912936960 470257011 1 71 = true) := ⟨by decide +kernel⟩
private def S339 : PLift (segQ (gBB 2) 3 2126496738184 912936960 470257011 2 67 = true) := ⟨by decide +kernel⟩
private def S340 : PLift (segQ (gBB 2) 3 2126496738184 912936960 470257011 3 61 = true) := ⟨by decide +kernel⟩
private def S341 : PLift (segQ (gBB 2) 3 2126496738184 912936960 470257011 2 55 = true) := ⟨by decide +kernel⟩
private def S342 : PLift (segQ (gBB 2) 3 2126496738184 912936960 470257011 2 49 = true) := ⟨by decide +kernel⟩
private def S343 : PLift (segQ (gBB 2) 3 2126496738184 912936960 470257011 1 45 = true) := ⟨by decide +kernel⟩
private def S344 : PLift (segQ (gBB 2) 3 2126496738184 912936960 470257011 3 35 = true) := ⟨by decide +kernel⟩
private lemma O345 : gBB 3 33 2126496738184 912936960 470257011 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 3 99997 35 S344.down (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 1 99996 41 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2126496738184) (num := 912936960) (den := 470257011) (q := 41) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 99) (pw := 41) (s := 42) H292.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 98) (pw := 1681) (s := 1723) (rec_ok (a := gtest 1572990382080 790502035491) O296) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 97) (pw := 68921) (s := 70644) H297.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 41) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 96) (pw := 2825761) (s := 2896405) H298.down E299.down))))) (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 1 99995 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2126496738184) (num := 912936960) (den := 470257011) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 40169226240 20221051473) O304) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 98) (pw := 1849) (s := 1893) (rec_ok (a := gtest 1728189665280 869505213339) O308) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 97) (pw := 79507) (s := 81400) H309.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 96) (pw := 3418801) (s := 3500201) H310.down E311.down))))) (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 1 99994 45 S343.down (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 1 99993 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2126496738184) (num := 912936960) (den := 470257011) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 99) (pw := 47) (s := 48) (rec_ok (a := gtest 43820974080 22102079517) O315) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 98) (pw := 2209) (s := 2257) H316.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 97) (pw := 103823) (s := 106080) H317.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 96) (pw := 4879681) (s := 4985761) H318.down E319.down))))) (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 2 99991 49 S342.down (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 1 99990 53 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2126496738184) (num := 912936960) (den := 470257011) (q := 53) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 99) (pw := 53) (s := 54) (rec_ok (a := gtest 49298595840 24923621583) O323) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 98) (pw := 2809) (s := 2863) H324.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 97) (pw := 148877) (s := 151740) H325.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 53) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 96) (pw := 7890481) (s := 8042221) H326.down E327.down))))) (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 2 99988 55 S341.down (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 1 99987 59 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 2126496738184) (num := 912936960) (den := 470257011) (q := 59) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 99) (pw := 59) (s := 60) (rec_ok (a := gtest 54776217600 27745163649) O331) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 98) (pw := 3481) (s := 3541) H332.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 59) (cap := 2126496738184) (num := 912936960) (den := 470257011) (n := 97) (pw := 205379) (s := 208920) H333.down E334.down)))) (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 3 99984 61 S340.down (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 2 99982 67 S339.down (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 1 99981 71 S338.down (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 8 99973 73 S337.down (qloop_seg (gBB 2) 3 2126496738184 912936960 470257011 22 99951 89 S336.down T335.down))))))))))))))

private def T346 : PLift (qloop (gBB 1) 2 99827 521 1595271371 1246501301760 626852595663 = true) := ⟨by decide +kernel⟩
private def S347 : PLift (segQ (gBB 1) 2 1595271371 1246501301760 626852595663 125 271 = true) := ⟨by decide +kernel⟩
private def S348 : PLift (segQ (gBB 1) 2 1595271371 1246501301760 626852595663 48 175 = true) := ⟨by decide +kernel⟩
private lemma O349 : gBB 2 45 1595271371 1246501301760 626852595663 = true :=
  gBB_succ (k := 1) (J := 175) (by decide +kernel) (qloop_seg (gBB 1) 2 1595271371 1246501301760 626852595663 48 99952 175 S348.down (qloop_seg (gBB 1) 2 1595271371 1246501301760 626852595663 125 99827 271 S347.down T346.down))

private def H350 : PLift ((gtest 53627885550720 26954661613509 || gBB 2 45 37099334 53627885550720 26954661613509) = true) := ⟨by decide +kernel⟩
private def H351 : PLift ((gtest 2306027408256000 1159050449380887 || gBB 2 45 862775 2306027408256000 1159050449380887) = true) := ⟨by decide +kernel⟩
private def E352 : PLift (eloop (gBB 2) 3 43 68596668973 28329575040 14577967341 97 3418801 3500201 = true) := ⟨by decide +kernel⟩
private def T353 : PLift (qloop (gBB 2) 3 99949 137 68596668973 28329575040 14577967341 = true) := ⟨by decide +kernel⟩
private def S354 : PLift (segQ (gBB 2) 3 68596668973 28329575040 14577967341 24 89 = true) := ⟨by decide +kernel⟩
private def S355 : PLift (segQ (gBB 2) 3 68596668973 28329575040 14577967341 8 73 = true) := ⟨by decide +kernel⟩
private def S356 : PLift (segQ (gBB 2) 3 68596668973 28329575040 14577967341 1 71 = true) := ⟨by decide +kernel⟩
private def S357 : PLift (segQ (gBB 2) 3 68596668973 28329575040 14577967341 2 67 = true) := ⟨by decide +kernel⟩
private def S358 : PLift (segQ (gBB 2) 3 68596668973 28329575040 14577967341 4 59 = true) := ⟨by decide +kernel⟩
private def S359 : PLift (segQ (gBB 2) 3 68596668973 28329575040 14577967341 3 53 = true) := ⟨by decide +kernel⟩
private def S360 : PLift (segQ (gBB 2) 3 68596668973 28329575040 14577967341 4 45 = true) := ⟨by decide +kernel⟩
private def S361 : PLift (segQ (gBB 2) 3 68596668973 28329575040 14577967341 4 35 = true) := ⟨by decide +kernel⟩
private lemma O362 : gBB 3 33 68596668973 28329575040 14577967341 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 68596668973 28329575040 14577967341 4 99996 35 S361.down (qloop_seg (gBB 2) 3 68596668973 28329575040 14577967341 1 99995 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 68596668973) (num := 28329575040) (den := 14577967341) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 68596668973) (num := 28329575040) (den := 14577967341) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 1246501301760 626852595663) O349) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 68596668973) (num := 28329575040) (den := 14577967341) (n := 98) (pw := 1849) (s := 1893) H350.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 68596668973) (num := 28329575040) (den := 14577967341) (n := 97) (pw := 79507) (s := 81400) H351.down E352.down)))) (qloop_seg (gBB 2) 3 68596668973 28329575040 14577967341 4 99991 45 S360.down (qloop_seg (gBB 2) 3 68596668973 28329575040 14577967341 3 99988 53 S359.down (qloop_seg (gBB 2) 3 68596668973 28329575040 14577967341 4 99984 59 S358.down (qloop_seg (gBB 2) 3 68596668973 28329575040 14577967341 2 99982 67 S357.down (qloop_seg (gBB 2) 3 68596668973 28329575040 14577967341 1 99981 71 S356.down (qloop_seg (gBB 2) 3 68596668973 28329575040 14577967341 8 99973 73 S355.down (qloop_seg (gBB 2) 3 68596668973 28329575040 14577967341 24 99949 89 S354.down T353.down)))))))))

private def T363 : PLift (qloop (gBB 2) 3 99949 137 2212795773 878245355520 451916987571 = true) := ⟨by decide +kernel⟩
private def S364 : PLift (segQ (gBB 2) 3 2212795773 878245355520 451916987571 35 67 = true) := ⟨by decide +kernel⟩
private def S365 : PLift (segQ (gBB 2) 3 2212795773 878245355520 451916987571 16 35 = true) := ⟨by decide +kernel⟩
private lemma O366 : gBB 3 33 2212795773 878245355520 451916987571 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 2212795773 878245355520 451916987571 16 99984 35 S365.down (qloop_seg (gBB 2) 3 2212795773 878245355520 451916987571 35 99949 67 S364.down T363.down))

private def C367 : PLift (caseOK 1 2 1 1 31 4 = true) := ⟨by decide +kernel⟩
private def C368 : PLift (caseOK 1 2 1 1 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH369 : qsR 1 2 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 2 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O345)
    · exact (caseOK_of (q := 31) (e := 2) O362)
    · exact (caseOK_of (q := 31) (e := 3) O366)
    · exact C367.down
    · exact C368.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 2 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS370 : PLift (qsR 1 2 1 1 33 23 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 1 2 1 1 = true) := ⟨box_of (qs_cutA 24 (qs_split 31 1 23 QH369 QS370.down) (by decide +kernel))⟩

private def T372 : PLift (qloop (gBB 1) 2 99823 533 1705290086 1166246535168 586410492717 = true) := ⟨by decide +kernel⟩
private def S373 : PLift (segQ (gBB 1) 2 1705290086 1166246535168 586410492717 126 281 = true) := ⟨by decide +kernel⟩
private def S374 : PLift (segQ (gBB 1) 2 1705290086 1166246535168 586410492717 51 179 = true) := ⟨by decide +kernel⟩
private lemma O375 : gBB 2 45 1705290086 1166246535168 586410492717 = true :=
  gBB_succ (k := 1) (J := 179) (by decide +kernel) (qloop_seg (gBB 1) 2 1705290086 1166246535168 586410492717 51 99949 179 S374.down (qloop_seg (gBB 1) 2 1705290086 1166246535168 586410492717 126 99823 281 S373.down T372.down))

private def H376 : PLift ((gtest 50175106615296 25215651186831 || gBB 2 45 39657908 50175106615296 25215651186831) = true) := ⟨by decide +kernel⟩
private def H377 : PLift ((gtest 2157556090060800 1084273001033733 || gBB 2 45 922276 2157556090060800 1084273001033733) = true) := ⟨by decide +kernel⟩
private def E378 : PLift (eloop (gBB 2) 3 43 73327473730 26505603072 13637453319 97 3418801 3500201 = true) := ⟨by decide +kernel⟩
private def H379 : PLift ((gtest 1272268947456 640960305993 || gBB 2 49 1560159015 1272268947456 640960305993) = true) := ⟨by decide +kernel⟩
private def H380 : PLift ((gtest 59823146133504 30125134381671 || gBB 2 49 33194872 59823146133504 30125134381671) = true) := ⟨by decide +kernel⟩
private def H381 : PLift ((gtest 2811714373877760 1415881315938537 || gBB 2 49 706273 2811714373877760 1415881315938537) = true) := ⟨by decide +kernel⟩
private def E382 : PLift (eloop (gBB 2) 3 47 73327473730 26505603072 13637453319 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T383 : PLift (qloop (gBB 2) 3 99948 139 73327473730 26505603072 13637453319 = true) := ⟨by decide +kernel⟩
private def S384 : PLift (segQ (gBB 2) 3 73327473730 26505603072 13637453319 25 89 = true) := ⟨by decide +kernel⟩
private def S385 : PLift (segQ (gBB 2) 3 73327473730 26505603072 13637453319 8 73 = true) := ⟨by decide +kernel⟩
private def S386 : PLift (segQ (gBB 2) 3 73327473730 26505603072 13637453319 1 71 = true) := ⟨by decide +kernel⟩
private def S387 : PLift (segQ (gBB 2) 3 73327473730 26505603072 13637453319 6 59 = true) := ⟨by decide +kernel⟩
private def S388 : PLift (segQ (gBB 2) 3 73327473730 26505603072 13637453319 5 49 = true) := ⟨by decide +kernel⟩
private def S389 : PLift (segQ (gBB 2) 3 73327473730 26505603072 13637453319 1 45 = true) := ⟨by decide +kernel⟩
private def S390 : PLift (segQ (gBB 2) 3 73327473730 26505603072 13637453319 4 35 = true) := ⟨by decide +kernel⟩
private lemma O391 : gBB 3 33 73327473730 26505603072 13637453319 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 73327473730 26505603072 13637453319 4 99996 35 S390.down (qloop_seg (gBB 2) 3 73327473730 26505603072 13637453319 1 99995 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 73327473730) (num := 26505603072) (den := 13637453319) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 73327473730) (num := 26505603072) (den := 13637453319) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 1166246535168 586410492717) O375) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 73327473730) (num := 26505603072) (den := 13637453319) (n := 98) (pw := 1849) (s := 1893) H376.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 73327473730) (num := 26505603072) (den := 13637453319) (n := 97) (pw := 79507) (s := 81400) H377.down E378.down)))) (qloop_seg (gBB 2) 3 73327473730 26505603072 13637453319 1 99994 45 S389.down (qloop_seg (gBB 2) 3 73327473730 26505603072 13637453319 1 99993 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 73327473730) (num := 26505603072) (den := 13637453319) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 73327473730) (num := 26505603072) (den := 13637453319) (n := 99) (pw := 47) (s := 48) H379.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 73327473730) (num := 26505603072) (den := 13637453319) (n := 98) (pw := 2209) (s := 2257) H380.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 73327473730) (num := 26505603072) (den := 13637453319) (n := 97) (pw := 103823) (s := 106080) H381.down E382.down)))) (qloop_seg (gBB 2) 3 73327473730 26505603072 13637453319 5 99988 49 S388.down (qloop_seg (gBB 2) 3 73327473730 26505603072 13637453319 6 99982 59 S387.down (qloop_seg (gBB 2) 3 73327473730 26505603072 13637453319 1 99981 71 S386.down (qloop_seg (gBB 2) 3 73327473730 26505603072 13637453319 8 99973 73 S385.down (qloop_seg (gBB 2) 3 73327473730 26505603072 13637453319 25 99948 89 S384.down T383.down)))))))))

private def T392 : PLift (qloop (gBB 2) 3 99947 143 2365402378 822501995328 422761052889 = true) := ⟨by decide +kernel⟩
private def S393 : PLift (segQ (gBB 2) 3 2365402378 822501995328 422761052889 36 71 = true) := ⟨by decide +kernel⟩
private def S394 : PLift (segQ (gBB 2) 3 2365402378 822501995328 422761052889 17 37 = true) := ⟨by decide +kernel⟩
private lemma O395 : gBB 3 33 2365402378 822501995328 422761052889 = true :=
  gBB_succ (k := 2) (J := 37) (by decide +kernel) (qloop_seg (gBB 2) 3 2365402378 822501995328 422761052889 17 99983 37 S394.down (qloop_seg (gBB 2) 3 2365402378 822501995328 422761052889 36 99947 71 S393.down T392.down))

private def C396 : PLift (caseOK 1 2 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C397 : PLift (caseOK 1 2 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C398 : PLift (caseOK 1 2 1 2 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH399 : qsR 1 2 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 2 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O391)
    · exact (caseOK_of (q := 31) (e := 2) O395)
    · exact C396.down
    · exact C397.down
    · exact C398.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 2 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS400 : PLift (qsR 1 2 1 2 33 24 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 1 2 1 2 = true) := ⟨box_of (qs_cutA 25 (qs_split 31 1 24 QH399 QS400.down) (by decide +kernel))⟩

private def T402 : PLift (qloop (gBB 2) 3 99948 139 2528533576 768692920320 395486146251 = true) := ⟨by decide +kernel⟩
private def S403 : PLift (segQ (gBB 2) 3 2528533576 768692920320 395486146251 30 79 = true) := ⟨by decide +kernel⟩
private def S404 : PLift (segQ (gBB 2) 3 2528533576 768692920320 395486146251 10 59 = true) := ⟨by decide +kernel⟩
private def S405 : PLift (segQ (gBB 2) 3 2528533576 768692920320 395486146251 12 35 = true) := ⟨by decide +kernel⟩
private lemma O406 : gBB 3 33 2528533576 768692920320 395486146251 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 2528533576 768692920320 395486146251 12 99988 35 S405.down (qloop_seg (gBB 2) 3 2528533576 768692920320 395486146251 10 99978 59 S404.down (qloop_seg (gBB 2) 3 2528533576 768692920320 395486146251 30 99948 79 S403.down T402.down)))

private def C407 : PLift (caseOK 1 2 1 3 31 2 = true) := ⟨by decide +kernel⟩
private def C408 : PLift (caseOK 1 2 1 3 31 3 = true) := ⟨by decide +kernel⟩
private def C409 : PLift (caseOK 1 2 1 3 31 4 = true) := ⟨by decide +kernel⟩
private def C410 : PLift (caseOK 1 2 1 3 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH411 : qsR 1 2 1 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 2 1 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O406)
    · exact C407.down
    · exact C408.down
    · exact C409.down
    · exact C410.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 2 1 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS412 : PLift (qsR 1 2 1 3 33 24 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 1 2 1 3 = true) := ⟨box_of (qs_cutA 25 (qs_split 31 1 24 QH411 QS412.down) (by decide +kernel))⟩

private def X24 : PLift (boxOK 1 2 1 4 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 1 2 1 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 1 2 2 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 1 2 2 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 1 2 2 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 1 2 2 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def T414 : PLift (qloop (gBB 2) 3 99947 143 4019842605 483856588800 248765958819 = true) := ⟨by decide +kernel⟩
private def S415 : PLift (segQ (gBB 2) 3 4019842605 483856588800 248765958819 27 89 = true) := ⟨by decide +kernel⟩
private def S416 : PLift (segQ (gBB 2) 3 4019842605 483856588800 248765958819 11 67 = true) := ⟨by decide +kernel⟩
private def S417 : PLift (segQ (gBB 2) 3 4019842605 483856588800 248765958819 15 37 = true) := ⟨by decide +kernel⟩
private lemma O418 : gBB 3 33 4019842605 483856588800 248765958819 = true :=
  gBB_succ (k := 2) (J := 37) (by decide +kernel) (qloop_seg (gBB 2) 3 4019842605 483856588800 248765958819 15 99985 37 S417.down (qloop_seg (gBB 2) 3 4019842605 483856588800 248765958819 11 99974 67 S416.down (qloop_seg (gBB 2) 3 4019842605 483856588800 248765958819 27 99947 89 S415.down T414.down)))

private def C419 : PLift (caseOK 1 2 3 1 31 2 = true) := ⟨by decide +kernel⟩
private def C420 : PLift (caseOK 1 2 3 1 31 3 = true) := ⟨by decide +kernel⟩
private def C421 : PLift (caseOK 1 2 3 1 31 4 = true) := ⟨by decide +kernel⟩
private def C422 : PLift (caseOK 1 2 3 1 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH423 : qsR 1 2 3 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 2 3 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O418)
    · exact C419.down
    · exact C420.down
    · exact C421.down
    · exact C422.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 2 3 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS424 : PLift (qsR 1 2 3 1 33 24 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 1 2 3 1 = true) := ⟨box_of (qs_cutA 25 (qs_split 31 1 24 QH423 QS424.down) (by decide +kernel))⟩

private def X31 : PLift (boxOK 1 2 3 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 1 2 3 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 1 2 4 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 1 2 4 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 1 2 5 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def T426 : PLift (qloop (gBB 1) 2 99850 451 2602811185 763320729600 384199977987 = true) := ⟨by decide +kernel⟩
private def S427 : PLift (segQ (gBB 1) 2 2602811185 763320729600 384199977987 87 277 = true) := ⟨by decide +kernel⟩
private def S428 : PLift (segQ (gBB 1) 2 2602811185 763320729600 384199977987 63 151 = true) := ⟨by decide +kernel⟩
private lemma O429 : gBB 2 45 2602811185 763320729600 384199977987 = true :=
  gBB_succ (k := 1) (J := 151) (by decide +kernel) (qloop_seg (gBB 1) 2 2602811185 763320729600 384199977987 63 99937 151 S428.down (qloop_seg (gBB 1) 2 2602811185 763320729600 384199977987 87 99850 277 S427.down T426.down))

private def H430 : PLift ((gtest 32840139571200 16520599053441 || gBB 2 45 60530492 32840139571200 16520599053441) = true) := ⟨by decide +kernel⟩
private def H431 : PLift ((gtest 1412143349760000 710385759297963 || gBB 2 45 1407685 1412143349760000 710385759297963) = true) := ⟨by decide +kernel⟩
private def E432 : PLift (eloop (gBB 2) 3 43 111920880957 17348198400 8934883209 97 3418801 3500201 = true) := ⟨by decide +kernel⟩
private def H433 : PLift ((gtest 832713523200 419939510823 || gBB 2 49 2381295339 832713523200 419939510823) = true) := ⟨by decide +kernel⟩
private def H434 : PLift ((gtest 39154883788800 19737157008681 || gBB 2 49 50665858 39154883788800 19737157008681) = true) := ⟨by decide +kernel⟩
private def H435 : PLift ((gtest 1840296886272000 927646379408007 || gBB 2 49 1077996 1840296886272000 927646379408007) = true) := ⟨by decide +kernel⟩
private def E436 : PLift (eloop (gBB 2) 3 47 111920880957 17348198400 8934883209 97 4879681 4985761 = true) := ⟨by decide +kernel⟩
private def T437 : PLift (qloop (gBB 2) 3 99951 133 111920880957 17348198400 8934883209 = true) := ⟨by decide +kernel⟩
private def S438 : PLift (segQ (gBB 2) 3 111920880957 17348198400 8934883209 22 89 = true) := ⟨by decide +kernel⟩
private def S439 : PLift (segQ (gBB 2) 3 111920880957 17348198400 8934883209 8 73 = true) := ⟨by decide +kernel⟩
private def S440 : PLift (segQ (gBB 2) 3 111920880957 17348198400 8934883209 1 71 = true) := ⟨by decide +kernel⟩
private def S441 : PLift (segQ (gBB 2) 3 111920880957 17348198400 8934883209 5 61 = true) := ⟨by decide +kernel⟩
private def S442 : PLift (segQ (gBB 2) 3 111920880957 17348198400 8934883209 1 59 = true) := ⟨by decide +kernel⟩
private def S443 : PLift (segQ (gBB 2) 3 111920880957 17348198400 8934883209 5 49 = true) := ⟨by decide +kernel⟩
private def S444 : PLift (segQ (gBB 2) 3 111920880957 17348198400 8934883209 1 45 = true) := ⟨by decide +kernel⟩
private def S445 : PLift (segQ (gBB 2) 3 111920880957 17348198400 8934883209 4 35 = true) := ⟨by decide +kernel⟩
private lemma O446 : gBB 3 33 111920880957 17348198400 8934883209 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 111920880957 17348198400 8934883209 4 99996 35 S445.down (qloop_seg (gBB 2) 3 111920880957 17348198400 8934883209 1 99995 43 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 111920880957) (num := 17348198400) (den := 8934883209) (q := 43) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 111920880957) (num := 17348198400) (den := 8934883209) (n := 99) (pw := 43) (s := 44) (rec_ok (a := gtest 763320729600 384199977987) O429) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 111920880957) (num := 17348198400) (den := 8934883209) (n := 98) (pw := 1849) (s := 1893) H430.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 43) (cap := 111920880957) (num := 17348198400) (den := 8934883209) (n := 97) (pw := 79507) (s := 81400) H431.down E432.down)))) (qloop_seg (gBB 2) 3 111920880957 17348198400 8934883209 1 99994 45 S444.down (qloop_seg (gBB 2) 3 111920880957 17348198400 8934883209 1 99993 47 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 111920880957) (num := 17348198400) (den := 8934883209) (q := 47) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 111920880957) (num := 17348198400) (den := 8934883209) (n := 99) (pw := 47) (s := 48) H433.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 111920880957) (num := 17348198400) (den := 8934883209) (n := 98) (pw := 2209) (s := 2257) H434.down (eloop_cons (rec := (gBB 2)) (j := 3) (q := 47) (cap := 111920880957) (num := 17348198400) (den := 8934883209) (n := 97) (pw := 103823) (s := 106080) H435.down E436.down)))) (qloop_seg (gBB 2) 3 111920880957 17348198400 8934883209 5 99988 49 S443.down (qloop_seg (gBB 2) 3 111920880957 17348198400 8934883209 1 99987 59 S442.down (qloop_seg (gBB 2) 3 111920880957 17348198400 8934883209 5 99982 61 S441.down (qloop_seg (gBB 2) 3 111920880957 17348198400 8934883209 1 99981 71 S440.down (qloop_seg (gBB 2) 3 111920880957 17348198400 8934883209 8 99973 73 S439.down (qloop_seg (gBB 2) 3 111920880957 17348198400 8934883209 22 99951 89 S438.down T437.down))))))))))

private def T447 : PLift (qloop (gBB 2) 3 99948 139 3610350998 538336281600 276981379479 = true) := ⟨by decide +kernel⟩
private def S448 : PLift (segQ (gBB 2) 3 3610350998 538336281600 276981379479 25 89 = true) := ⟨by decide +kernel⟩
private def S449 : PLift (segQ (gBB 2) 3 3610350998 538336281600 276981379479 11 67 = true) := ⟨by decide +kernel⟩
private def S450 : PLift (segQ (gBB 2) 3 3610350998 538336281600 276981379479 7 53 = true) := ⟨by decide +kernel⟩
private def S451 : PLift (segQ (gBB 2) 3 3610350998 538336281600 276981379479 9 35 = true) := ⟨by decide +kernel⟩
private lemma O452 : gBB 3 33 3610350998 538336281600 276981379479 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 3610350998 538336281600 276981379479 9 99991 35 S451.down (qloop_seg (gBB 2) 3 3610350998 538336281600 276981379479 7 99984 53 S450.down (qloop_seg (gBB 2) 3 3610350998 538336281600 276981379479 11 99973 67 S449.down (qloop_seg (gBB 2) 3 3610350998 538336281600 276981379479 25 99948 89 S448.down T447.down))))

private def C453 : PLift (caseOK 1 3 1 1 31 3 = true) := ⟨by decide +kernel⟩
private def C454 : PLift (caseOK 1 3 1 1 31 4 = true) := ⟨by decide +kernel⟩
private def C455 : PLift (caseOK 1 3 1 1 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH456 : qsR 1 3 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 3 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O446)
    · exact (caseOK_of (q := 31) (e := 2) O452)
    · exact C453.down
    · exact C454.down
    · exact C455.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 3 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS457 : PLift (qsR 1 3 1 1 33 23 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 1 3 1 1 = true) := ⟨box_of (qs_cutA 24 (qs_split 31 1 23 QH456 QS457.down) (by decide +kernel))⟩

private def T459 : PLift (qloop (gBB 2) 3 99948 139 3859340722 503676026880 259111613061 = true) := ⟨by decide +kernel⟩
private def S460 : PLift (segQ (gBB 2) 3 3859340722 503676026880 259111613061 34 71 = true) := ⟨by decide +kernel⟩
private def S461 : PLift (segQ (gBB 2) 3 3859340722 503676026880 259111613061 9 53 = true) := ⟨by decide +kernel⟩
private def S462 : PLift (segQ (gBB 2) 3 3859340722 503676026880 259111613061 9 35 = true) := ⟨by decide +kernel⟩
private lemma O463 : gBB 3 33 3859340722 503676026880 259111613061 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 3859340722 503676026880 259111613061 9 99991 35 S462.down (qloop_seg (gBB 2) 3 3859340722 503676026880 259111613061 9 99982 53 S461.down (qloop_seg (gBB 2) 3 3859340722 503676026880 259111613061 34 99948 71 S460.down T459.down)))

private def C464 : PLift (caseOK 1 3 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C465 : PLift (caseOK 1 3 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C466 : PLift (caseOK 1 3 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C467 : PLift (caseOK 1 3 1 2 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH468 : qsR 1 3 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 3 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O463)
    · exact C464.down
    · exact C465.down
    · exact C466.down
    · exact C467.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 3 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS469 : PLift (qsR 1 3 1 2 33 24 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 1 3 1 2 = true) := ⟨box_of (qs_cutA 25 (qs_split 31 1 24 QH468 QS469.down) (by decide +kernel))⟩

private def X38 : PLift (boxOK 1 3 1 3 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 1 3 1 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 1 3 2 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 1 3 2 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 1 3 2 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 1 3 3 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 1 3 3 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 1 3 4 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def T471 : PLift (qloop (gBB 2) 3 99951 133 5890572681 329618165760 169762780971 = true) := ⟨by decide +kernel⟩
private def S472 : PLift (segQ (gBB 2) 3 5890572681 329618165760 169762780971 30 73 = true) := ⟨by decide +kernel⟩
private def S473 : PLift (segQ (gBB 2) 3 5890572681 329618165760 169762780971 7 59 = true) := ⟨by decide +kernel⟩
private def S474 : PLift (segQ (gBB 2) 3 5890572681 329618165760 169762780971 6 47 = true) := ⟨by decide +kernel⟩
private def S475 : PLift (segQ (gBB 2) 3 5890572681 329618165760 169762780971 6 35 = true) := ⟨by decide +kernel⟩
private lemma O476 : gBB 3 33 5890572681 329618165760 169762780971 = true :=
  gBB_succ (k := 2) (J := 35) (by decide +kernel) (qloop_seg (gBB 2) 3 5890572681 329618165760 169762780971 6 99994 35 S475.down (qloop_seg (gBB 2) 3 5890572681 329618165760 169762780971 6 99988 47 S474.down (qloop_seg (gBB 2) 3 5890572681 329618165760 169762780971 7 99981 59 S473.down (qloop_seg (gBB 2) 3 5890572681 329618165760 169762780971 30 99951 73 S472.down T471.down))))

private def C477 : PLift (caseOK 1 4 1 1 31 2 = true) := ⟨by decide +kernel⟩
private def C478 : PLift (caseOK 1 4 1 1 31 3 = true) := ⟨by decide +kernel⟩
private def C479 : PLift (caseOK 1 4 1 1 31 4 = true) := ⟨by decide +kernel⟩
private def C480 : PLift (caseOK 1 4 1 1 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH481 : qsR 1 4 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 1 4 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O476)
    · exact C477.down
    · exact C478.down
    · exact C479.down
    · exact C480.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 1 4 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS482 : PLift (qsR 1 4 1 1 33 23 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 1 4 1 1 = true) := ⟨box_of (qs_cutA 24 (qs_split 31 1 23 QH481 QS482.down) (by decide +kernel))⟩

private def X47 : PLift (boxOK 1 4 1 2 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 1 4 1 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 1 4 2 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 1 4 2 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 1 4 3 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 1 5 1 1 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 1 5 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 1 5 2 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 1 6 1 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 2 1 1 1 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 2 1 1 2 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 2 1 1 3 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 2 1 1 4 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 2 1 1 5 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 2 1 2 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 2 1 2 2 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 2 1 2 3 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 2 1 2 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 2 1 3 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 2 1 3 2 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 2 1 3 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 2 1 4 1 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X69 : PLift (boxOK 2 1 4 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X70 : PLift (boxOK 2 1 5 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 2 2 1 1 = true) := ⟨box_of (qs_cutA 40 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 2 2 1 2 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X73 : PLift (boxOK 2 2 1 3 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 2 2 1 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 2 2 2 1 = true) := ⟨box_of (qs_cutA 43 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 2 2 2 2 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 2 2 2 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 2 2 3 1 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X79 : PLift (boxOK 2 2 3 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 2 2 4 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 2 3 1 1 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 2 3 1 2 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 2 3 1 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 2 3 2 1 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 2 3 2 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 2 3 3 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 2 4 1 1 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 2 4 1 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 2 4 2 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 2 5 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 2 5 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 2 6 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def T484 : PLift (qloop (gBB 1) 2 99572 1285 8163959997 244408320000 122489576181 = true) := ⟨by decide +kernel⟩
private def S485 : PLift (segQ (gBB 1) 2 8163959997 244408320000 122489576181 36 1213 = true) := ⟨by decide +kernel⟩
private def S486 : PLift (segQ (gBB 1) 2 8163959997 244408320000 122489576181 121 971 = true) := ⟨by decide +kernel⟩
private def S487 : PLift (segQ (gBB 1) 2 8163959997 244408320000 122489576181 71 829 = true) := ⟨by decide +kernel⟩
private def S488 : PLift (segQ (gBB 1) 2 8163959997 244408320000 122489576181 45 739 = true) := ⟨by decide +kernel⟩
private def S489 : PLift (segQ (gBB 1) 2 8163959997 244408320000 122489576181 39 661 = true) := ⟨by decide +kernel⟩
private def S490 : PLift (segQ (gBB 1) 2 8163959997 244408320000 122489576181 24 613 = true) := ⟨by decide +kernel⟩
private def S491 : PLift (segQ (gBB 1) 2 8163959997 244408320000 122489576181 25 563 = true) := ⟨by decide +kernel⟩
private def S492 : PLift (segQ (gBB 1) 2 8163959997 244408320000 122489576181 67 429 = true) := ⟨by decide +kernel⟩
private lemma O493 : gBB 2 103 8163959997 244408320000 122489576181 = true :=
  gBB_succ (k := 1) (J := 429) (by decide +kernel) (qloop_seg (gBB 1) 2 8163959997 244408320000 122489576181 67 99933 429 S492.down (qloop_seg (gBB 1) 2 8163959997 244408320000 122489576181 25 99908 563 S491.down (qloop_seg (gBB 1) 2 8163959997 244408320000 122489576181 24 99884 613 S490.down (qloop_seg (gBB 1) 2 8163959997 244408320000 122489576181 39 99845 661 S489.down (qloop_seg (gBB 1) 2 8163959997 244408320000 122489576181 45 99800 739 S488.down (qloop_seg (gBB 1) 2 8163959997 244408320000 122489576181 71 99729 829 S487.down (qloop_seg (gBB 1) 2 8163959997 244408320000 122489576181 121 99608 971 S486.down (qloop_seg (gBB 1) 2 8163959997 244408320000 122489576181 36 99572 1213 S485.down T484.down))))))))

private def H494 : PLift ((gtest 24687636480000 12371447194281 || gBB 2 103 80831287 24687636480000 12371447194281) = true) := ⟨by decide +kernel⟩
private def E495 : PLift (eloop (gBB 2) 3 101 824559959704 2396160000 1212768081 98 1030301 1040604 = true) := ⟨by decide +kernel⟩
private def T496 : PLift (qloop (gBB 1) 2 99604 1189 8005436501 249200640000 124915112343 = true) := ⟨by decide +kernel⟩
private def S497 : PLift (segQ (gBB 1) 2 8005436501 249200640000 124915112343 96 997 = true) := ⟨by decide +kernel⟩
private def S498 : PLift (segQ (gBB 1) 2 8005436501 249200640000 124915112343 94 809 = true) := ⟨by decide +kernel⟩
private def S499 : PLift (segQ (gBB 1) 2 8005436501 249200640000 124915112343 54 701 = true) := ⟨by decide +kernel⟩
private def S500 : PLift (segQ (gBB 1) 2 8005436501 249200640000 124915112343 35 631 = true) := ⟨by decide +kernel⟩
private def S501 : PLift (segQ (gBB 1) 2 8005436501 249200640000 124915112343 42 547 = true) := ⟨by decide +kernel⟩
private def S502 : PLift (segQ (gBB 1) 2 8005436501 249200640000 124915112343 28 491 = true) := ⟨by decide +kernel⟩
private def S503 : PLift (segQ (gBB 1) 2 8005436501 249200640000 124915112343 47 397 = true) := ⟨by decide +kernel⟩
private lemma O504 : gBB 2 105 8005436501 249200640000 124915112343 = true :=
  gBB_succ (k := 1) (J := 397) (by decide +kernel) (qloop_seg (gBB 1) 2 8005436501 249200640000 124915112343 47 99953 397 S503.down (qloop_seg (gBB 1) 2 8005436501 249200640000 124915112343 28 99925 491 S502.down (qloop_seg (gBB 1) 2 8005436501 249200640000 124915112343 42 99883 547 S501.down (qloop_seg (gBB 1) 2 8005436501 249200640000 124915112343 35 99848 631 S500.down (qloop_seg (gBB 1) 2 8005436501 249200640000 124915112343 54 99794 701 S499.down (qloop_seg (gBB 1) 2 8005436501 249200640000 124915112343 94 99700 809 S498.down (qloop_seg (gBB 1) 2 8005436501 249200640000 124915112343 96 99604 997 S497.down T496.down)))))))

private def H505 : PLift ((gtest 25670062080000 12866256571329 || gBB 2 105 77722684 25670062080000 12866256571329) = true) := ⟨by decide +kernel⟩
private def E506 : PLift (eloop (gBB 2) 3 103 824559959704 2396160000 1212768081 98 1092727 1103440 = true) := ⟨by decide +kernel⟩
private def T507 : PLift (qloop (gBB 1) 2 99653 1041 7706167847 258785280000 129766184667 = true) := ⟨by decide +kernel⟩
private def S508 : PLift (segQ (gBB 1) 2 7706167847 258785280000 129766184667 145 751 = true) := ⟨by decide +kernel⟩
private def S509 : PLift (segQ (gBB 1) 2 7706167847 258785280000 129766184667 60 631 = true) := ⟨by decide +kernel⟩
private def S510 : PLift (segQ (gBB 1) 2 7706167847 258785280000 129766184667 54 523 = true) := ⟨by decide +kernel⟩
private def S511 : PLift (segQ (gBB 1) 2 7706167847 258785280000 129766184667 33 457 = true) := ⟨by decide +kernel⟩
private def S512 : PLift (segQ (gBB 1) 2 7706167847 258785280000 129766184667 18 421 = true) := ⟨by decide +kernel⟩
private def S513 : PLift (segQ (gBB 1) 2 7706167847 258785280000 129766184667 37 347 = true) := ⟨by decide +kernel⟩
private lemma O514 : gBB 2 109 7706167847 258785280000 129766184667 = true :=
  gBB_succ (k := 1) (J := 347) (by decide +kernel) (qloop_seg (gBB 1) 2 7706167847 258785280000 129766184667 37 99963 347 S513.down (qloop_seg (gBB 1) 2 7706167847 258785280000 129766184667 18 99945 421 S512.down (qloop_seg (gBB 1) 2 7706167847 258785280000 129766184667 33 99912 457 S511.down (qloop_seg (gBB 1) 2 7706167847 258785280000 129766184667 54 99858 523 S510.down (qloop_seg (gBB 1) 2 7706167847 258785280000 129766184667 60 99798 631 S509.down (qloop_seg (gBB 1) 2 7706167847 258785280000 129766184667 145 99653 751 S508.down T507.down))))))

private def H515 : PLift ((gtest 27692421120000 13884981759369 || gBB 2 109 72020260 27692421120000 13884981759369) = true) := ⟨by decide +kernel⟩
private def E516 : PLift (eloop (gBB 2) 3 107 824559959704 2396160000 1212768081 98 1225043 1236600 = true) := ⟨by decide +kernel⟩
private def T517 : PLift (qloop (gBB 1) 2 99673 983 7564770272 263577600000 132191720829 = true) := ⟨by decide +kernel⟩
private def S518 : PLift (segQ (gBB 1) 2 7564770272 263577600000 132191720829 87 809 = true) := ⟨by decide +kernel⟩
private def S519 : PLift (segQ (gBB 1) 2 7564770272 263577600000 132191720829 84 641 = true) := ⟨by decide +kernel⟩
private def S520 : PLift (segQ (gBB 1) 2 7564770272 263577600000 132191720829 59 523 = true) := ⟨by decide +kernel⟩
private def S521 : PLift (segQ (gBB 1) 2 7564770272 263577600000 132191720829 37 449 = true) := ⟨by decide +kernel⟩
private def S522 : PLift (segQ (gBB 1) 2 7564770272 263577600000 132191720829 24 401 = true) := ⟨by decide +kernel⟩
private def S523 : PLift (segQ (gBB 1) 2 7564770272 263577600000 132191720829 36 329 = true) := ⟨by decide +kernel⟩
private lemma O524 : gBB 2 111 7564770272 263577600000 132191720829 = true :=
  gBB_succ (k := 1) (J := 329) (by decide +kernel) (qloop_seg (gBB 1) 2 7564770272 263577600000 132191720829 36 99964 329 S523.down (qloop_seg (gBB 1) 2 7564770272 263577600000 132191720829 24 99940 401 S522.down (qloop_seg (gBB 1) 2 7564770272 263577600000 132191720829 37 99903 449 S521.down (qloop_seg (gBB 1) 2 7564770272 263577600000 132191720829 59 99844 523 S520.down (qloop_seg (gBB 1) 2 7564770272 263577600000 132191720829 84 99760 641 S519.down (qloop_seg (gBB 1) 2 7564770272 263577600000 132191720829 87 99673 809 S518.down T517.down))))))

private def H525 : PLift ((gtest 28732354560000 14408897570361 || gBB 2 111 69401562 28732354560000 14408897570361) = true) := ⟨by decide +kernel⟩
private def E526 : PLift (eloop (gBB 2) 3 109 824559959704 2396160000 1212768081 98 1295029 1307020 = true) := ⟨by decide +kernel⟩
private def T527 : PLift (qloop (gBB 1) 2 99770 691 6492598107 306708480000 154021546287 = true) := ⟨by decide +kernel⟩
private def S528 : PLift (segQ (gBB 1) 2 6492598107 306708480000 154021546287 49 593 = true) := ⟨by decide +kernel⟩
private def S529 : PLift (segQ (gBB 1) 2 6492598107 306708480000 154021546287 102 389 = true) := ⟨by decide +kernel⟩
private def S530 : PLift (segQ (gBB 1) 2 6492598107 306708480000 154021546287 54 281 = true) := ⟨by decide +kernel⟩
private def S531 : PLift (segQ (gBB 1) 2 6492598107 306708480000 154021546287 25 231 = true) := ⟨by decide +kernel⟩
private lemma O532 : gBB 2 129 6492598107 306708480000 154021546287 = true :=
  gBB_succ (k := 1) (J := 231) (by decide +kernel) (qloop_seg (gBB 1) 2 6492598107 306708480000 154021546287 25 99975 231 S531.down (qloop_seg (gBB 1) 2 6492598107 306708480000 154021546287 54 99921 281 S530.down (qloop_seg (gBB 1) 2 6492598107 306708480000 154021546287 102 99819 389 S529.down (qloop_seg (gBB 1) 2 6492598107 306708480000 154021546287 49 99770 593 S528.down T527.down))))

private def H533 : PLift ((gtest 38954373120000 19560736378449 || gBB 2 129 51122819 38954373120000 19560736378449) = true) := ⟨by decide +kernel⟩
private def E534 : PLift (eloop (gBB 2) 3 127 824559959704 2396160000 1212768081 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T535 : PLift (qloop (gBB 1) 2 99782 655 6294350837 316293120000 158872618611 = true) := ⟨by decide +kernel⟩
private def S536 : PLift (segQ (gBB 1) 2 6294350837 316293120000 158872618611 51 553 = true) := ⟨by decide +kernel⟩
private def S537 : PLift (segQ (gBB 1) 2 6294350837 316293120000 158872618611 100 353 = true) := ⟨by decide +kernel⟩
private def S538 : PLift (segQ (gBB 1) 2 6294350837 316293120000 158872618611 42 269 = true) := ⟨by decide +kernel⟩
private def S539 : PLift (segQ (gBB 1) 2 6294350837 316293120000 158872618611 25 219 = true) := ⟨by decide +kernel⟩
private lemma O540 : gBB 2 133 6294350837 316293120000 158872618611 = true :=
  gBB_succ (k := 1) (J := 219) (by decide +kernel) (qloop_seg (gBB 1) 2 6294350837 316293120000 158872618611 25 99975 219 S539.down (qloop_seg (gBB 1) 2 6294350837 316293120000 158872618611 42 99933 269 S538.down (qloop_seg (gBB 1) 2 6294350837 316293120000 158872618611 100 99833 353 S537.down (qloop_seg (gBB 1) 2 6294350837 316293120000 158872618611 51 99782 553 S536.down T535.down))))

private def H541 : PLift ((gtest 41436794880000 20812313038041 || gBB 2 133 48048479 41436794880000 20812313038041) = true) := ⟨by decide +kernel⟩
private def E542 : PLift (eloop (gBB 2) 3 131 824559959704 2396160000 1212768081 98 2248091 2265384 = true) := ⟨by decide +kernel⟩
private def T543 : PLift (qloop (gBB 1) 2 99819 545 5533959461 359424000000 180702444069 = true) := ⟨by decide +kernel⟩
private def S544 : PLift (segQ (gBB 1) 2 5533959461 359424000000 180702444069 107 331 = true) := ⟨by decide +kernel⟩
private def S545 : PLift (segQ (gBB 1) 2 5533959461 359424000000 180702444069 60 211 = true) := ⟨by decide +kernel⟩
private def S546 : PLift (segQ (gBB 1) 2 5533959461 359424000000 180702444069 14 183 = true) := ⟨by decide +kernel⟩
private lemma O547 : gBB 2 151 5533959461 359424000000 180702444069 = true :=
  gBB_succ (k := 1) (J := 183) (by decide +kernel) (qloop_seg (gBB 1) 2 5533959461 359424000000 180702444069 14 99986 183 S546.down (qloop_seg (gBB 1) 2 5533959461 359424000000 180702444069 60 99926 211 S545.down (qloop_seg (gBB 1) 2 5533959461 359424000000 180702444069 107 99819 331 S544.down T543.down)))

private def H548 : PLift ((gtest 53556572160000 26924664166281 || gBB 2 151 37140667 53556572160000 26924664166281) = true) := ⟨by decide +kernel⟩
private def E549 : PLift (eloop (gBB 2) 3 149 824559959704 2396160000 1212768081 98 3307949 3330300 = true) := ⟨by decide +kernel⟩
private def T550 : PLift (qloop (gBB 1) 2 99829 513 5251974265 378593280000 190404588717 = true) := ⟨by decide +kernel⟩
private def S551 : PLift (segQ (gBB 1) 2 5251974265 378593280000 190404588717 13 487 = true) := ⟨by decide +kernel⟩
private def S552 : PLift (segQ (gBB 1) 2 5251974265 378593280000 190404588717 124 239 = true) := ⟨by decide +kernel⟩
private def S553 : PLift (segQ (gBB 1) 2 5251974265 378593280000 190404588717 34 171 = true) := ⟨by decide +kernel⟩
private lemma O554 : gBB 2 159 5251974265 378593280000 190404588717 = true :=
  gBB_succ (k := 1) (J := 171) (by decide +kernel) (qloop_seg (gBB 1) 2 5251974265 378593280000 190404588717 34 99966 171 S553.down (qloop_seg (gBB 1) 2 5251974265 378593280000 190404588717 124 99842 239 S552.down (qloop_seg (gBB 1) 2 5251974265 378593280000 190404588717 13 99829 487 S551.down T550.down)))

private def H555 : PLift ((gtest 59441541120000 29893520428569 || gBB 2 159 33452065 59441541120000 29893520428569) = true) := ⟨by decide +kernel⟩
private def E556 : PLift (eloop (gBB 2) 3 157 824559959704 2396160000 1212768081 98 3869893 3894700 = true) := ⟨by decide +kernel⟩
private def T557 : PLift (qloop (gBB 1) 2 99836 493 5058650059 392970240000 197681197203 = true) := ⟨by decide +kernel⟩
private def S558 : PLift (segQ (gBB 1) 2 5058650059 392970240000 197681197203 115 263 = true) := ⟨by decide +kernel⟩
private def S559 : PLift (segQ (gBB 1) 2 5058650059 392970240000 197681197203 49 165 = true) := ⟨by decide +kernel⟩
private lemma O560 : gBB 2 165 5058650059 392970240000 197681197203 = true :=
  gBB_succ (k := 1) (J := 165) (by decide +kernel) (qloop_seg (gBB 1) 2 5058650059 392970240000 197681197203 49 99951 165 S559.down (qloop_seg (gBB 1) 2 5058650059 392970240000 197681197203 115 99836 263 S558.down T557.down))

private def H561 : PLift ((gtest 64056545280000 32222035144089 || gBB 2 165 31034662 64056545280000 32222035144089) = true) := ⟨by decide +kernel⟩
private def E562 : PLift (eloop (gBB 2) 3 163 824559959704 2396160000 1212768081 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def T563 : PLift (qloop (gBB 1) 2 99864 453 4606480221 431308800000 217085486499 = true) := ⟨by decide +kernel⟩
private def S564 : PLift (segQ (gBB 1) 2 4606480221 431308800000 217085486499 35 383 = true) := ⟨by decide +kernel⟩
private def S565 : PLift (segQ (gBB 1) 2 4606480221 431308800000 217085486499 101 181 = true) := ⟨by decide +kernel⟩
private lemma O566 : gBB 2 181 4606480221 431308800000 217085486499 = true :=
  gBB_succ (k := 1) (J := 181) (by decide +kernel) (qloop_seg (gBB 1) 2 4606480221 431308800000 217085486499 101 99899 181 S565.down (qloop_seg (gBB 1) 2 4606480221 431308800000 217085486499 35 99864 383 S564.down T563.down))

private def H567 : PLift ((gtest 77206671360000 38858302083321 || gBB 2 181 25734526 77206671360000 38858302083321) = true) := ⟨by decide +kernel⟩
private def E568 : PLift (eloop (gBB 2) 3 179 824559959704 2396160000 1212768081 98 5735339 5767560 = true) := ⟨by decide +kernel⟩
private def T569 : PLift (qloop (gBB 2) 3 99878 327 824559959704 2396160000 1212768081 = true) := ⟨by decide +kernel⟩
private def S570 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 23 281 = true) := ⟨by decide +kernel⟩
private def S571 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 21 239 = true) := ⟨by decide +kernel⟩
private def S572 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 14 211 = true) := ⟨by decide +kernel⟩
private def S573 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 6 199 = true) := ⟨by decide +kernel⟩
private def S574 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 1 197 = true) := ⟨by decide +kernel⟩
private def S575 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 2 193 = true) := ⟨by decide +kernel⟩
private def S576 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 6 181 = true) := ⟨by decide +kernel⟩
private def S577 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 7 165 = true) := ⟨by decide +kernel⟩
private def S578 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 2 159 = true) := ⟨by decide +kernel⟩
private def S579 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 3 151 = true) := ⟨by decide +kernel⟩
private def S580 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 8 133 = true) := ⟨by decide +kernel⟩
private def S581 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 1 129 = true) := ⟨by decide +kernel⟩
private def S582 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 8 111 = true) := ⟨by decide +kernel⟩
private def S583 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 1 105 = true) := ⟨by decide +kernel⟩
private def S584 : PLift (segQ (gBB 2) 3 824559959704 2396160000 1212768081 9 83 = true) := ⟨by decide +kernel⟩
private lemma O585 : gBB 3 33 824559959704 2396160000 1212768081 = true :=
  gBB_succ (k := 2) (J := 83) (by decide +kernel) (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 9 99991 83 S584.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99990 101 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (q := 101) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 101) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 99) (pw := 101) (s := 102) (rec_ok (a := gtest 244408320000 122489576181) O493) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 101) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 98) (pw := 10201) (s := 10303) H494.down E495.down))) (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99989 103 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (q := 103) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 99) (pw := 103) (s := 104) (rec_ok (a := gtest 249200640000 124915112343) O504) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 103) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 98) (pw := 10609) (s := 10713) H505.down E506.down))) (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99988 105 S583.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99987 107 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (q := 107) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 107) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 99) (pw := 107) (s := 108) (rec_ok (a := gtest 258785280000 129766184667) O514) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 107) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 98) (pw := 11449) (s := 11557) H515.down E516.down))) (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99986 109 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (q := 109) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 109) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 99) (pw := 109) (s := 110) (rec_ok (a := gtest 263577600000 132191720829) O524) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 109) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 98) (pw := 11881) (s := 11991) H525.down E526.down))) (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 8 99978 111 S582.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99977 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 306708480000 154021546287) O532) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 98) (pw := 16129) (s := 16257) H533.down E534.down))) (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99976 129 S581.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99975 131 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (q := 131) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 131) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 99) (pw := 131) (s := 132) (rec_ok (a := gtest 316293120000 158872618611) O540) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 131) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 98) (pw := 17161) (s := 17293) H541.down E542.down))) (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 8 99967 133 S580.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99966 149 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (q := 149) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 149) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 99) (pw := 149) (s := 150) (rec_ok (a := gtest 359424000000 180702444069) O547) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 149) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 98) (pw := 22201) (s := 22351) H548.down E549.down))) (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 3 99963 151 S579.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99962 157 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (q := 157) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 378593280000 190404588717) O554) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 98) (pw := 24649) (s := 24807) H555.down E556.down))) (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 2 99960 159 S578.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99959 163 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (q := 163) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 392970240000 197681197203) O560) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 98) (pw := 26569) (s := 26733) H561.down E562.down))) (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 7 99952 165 S577.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99951 179 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (q := 179) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 179) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 99) (pw := 179) (s := 180) (rec_ok (a := gtest 431308800000 217085486499) O566) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 179) (cap := 824559959704) (num := 2396160000) (den := 1212768081) (n := 98) (pw := 32041) (s := 32221) H567.down E568.down))) (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 6 99945 181 S576.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 2 99943 193 S575.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 1 99942 197 S574.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 6 99936 199 S573.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 14 99922 211 S572.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 21 99901 239 S571.down (qloop_seg (gBB 2) 3 824559959704 2396160000 1212768081 23 99878 281 S570.down T569.down)))))))))))))))))))))))))

private def T586 : PLift (qloop (gBB 2) 3 99866 357 26598708377 74355840000 37595810511 = true) := ⟨by decide +kernel⟩
private def S587 : PLift (segQ (gBB 2) 3 26598708377 74355840000 37595810511 44 269 = true) := ⟨by decide +kernel⟩
private def S588 : PLift (segQ (gBB 2) 3 26598708377 74355840000 37595810511 14 241 = true) := ⟨by decide +kernel⟩
private def S589 : PLift (segQ (gBB 2) 3 26598708377 74355840000 37595810511 4 233 = true) := ⟨by decide +kernel⟩
private def S590 : PLift (segQ (gBB 2) 3 26598708377 74355840000 37595810511 11 211 = true) := ⟨by decide +kernel⟩
private def S591 : PLift (segQ (gBB 2) 3 26598708377 74355840000 37595810511 6 199 = true) := ⟨by decide +kernel⟩
private def S592 : PLift (segQ (gBB 2) 3 26598708377 74355840000 37595810511 1 197 = true) := ⟨by decide +kernel⟩
private def S593 : PLift (segQ (gBB 2) 3 26598708377 74355840000 37595810511 2 193 = true) := ⟨by decide +kernel⟩
private def S594 : PLift (segQ (gBB 2) 3 26598708377 74355840000 37595810511 1 191 = true) := ⟨by decide +kernel⟩
private def S595 : PLift (segQ (gBB 2) 3 26598708377 74355840000 37595810511 6 179 = true) := ⟨by decide +kernel⟩
private def S596 : PLift (segQ (gBB 2) 3 26598708377 74355840000 37595810511 8 163 = true) := ⟨by decide +kernel⟩
private def S597 : PLift (segQ (gBB 2) 3 26598708377 74355840000 37595810511 37 89 = true) := ⟨by decide +kernel⟩
private lemma O598 : gBB 3 33 26598708377 74355840000 37595810511 = true :=
  gBB_succ (k := 2) (J := 89) (by decide +kernel) (qloop_seg (gBB 2) 3 26598708377 74355840000 37595810511 37 99963 89 S597.down (qloop_seg (gBB 2) 3 26598708377 74355840000 37595810511 8 99955 163 S596.down (qloop_seg (gBB 2) 3 26598708377 74355840000 37595810511 6 99949 179 S595.down (qloop_seg (gBB 2) 3 26598708377 74355840000 37595810511 1 99948 191 S594.down (qloop_seg (gBB 2) 3 26598708377 74355840000 37595810511 2 99946 193 S593.down (qloop_seg (gBB 2) 3 26598708377 74355840000 37595810511 1 99945 197 S592.down (qloop_seg (gBB 2) 3 26598708377 74355840000 37595810511 6 99939 199 S591.down (qloop_seg (gBB 2) 3 26598708377 74355840000 37595810511 11 99928 211 S590.down (qloop_seg (gBB 2) 3 26598708377 74355840000 37595810511 4 99924 233 S589.down (qloop_seg (gBB 2) 3 26598708377 74355840000 37595810511 14 99910 241 S588.down (qloop_seg (gBB 2) 3 26598708377 74355840000 37595810511 44 99866 269 S587.down T586.down)))))))))))

private def C599 : PLift (caseOK 3 1 1 1 31 3 = true) := ⟨by decide +kernel⟩
private def C600 : PLift (caseOK 3 1 1 1 31 4 = true) := ⟨by decide +kernel⟩
private def C601 : PLift (caseOK 3 1 1 1 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH602 : qsR 3 1 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O585)
    · exact (caseOK_of (q := 31) (e := 2) O598)
    · exact C599.down
    · exact C600.down
    · exact C601.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 3 1 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS603 : PLift (qsR 3 1 1 1 33 39 = true) := ⟨by decide +kernel⟩
private def X93 : PLift (boxOK 3 1 1 1 = true) := ⟨box_of (qs_cutA 40 (qs_split 31 1 39 QH602 QS603.down) (by decide +kernel))⟩

private def T605 : PLift (qloop (gBB 2) 3 99865 361 28433102058 69568512000 35170274349 = true) := ⟨by decide +kernel⟩
private def S606 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 40 281 = true) := ⟨by decide +kernel⟩
private def S607 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 9 263 = true) := ⟨by decide +kernel⟩
private def S608 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 11 241 = true) := ⟨by decide +kernel⟩
private def S609 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 1 239 = true) := ⟨by decide +kernel⟩
private def S610 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 3 233 = true) := ⟨by decide +kernel⟩
private def S611 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 11 211 = true) := ⟨by decide +kernel⟩
private def S612 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 6 199 = true) := ⟨by decide +kernel⟩
private def S613 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 1 197 = true) := ⟨by decide +kernel⟩
private def S614 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 2 193 = true) := ⟨by decide +kernel⟩
private def S615 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 1 191 = true) := ⟨by decide +kernel⟩
private def S616 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 6 179 = true) := ⟨by decide +kernel⟩
private def S617 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 8 163 = true) := ⟨by decide +kernel⟩
private def S618 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 3 157 = true) := ⟨by decide +kernel⟩
private def S619 : PLift (segQ (gBB 2) 3 28433102058 69568512000 35170274349 33 91 = true) := ⟨by decide +kernel⟩
private lemma O620 : gBB 3 33 28433102058 69568512000 35170274349 = true :=
  gBB_succ (k := 2) (J := 91) (by decide +kernel) (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 33 99967 91 S619.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 3 99964 157 S618.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 8 99956 163 S617.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 6 99950 179 S616.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 1 99949 191 S615.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 2 99947 193 S614.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 1 99946 197 S613.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 6 99940 199 S612.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 11 99929 211 S611.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 3 99926 233 S610.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 1 99925 239 S609.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 11 99914 241 S608.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 9 99905 263 S607.down (qloop_seg (gBB 2) 3 28433102058 69568512000 35170274349 40 99865 281 S606.down T605.down))))))))))))))

private def C621 : PLift (caseOK 3 1 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C622 : PLift (caseOK 3 1 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C623 : PLift (caseOK 3 1 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C624 : PLift (caseOK 3 1 1 2 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH625 : qsR 3 1 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 1 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O620)
    · exact C621.down
    · exact C622.down
    · exact C623.down
    · exact C624.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 3 1 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS626 : PLift (qsR 3 1 1 2 33 41 = true) := ⟨by decide +kernel⟩
private def X94 : PLift (boxOK 3 1 1 2 = true) := ⟨box_of (qs_cutA 42 (qs_split 31 1 41 QH625 QS626.down) (by decide +kernel))⟩

private def X95 : PLift (boxOK 3 1 1 3 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 3 1 1 4 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 3 1 2 1 = true) := ⟨box_of (qs_cutA 43 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 3 1 2 2 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 3 1 2 3 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 3 1 3 1 = true) := ⟨box_of (qs_cutA 43 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 3 1 3 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 3 1 3 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 3 1 4 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 3 1 4 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X105 : PLift (boxOK 3 1 5 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def T628 : PLift (qloop (gBB 2) 3 99844 417 43397892616 45646848000 23042593539 = true) := ⟨by decide +kernel⟩
private def S629 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 29 359 = true) := ⟨by decide +kernel⟩
private def S630 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 23 313 = true) := ⟨by decide +kernel⟩
private def S631 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 15 283 = true) := ⟨by decide +kernel⟩
private def S632 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 1 281 = true) := ⟨by decide +kernel⟩
private def S633 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 2 277 = true) := ⟨by decide +kernel⟩
private def S634 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 3 271 = true) := ⟨by decide +kernel⟩
private def S635 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 1 269 = true) := ⟨by decide +kernel⟩
private def S636 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 3 263 = true) := ⟨by decide +kernel⟩
private def S637 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 3 257 = true) := ⟨by decide +kernel⟩
private def S638 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 8 241 = true) := ⟨by decide +kernel⟩
private def S639 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 1 239 = true) := ⟨by decide +kernel⟩
private def S640 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 3 233 = true) := ⟨by decide +kernel⟩
private def S641 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 11 211 = true) := ⟨by decide +kernel⟩
private def S642 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 6 199 = true) := ⟨by decide +kernel⟩
private def S643 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 1 197 = true) := ⟨by decide +kernel⟩
private def S644 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 2 193 = true) := ⟨by decide +kernel⟩
private def S645 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 1 191 = true) := ⟨by decide +kernel⟩
private def S646 : PLift (segQ (gBB 2) 3 43397892616 45646848000 23042593539 43 105 = true) := ⟨by decide +kernel⟩
private lemma O647 : gBB 3 33 43397892616 45646848000 23042593539 = true :=
  gBB_succ (k := 2) (J := 105) (by decide +kernel) (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 43 99957 105 S646.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 1 99956 191 S645.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 2 99954 193 S644.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 1 99953 197 S643.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 6 99947 199 S642.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 11 99936 211 S641.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 3 99933 233 S640.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 1 99932 239 S639.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 8 99924 241 S638.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 3 99921 257 S637.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 3 99918 263 S636.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 1 99917 269 S635.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 3 99914 271 S634.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 2 99912 277 S633.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 1 99911 281 S632.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 15 99896 283 S631.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 23 99873 313 S630.down (qloop_seg (gBB 2) 3 43397892616 45646848000 23042593539 29 99844 359 S629.down T628.down))))))))))))))))))

private def C648 : PLift (caseOK 3 2 1 1 31 2 = true) := ⟨by decide +kernel⟩
private def C649 : PLift (caseOK 3 2 1 1 31 3 = true) := ⟨by decide +kernel⟩
private def C650 : PLift (caseOK 3 2 1 1 31 4 = true) := ⟨by decide +kernel⟩
private def C651 : PLift (caseOK 3 2 1 1 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH652 : qsR 3 2 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 3 2 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O647)
    · exact C648.down
    · exact C649.down
    · exact C650.down
    · exact C651.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 3 2 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS653 : PLift (qsR 3 2 1 1 33 43 = true) := ⟨by decide +kernel⟩
private def X106 : PLift (boxOK 3 2 1 1 = true) := ⟨box_of (qs_cutA 44 (qs_split 31 1 43 QH652 QS653.down) (by decide +kernel))⟩

private def X107 : PLift (boxOK 3 2 1 2 = true) := ⟨box_of (qs_cutA 46 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 3 2 1 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 3 2 1 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 3 2 2 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 3 2 2 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 3 2 2 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 3 2 3 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 3 2 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 3 2 4 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 3 3 1 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 3 3 1 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X118 : PLift (boxOK 3 3 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 3 3 2 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 3 3 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 3 3 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 3 4 1 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X123 : PLift (boxOK 3 4 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 3 4 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 3 5 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def T655 : PLift (qloop (gBB 1) 2 99682 1033 1100881121 1812143923200 908363292669 = true) := ⟨by decide +kernel⟩
private def S656 : PLift (segQ (gBB 1) 2 1100881121 1812143923200 908363292669 88 857 = true) := ⟨by decide +kernel⟩
private def S657 : PLift (segQ (gBB 1) 2 1100881121 1812143923200 908363292669 230 397 = true) := ⟨by decide +kernel⟩
private lemma O658 : gBB 2 109 1100881121 1812143923200 908363292669 = true :=
  gBB_succ (k := 1) (J := 397) (by decide +kernel) (qloop_seg (gBB 1) 2 1100881121 1812143923200 908363292669 230 99770 397 S657.down (qloop_seg (gBB 1) 2 1100881121 1812143923200 908363292669 88 99682 857 S656.down T655.down))

private def H659 : PLift ((gtest 193916178892800 97194872315583 || gBB 2 109 10288608 193916178892800 97194872315583) = true) := ⟨by decide +kernel⟩
private def E660 : PLift (eloop (gBB 2) 3 107 117794279957 16779110400 8489376567 98 1225043 1236600 = true) := ⟨by decide +kernel⟩
private def T661 : PLift (qloop (gBB 1) 2 99672 1027 1080681467 1845702144000 925342045803 = true) := ⟨by decide +kernel⟩
private def S662 : PLift (segQ (gBB 1) 2 1080681467 1845702144000 925342045803 144 739 = true) := ⟨by decide +kernel⟩
private def S663 : PLift (segQ (gBB 1) 2 1080681467 1845702144000 925342045803 184 371 = true) := ⟨by decide +kernel⟩
private lemma O664 : gBB 2 111 1080681467 1845702144000 925342045803 = true :=
  gBB_succ (k := 1) (J := 371) (by decide +kernel) (qloop_seg (gBB 1) 2 1080681467 1845702144000 925342045803 184 99816 371 S663.down (qloop_seg (gBB 1) 2 1080681467 1845702144000 925342045803 144 99672 739 S662.down T661.down))

private def H665 : PLift ((gtest 201198312806400 100862282992527 || gBB 2 111 9914508 201198312806400 100862282992527) = true) := ⟨by decide +kernel⟩
private def E666 : PLift (eloop (gBB 2) 3 109 117794279957 16779110400 8489376567 98 1295029 1307020 = true) := ⟨by decide +kernel⟩
private def T667 : PLift (qloop (gBB 1) 2 99749 753 927514015 2147726131200 1078150824009 = true) := ⟨by decide +kernel⟩
private def S668 : PLift (segQ (gBB 1) 2 927514015 2147726131200 1078150824009 80 593 = true) := ⟨by decide +kernel⟩
private def S669 : PLift (segQ (gBB 1) 2 927514015 2147726131200 1078150824009 86 421 = true) := ⟨by decide +kernel⟩
private def S670 : PLift (segQ (gBB 1) 2 927514015 2147726131200 1078150824009 85 251 = true) := ⟨by decide +kernel⟩
private lemma O671 : gBB 2 129 927514015 2147726131200 1078150824009 = true :=
  gBB_succ (k := 1) (J := 251) (by decide +kernel) (qloop_seg (gBB 1) 2 927514015 2147726131200 1078150824009 85 99915 251 S670.down (qloop_seg (gBB 1) 2 927514015 2147726131200 1078150824009 86 99829 421 S669.down (qloop_seg (gBB 1) 2 927514015 2147726131200 1078150824009 80 99749 593 S668.down T667.down)))

private def H672 : PLift ((gtest 272777997772800 136925154649143 || gBB 2 129 7303259 272777997772800 136925154649143) = true) := ⟨by decide +kernel⟩
private def E673 : PLift (eloop (gBB 2) 3 127 117794279957 16779110400 8489376567 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T674 : PLift (qloop (gBB 1) 2 99764 709 899192976 2214842572800 1112108330277 = true) := ⟨by decide +kernel⟩
private def S675 : PLift (segQ (gBB 1) 2 899192976 2214842572800 1112108330277 46 617 = true) := ⟨by decide +kernel⟩
private def S676 : PLift (segQ (gBB 1) 2 899192976 2214842572800 1112108330277 108 401 = true) := ⟨by decide +kernel⟩
private def S677 : PLift (segQ (gBB 1) 2 899192976 2214842572800 1112108330277 82 237 = true) := ⟨by decide +kernel⟩
private lemma O678 : gBB 2 133 899192976 2214842572800 1112108330277 = true :=
  gBB_succ (k := 1) (J := 237) (by decide +kernel) (qloop_seg (gBB 1) 2 899192976 2214842572800 1112108330277 82 99918 237 S677.down (qloop_seg (gBB 1) 2 899192976 2214842572800 1112108330277 108 99810 401 S676.down (qloop_seg (gBB 1) 2 899192976 2214842572800 1112108330277 46 99764 617 S675.down T674.down)))

private def H679 : PLift ((gtest 290161156147200 145686191266287 || gBB 2 133 6864068 290161156147200 145686191266287) = true) := ⟨by decide +kernel⟩
private def E680 : PLift (eloop (gBB 2) 3 131 117794279957 16779110400 8489376567 98 2248091 2265384 = true) := ⟨by decide +kernel⟩
private def T681 : PLift (qloop (gBB 1) 2 99806 583 790565637 2516866560000 1264917108483 = true) := ⟨by decide +kernel⟩
private def S682 : PLift (segQ (gBB 1) 2 790565637 2516866560000 1264917108483 126 331 = true) := ⟨by decide +kernel⟩
private def S683 : PLift (segQ (gBB 1) 2 790565637 2516866560000 1264917108483 68 195 = true) := ⟨by decide +kernel⟩
private lemma O684 : gBB 2 151 790565637 2516866560000 1264917108483 = true :=
  gBB_succ (k := 1) (J := 195) (by decide +kernel) (qloop_seg (gBB 1) 2 790565637 2516866560000 1264917108483 68 99932 195 S683.down (qloop_seg (gBB 1) 2 790565637 2516866560000 1264917108483 126 99806 331 S682.down T681.down))

private def H685 : PLift ((gtest 375029896550400 188472649163967 || gBB 2 151 5305809 375029896550400 188472649163967) = true) := ⟨by decide +kernel⟩
private def E686 : PLift (eloop (gBB 2) 3 149 117794279957 16779110400 8489376567 98 3307949 3330300 = true) := ⟨by decide +kernel⟩
private def T687 : PLift (qloop (gBB 1) 2 99818 547 750282037 2651099443200 1332832121019 = true) := ⟨by decide +kernel⟩
private def S688 : PLift (segQ (gBB 1) 2 750282037 2651099443200 1332832121019 97 353 = true) := ⟨by decide +kernel⟩
private def S689 : PLift (segQ (gBB 1) 2 750282037 2651099443200 1332832121019 85 183 = true) := ⟨by decide +kernel⟩
private lemma O690 : gBB 2 159 750282037 2651099443200 1332832121019 = true :=
  gBB_succ (k := 1) (J := 183) (by decide +kernel) (qloop_seg (gBB 1) 2 750282037 2651099443200 1332832121019 85 99915 183 S689.down (qloop_seg (gBB 1) 2 750282037 2651099443200 1332832121019 97 99818 353 S688.down T687.down))

private def H691 : PLift ((gtest 416239391692800 209254642999983 || gBB 2 159 4778866 416239391692800 209254642999983) = true) := ⟨by decide +kernel⟩
private def E692 : PLift (eloop (gBB 2) 3 157 117794279957 16779110400 8489376567 98 3869893 3894700 = true) := ⟨by decide +kernel⟩
private def T693 : PLift (qloop (gBB 1) 2 99825 525 722664294 2751774105600 1383768380421 = true) := ⟨by decide +kernel⟩
private def S694 : PLift (segQ (gBB 1) 2 722664294 2751774105600 1383768380421 94 337 = true) := ⟨by decide +kernel⟩
private def S695 : PLift (segQ (gBB 1) 2 722664294 2751774105600 1383768380421 81 175 = true) := ⟨by decide +kernel⟩
private lemma O696 : gBB 2 165 722664294 2751774105600 1383768380421 = true :=
  gBB_succ (k := 1) (J := 175) (by decide +kernel) (qloop_seg (gBB 1) 2 722664294 2751774105600 1383768380421 81 99919 175 S695.down (qloop_seg (gBB 1) 2 722664294 2751774105600 1383768380421 94 99825 337 S694.down T693.down))

private def H697 : PLift ((gtest 448555958323200 225554246008623 || gBB 2 165 4433523 448555958323200 225554246008623) = true) := ⟨by decide +kernel⟩
private def E698 : PLift (eloop (gBB 2) 3 163 117794279957 16779110400 8489376567 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def T699 : PLift (qloop (gBB 1) 2 99851 479 658068603 3020239872000 1519598405493 = true) := ⟨by decide +kernel⟩
private def S700 : PLift (segQ (gBB 1) 2 658068603 3020239872000 1519598405493 83 313 = true) := ⟨by decide +kernel⟩
private def S701 : PLift (segQ (gBB 1) 2 658068603 3020239872000 1519598405493 66 181 = true) := ⟨by decide +kernel⟩
private lemma O702 : gBB 2 181 658068603 3020239872000 1519598405493 = true :=
  gBB_succ (k := 1) (J := 181) (by decide +kernel) (qloop_seg (gBB 1) 2 658068603 3020239872000 1519598405493 66 99934 181 S701.down (qloop_seg (gBB 1) 2 658068603 3020239872000 1519598405493 83 99851 313 S700.down T699.down))

private def E703 : PLift (eloop (gBB 2) 3 179 117794279957 16779110400 8489376567 99 32041 32221 = true) := ⟨by decide +kernel⟩
private def T704 : PLift (qloop (gBB 2) 3 99874 337 117794279957 16779110400 8489376567 = true) := ⟨by decide +kernel⟩
private def S705 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 34 269 = true) := ⟨by decide +kernel⟩
private def S706 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 15 239 = true) := ⟨by decide +kernel⟩
private def S707 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 14 211 = true) := ⟨by decide +kernel⟩
private def S708 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 6 199 = true) := ⟨by decide +kernel⟩
private def S709 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 1 197 = true) := ⟨by decide +kernel⟩
private def S710 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 2 193 = true) := ⟨by decide +kernel⟩
private def S711 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 6 181 = true) := ⟨by decide +kernel⟩
private def S712 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 7 165 = true) := ⟨by decide +kernel⟩
private def S713 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 2 159 = true) := ⟨by decide +kernel⟩
private def S714 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 3 151 = true) := ⟨by decide +kernel⟩
private def S715 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 8 133 = true) := ⟨by decide +kernel⟩
private def S716 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 1 129 = true) := ⟨by decide +kernel⟩
private def S717 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 8 111 = true) := ⟨by decide +kernel⟩
private def S718 : PLift (segQ (gBB 2) 3 117794279957 16779110400 8489376567 11 85 = true) := ⟨by decide +kernel⟩
private lemma O719 : gBB 3 33 117794279957 16779110400 8489376567 = true :=
  gBB_succ (k := 2) (J := 85) (by decide +kernel) (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 11 99989 85 S718.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 1 99988 107 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (q := 107) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 107) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 99) (pw := 107) (s := 108) (rec_ok (a := gtest 1812143923200 908363292669) O658) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 107) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 98) (pw := 11449) (s := 11557) H659.down E660.down))) (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 1 99987 109 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (q := 109) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 109) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 99) (pw := 109) (s := 110) (rec_ok (a := gtest 1845702144000 925342045803) O664) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 109) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 98) (pw := 11881) (s := 11991) H665.down E666.down))) (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 8 99979 111 S717.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 1 99978 127 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (q := 127) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 2147726131200 1078150824009) O671) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 127) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 98) (pw := 16129) (s := 16257) H672.down E673.down))) (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 1 99977 129 S716.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 1 99976 131 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (q := 131) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 131) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 99) (pw := 131) (s := 132) (rec_ok (a := gtest 2214842572800 1112108330277) O678) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 131) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 98) (pw := 17161) (s := 17293) H679.down E680.down))) (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 8 99968 133 S715.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 1 99967 149 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (q := 149) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 149) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 99) (pw := 149) (s := 150) (rec_ok (a := gtest 2516866560000 1264917108483) O684) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 149) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 98) (pw := 22201) (s := 22351) H685.down E686.down))) (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 3 99964 151 S714.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 1 99963 157 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (q := 157) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 2651099443200 1332832121019) O690) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 157) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 98) (pw := 24649) (s := 24807) H691.down E692.down))) (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 2 99961 159 S713.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 1 99960 163 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (q := 163) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 2751774105600 1383768380421) O696) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 163) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 98) (pw := 26569) (s := 26733) H697.down E698.down))) (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 7 99953 165 S712.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 1 99952 179 (seg_one1 (rec := (gBB 2)) (j := 3) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (q := 179) (eloop_cons (rec := (gBB 2)) (j := 3) (q := 179) (cap := 117794279957) (num := 16779110400) (den := 8489376567) (n := 99) (pw := 179) (s := 180) (rec_ok (a := gtest 3020239872000 1519598405493) O702) E703.down)) (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 6 99946 181 S711.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 2 99944 193 S710.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 1 99943 197 S709.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 6 99937 199 S708.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 14 99923 211 S707.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 15 99908 239 S706.down (qloop_seg (gBB 2) 3 117794279957 16779110400 8489376567 34 99874 269 S705.down T704.down))))))))))))))))))))))

private def C720 : PLift (caseOK 4 1 1 1 31 2 = true) := ⟨by decide +kernel⟩
private def C721 : PLift (caseOK 4 1 1 1 31 3 = true) := ⟨by decide +kernel⟩
private def C722 : PLift (caseOK 4 1 1 1 31 4 = true) := ⟨by decide +kernel⟩
private def C723 : PLift (caseOK 4 1 1 1 31 5 = true) := ⟨by decide +kernel⟩
private lemma QH724 : qsR 4 1 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 5, caseOK 4 1 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O719)
    · exact C720.down
    · exact C721.down
    · exact C722.down
    · exact C723.down
  show (smallDiv 31 || (List.range' 1 5).all (fun e => caseOK 4 1 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS725 : PLift (qsR 4 1 1 1 33 40 = true) := ⟨by decide +kernel⟩
private def X126 : PLift (boxOK 4 1 1 1 = true) := ⟨box_of (qs_cutA 41 (qs_split 31 1 40 QH724 QS725.down) (by decide +kernel))⟩

private def X127 : PLift (boxOK 4 1 1 2 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 4 1 1 3 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 4 1 1 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 4 1 2 1 = true) := ⟨box_of (qs_cutA 43 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 4 1 2 2 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 4 1 2 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 4 1 3 1 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 4 1 3 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 4 1 4 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 4 2 1 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 4 2 1 2 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 4 2 1 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 4 2 2 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 4 2 2 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 4 2 3 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 4 3 1 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 4 3 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 4 3 2 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 4 4 1 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 5 1 1 1 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 5 1 1 2 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 5 1 1 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 5 1 2 1 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 5 1 2 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 5 1 3 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 5 2 1 1 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 5 2 1 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 5 2 2 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 5 2 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 5 3 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 5 3 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 5 4 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 6 1 1 1 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 6 1 1 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 6 1 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 6 1 2 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 6 1 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 6 1 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 6 2 1 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 6 2 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 6 2 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 6 3 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 7 1 1 1 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 7 1 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 7 1 2 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 7 2 1 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 8 1 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 8 1 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X175 : PLift (boxOK 8 1 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X176 : PLift (boxOK 8 2 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X177 : PLift (boxOK 9 1 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b1, b2, b3, b4] => boxOK b1 b2 b3 b4
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3, b4] => decide (PF b1 b2 b3 b4 * 51666615 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 b4 ≤ SF b1 b2 b3 b4)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 1, 3], [1, 1, 1, 4], [1, 1, 1, 5], [1, 1, 1, 6], [1, 1, 2, 1], [1, 1, 2, 2], [1, 1, 2, 3], [1, 1, 2, 4], [1, 1, 2, 5], [1, 1, 3, 1], [1, 1, 3, 2], [1, 1, 3, 3], [1, 1, 3, 4], [1, 1, 4, 1], [1, 1, 4, 2], [1, 1, 4, 3], [1, 1, 5, 1], [1, 1, 5, 2], [1, 1, 6, 1], [1, 2, 1, 1], [1, 2, 1, 2], [1, 2, 1, 3], [1, 2, 1, 4], [1, 2, 1, 5], [1, 2, 2, 1], [1, 2, 2, 2], [1, 2, 2, 3], [1, 2, 2, 4], [1, 2, 3, 1], [1, 2, 3, 2], [1, 2, 3, 3], [1, 2, 4, 1], [1, 2, 4, 2], [1, 2, 5, 1], [1, 3, 1, 1], [1, 3, 1, 2], [1, 3, 1, 3], [1, 3, 1, 4]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[1, 3, 2, 1], [1, 3, 2, 2], [1, 3, 2, 3], [1, 3, 3, 1], [1, 3, 3, 2], [1, 3, 4, 1], [1, 4, 1, 1], [1, 4, 1, 2], [1, 4, 1, 3], [1, 4, 2, 1], [1, 4, 2, 2], [1, 4, 3, 1], [1, 5, 1, 1], [1, 5, 1, 2], [1, 5, 2, 1], [1, 6, 1, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 6).flatMap (fun b3 => (List.range' 1 6).map (fun b4 => [1, b2, b3, b4])))

private def cover1 : PLift ((allB1).filter liveP = liveL0 ++ (liveL1)) := ⟨by decide +kernel⟩

private lemma boxv1 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 1 b2 b3 b4 < 2 * PF 1 b2 b3 b4) (hs : PF 1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 1 b2 b3 b4 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 1 7 1 1 ≤ PF 1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 7 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 1 1 7 1 ≤ PF 1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 7 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 6 := by
    by_contra hc
    have k1 : PF 1 1 1 7 ≤ PF 1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 1 7 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [1, b2, b3, b4] ∈ allB1 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [1, b2, b3, b4] ∈ liveL0 ++ (liveL1) := by
    rw [← cover1.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 [1, b2, b3, b4] h
  exact LC1 [1, b2, b3, b4] hlv

private def liveL2 : List (List ℕ) :=
  [[2, 1, 1, 1], [2, 1, 1, 2], [2, 1, 1, 3], [2, 1, 1, 4], [2, 1, 1, 5], [2, 1, 2, 1], [2, 1, 2, 2], [2, 1, 2, 3], [2, 1, 2, 4], [2, 1, 3, 1], [2, 1, 3, 2], [2, 1, 3, 3], [2, 1, 4, 1], [2, 1, 4, 2], [2, 1, 5, 1], [2, 2, 1, 1], [2, 2, 1, 2], [2, 2, 1, 3], [2, 2, 1, 4], [2, 2, 2, 1], [2, 2, 2, 2], [2, 2, 2, 3], [2, 2, 3, 1], [2, 2, 3, 2], [2, 2, 4, 1], [2, 3, 1, 1], [2, 3, 1, 2], [2, 3, 1, 3], [2, 3, 2, 1], [2, 3, 2, 2], [2, 3, 3, 1], [2, 4, 1, 1], [2, 4, 1, 2], [2, 4, 2, 1], [2, 5, 1, 1], [2, 5, 2, 1], [2, 6, 1, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).flatMap (fun b3 => (List.range' 1 5).map (fun b4 => [2, b2, b3, b4])))

private def cover2 : PLift ((allB2).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 2 b2 b3 b4 < 2 * PF 2 b2 b3 b4) (hs : PF 2 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 2 b2 b3 b4 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 2 7 1 1 ≤ PF 2 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 7 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 2 1 6 1 ≤ PF 2 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 6 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 5 := by
    by_contra hc
    have k1 : PF 2 1 1 6 ≤ PF 2 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 1 6 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [2, b2, b3, b4] ∈ allB2 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [2, b2, b3, b4] ∈ liveL2 := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 [2, b2, b3, b4] hlv

private def liveL3 : List (List ℕ) :=
  [[3, 1, 1, 1], [3, 1, 1, 2], [3, 1, 1, 3], [3, 1, 1, 4], [3, 1, 2, 1], [3, 1, 2, 2], [3, 1, 2, 3], [3, 1, 3, 1], [3, 1, 3, 2], [3, 1, 3, 3], [3, 1, 4, 1], [3, 1, 4, 2], [3, 1, 5, 1], [3, 2, 1, 1], [3, 2, 1, 2], [3, 2, 1, 3], [3, 2, 1, 4], [3, 2, 2, 1], [3, 2, 2, 2], [3, 2, 2, 3], [3, 2, 3, 1], [3, 2, 3, 2], [3, 2, 4, 1], [3, 3, 1, 1], [3, 3, 1, 2], [3, 3, 1, 3], [3, 3, 2, 1], [3, 3, 2, 2], [3, 3, 3, 1], [3, 4, 1, 1], [3, 4, 1, 2], [3, 4, 2, 1], [3, 5, 1, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).flatMap (fun b3 => (List.range' 1 4).map (fun b4 => [3, b2, b3, b4])))

private def cover3 : PLift ((allB3).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 3 b2 b3 b4 < 2 * PF 3 b2 b3 b4) (hs : PF 3 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 3 b2 b3 b4 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 3 6 1 1 ≤ PF 3 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 6 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 3 1 6 1 ≤ PF 3 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 6 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 3 1 1 5 ≤ PF 3 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 5 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [3, b2, b3, b4] ∈ allB3 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [3, b2, b3, b4] ∈ liveL3 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [3, b2, b3, b4] hlv

private def liveL4 : List (List ℕ) :=
  [[4, 1, 1, 1], [4, 1, 1, 2], [4, 1, 1, 3], [4, 1, 1, 4], [4, 1, 2, 1], [4, 1, 2, 2], [4, 1, 2, 3], [4, 1, 3, 1], [4, 1, 3, 2], [4, 1, 4, 1], [4, 2, 1, 1], [4, 2, 1, 2], [4, 2, 1, 3], [4, 2, 2, 1], [4, 2, 2, 2], [4, 2, 3, 1], [4, 3, 1, 1], [4, 3, 1, 2], [4, 3, 2, 1], [4, 4, 1, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).flatMap (fun b3 => (List.range' 1 4).map (fun b4 => [4, b2, b3, b4])))

private def cover4 : PLift ((allB4).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 4 b2 b3 b4 < 2 * PF 4 b2 b3 b4) (hs : PF 4 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 4 b2 b3 b4 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 4 5 1 1 ≤ PF 4 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 5 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 4 1 5 1 ≤ PF 4 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 5 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 4 1 1 5 ≤ PF 4 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 5 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [4, b2, b3, b4] ∈ allB4 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [4, b2, b3, b4] ∈ liveL4 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [4, b2, b3, b4] hlv

private def liveL5 : List (List ℕ) :=
  [[5, 1, 1, 1], [5, 1, 1, 2], [5, 1, 1, 3], [5, 1, 2, 1], [5, 1, 2, 2], [5, 1, 3, 1], [5, 2, 1, 1], [5, 2, 1, 2], [5, 2, 2, 1], [5, 2, 3, 1], [5, 3, 1, 1], [5, 3, 2, 1], [5, 4, 1, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [5, b2, b3, b4])))

private def cover5 : PLift ((allB5).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 5 b2 b3 b4 < 2 * PF 5 b2 b3 b4) (hs : PF 5 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 5 b2 b3 b4 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 5 5 1 1 ≤ PF 5 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 5 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 5 1 4 1 ≤ PF 5 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 4 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 5 1 1 4 ≤ PF 5 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 4 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [5, b2, b3, b4] ∈ allB5 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [5, b2, b3, b4] ∈ liveL5 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [5, b2, b3, b4] hlv

private def liveL6 : List (List ℕ) :=
  [[6, 1, 1, 1], [6, 1, 1, 2], [6, 1, 1, 3], [6, 1, 2, 1], [6, 1, 2, 2], [6, 1, 3, 1], [6, 2, 1, 1], [6, 2, 1, 2], [6, 2, 2, 1], [6, 3, 1, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [6, b2, b3, b4])))

private def cover6 : PLift ((allB6).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 6 b2 b3 b4 < 2 * PF 6 b2 b3 b4) (hs : PF 6 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 6 b2 b3 b4 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 6 4 1 1 ≤ PF 6 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 4 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 6 1 4 1 ≤ PF 6 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 4 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 6 1 1 4 ≤ PF 6 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 4 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [6, b2, b3, b4] ∈ allB6 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [6, b2, b3, b4] ∈ liveL6 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [6, b2, b3, b4] hlv

private def liveL7 : List (List ℕ) :=
  [[7, 1, 1, 1], [7, 1, 1, 2], [7, 1, 2, 1], [7, 2, 1, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [7, b2, b3, b4])))

private def cover7 : PLift ((allB7).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 7 b2 b3 b4 < 2 * PF 7 b2 b3 b4) (hs : PF 7 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 7 b2 b3 b4 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 7 3 1 1 ≤ PF 7 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 3 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 7 1 3 1 ≤ PF 7 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 3 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 7 1 1 3 ≤ PF 7 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 3 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [7, b2, b3, b4] ∈ allB7 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [7, b2, b3, b4] ∈ liveL7 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [7, b2, b3, b4] hlv

private def liveL8 : List (List ℕ) :=
  [[8, 1, 1, 1], [8, 1, 1, 2], [8, 1, 2, 1], [8, 2, 1, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [8, b2, b3, b4])))

private def cover8 : PLift ((allB8).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 8 b2 b3 b4 < 2 * PF 8 b2 b3 b4) (hs : PF 8 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 8 b2 b3 b4 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 8 3 1 1 ≤ PF 8 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 3 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 8 1 3 1 ≤ PF 8 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 3 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 8 1 1 3 ≤ PF 8 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 3 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [8, b2, b3, b4] ∈ allB8 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [8, b2, b3, b4] ∈ liveL8 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [8, b2, b3, b4] hlv

private def liveL9 : List (List ℕ) :=
  [[9, 1, 1, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X177.down, fun _ h => nomatch h⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [9, b2, b3, b4])))

private def cover9 : PLift ((allB9).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 9 b2 b3 b4 < 2 * PF 9 b2 b3 b4) (hs : PF 9 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK 9 b2 b3 b4 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 9 2 1 1 ≤ PF 9 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 2 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 9 1 2 1 ≤ PF 9 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 2 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 9 1 1 2 ≤ PF 9 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 1 2 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  have hm : [9, b2, b3, b4] ∈ allB9 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [9, b2, b3, b4] ∈ liveL9 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [9, b2, b3, b4] hlv

private lemma box_all {b1 b2 b3 b4 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hs : PF b1 b2 b3 b4 * 51666615 < 10 ^ 21) : boxOK b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 10 1 1 1 ≤ PF b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 1 1 * 51666615 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 51666615 k1
    omega
  rcases Nat.lt_or_ge (SF b1 b2 b3 b4) (2 * PF b1 b2 b3 b4) with hna | hab
  · interval_cases b1
    · exact boxv1 hb2 hb3 hb4 hna hs
    · exact boxv2 hb2 hb3 hb4 hna hs
    · exact boxv3 hb2 hb3 hb4 hna hs
    · exact boxv4 hb2 hb3 hb4 hna hs
    · exact boxv5 hb2 hb3 hb4 hna hs
    · exact boxv6 hb2 hb3 hb4 hna hs
    · exact boxv7 hb2 hb3 hb4 hna hs
    · exact boxv8 hb2 hb3 hb4 hna hs
    · exact boxv9 hb2 hb3 hb4 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 b3 b4 q e : ℕ} (h : qsOK b1 b2 b3 b4 = true) (hq : q.Prime) (hlo : 31 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21) (hP : 798399 ≤ PF b1 b2 b3 b4) : caseOK b1 b2 b3 b4 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 1042 := by
    by_contra hc
    have k1 : 1043 * RQ 1043 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 798399 * (q * RQ q) ≤ PF b1 b2 b3 b4 * q ^ e * RQ q := by
      calc 798399 * (q * RQ q) = 798399 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 b4 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 798399 * (1043 * RQ 1043) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 798399 k1
    omega
  have heq : e ≤ 5 := by
    by_contra hc
    have k1 : 31 ^ 6 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 798399 * 31 ^ 6 * RQ 31 ≤ PF b1 b2 b3 b4 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 798399 * 31 ^ 6 * RQ 31 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 31 506 2 := List.mem_range'.mpr ⟨(q - 31) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 b4 q e : ℕ} (h : caseOK b1 b2 b3 b4 q e = true) (hs : PF b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 b4 q = false) :
    ((42 ≤ Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 * q ^ e)) (SF b1 b2 b3 b4 * sigmaPE q e) (PF b1 b2 b3 b4 * q ^ e) = true) ∨ SF b1 b2 b3 b4 * tN q 4 ≤ 2 * PF b1 b2 b3 b4 * tD q 4 := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 b4 : ℕ} (h : boxOK b1 b2 b3 b4 = true) (hs : PF b1 b2 b3 b4 * 51666615 < 10 ^ 21) :
    2 * PF b1 b2 b3 b4 ≤ SF b1 b2 b3 b4 ∨ qsOK b1 b2 b3 b4 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 b4 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 31 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 b4 q1 = false)
    (hlt : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21) (hw : (PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 33 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 35 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 37 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 39 ≤ q5 := by omega
  have hP := P0_le hb1 hb2 hb3 hb4
  have hPd := P0_dvd hb1 hb2 hb3 hb4
  have hPpos : 0 < PF b1 b2 b3 b4 := by omega
  have s0 : PF b1 b2 b3 b4 * 51666615 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * 51666615 = PF b1 b2 b3 b4 * (31 * 33 * 35 * 37 * 39) := by norm_num
      _ ≤ PF b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 31 ≤ q1 ^ f1 by omega)) (show 33 ≤ q2 ^ f2 by omega)) (show 35 ≤ q3 ^ f3 by omega)) (show 37 ≤ q4 ^ f4 by omega)) (show 39 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 b3 b4 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ f1 * RQ q1 = PF b1 b2 b3 b4 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) := by rfl
      _ ≤ PF b1 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 b3 b4 * q1 ^ 5 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ 5 = PF b1 b2 b3 b4 * (q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 4 = PF b1 b2 b3 b4 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 798399 * 31 ≤ PF b1 b2 b3 b4 * q1 ^ f1 := Nat.mul_le_mul hP (show 31 ≤ q1 ^ f1 by omega)
  have M2 : 798399 * 31 * 33 ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 33 ≤ q2 ^ f2 by omega)
  have M3 : 798399 * 31 * 33 * 35 ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 35 ≤ q3 ^ f3 by omega)
  have M4 : 798399 * 31 * 33 * 35 * 37 ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 37 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 b4 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 b4 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b2 b3 b4 ∣ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 hb4 s0) s0 with hab0 | hqs
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3 b4) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := ppS4 hb1 hb2 hb3 hb4
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 b4 * q1 ^ f1).divisors, d = SF b1 b2 b3 b4 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with (⟨hgm, hho⟩ | hbb) | hcut
  · have g1 : Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 b4 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 b4 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 b4 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 b4 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 1047) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 2522) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 10698) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 187033) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 1047) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 2522) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 10698) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 187033) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b1 b2 b3 b4 * q1 ^ f1) (PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 1047) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 2522) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 10698) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 187033) sz3 M3 (by norm_num) (by norm_num)) f4
    have ht : tailC 4 q1 (PF b1 b2 b3 b4) (PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q1, f1, hp1, le_rfl, nd1, hf1, q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    exact ab_cut ht hPpos (by omega) (by rw [sigPF]; exact hcut) hw.1

end Erdos470S223A184

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, -, -, -, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨x5, xs⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩, ⟨hpa4, rfl, hb4⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S223A184.covB b1 b2 b3 b4 q1 = true
  · simp only [Erdos470S223A184.covB, decide_eq_true_eq] at hcv
    have hx0 := hcv
    exact prem0 [(3, 2), (7, b1), (19, b2), (23, b3), (29, b4)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))),
      by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S223A184.covB b1 b2 b3 b4 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S223A184.PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S223A184.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S223A184.mainC hb1 hb2 hb3 hb4 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
