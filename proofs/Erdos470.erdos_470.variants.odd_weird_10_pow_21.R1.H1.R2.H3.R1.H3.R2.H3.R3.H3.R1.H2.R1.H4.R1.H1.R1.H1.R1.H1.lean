import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1: the far window of the link (first new prime 31 with second new prime 41 or more)
The premises are used inside the search: when the search reaches a prefix that a premise covers, it stops at the
premise's start. The rest is closed by a kernel-checked search over the remaining primes with abundance and size caps;
the last prime is handled through subset-sum interval lists, and the search is cut into small checks joined by
window-split and peel lemmas. The divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs
of `bdolan02` (PRs 235310, 235023); the search engine extends workers s165, s169 and s173; the premise covers are by s175;
the window cut is by s182. -/

namespace Erdos470S182i0T


/- Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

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




/- Part 2a: verified subset-sum interval lists (from the s156 box files of `bdolan02`) -/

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

private def covd (ivs : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  ivs.any (fun iv => decide (iv.1 ≤ x) && decide (x ≤ iv.2))

private lemma covd_spec {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {x : ℕ} (hv : ValidIvs S ivs)
    (h : covd ivs x = true) : ∃ T ⊆ S, ∑ d ∈ T, d = x := by
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hv iv hiv x hc.1 hc.2

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private lemma validIvs_mul {N : ℕ} {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) {m : ℕ}
    (hm : m ≠ 0) : ValidIvs (N * m).divisors ivs := by
  by_cases hN0 : N = 0
  · rw [hN0, zero_mul]; rw [hN0] at hv; exact hv
  · exact validIvs_sub (Nat.divisors_subset_of_dvd (mul_ne_zero hN0 hm) (dvd_mul_right N m)) hv

/- Part 2: products over factor lists, the search and its soundness (s165) -/

private def pp (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod
private def ps (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod

private lemma pp_nil : pp [] = 1 := rfl
private lemma ps_nil : ps [] = 1 := rfl
private lemma pp_cons (p e : ℕ) (l : List (ℕ × ℕ)) : pp ((p, e) :: l) = p ^ e * pp l := by
  simp [pp]
private lemma ps_cons (p e : ℕ) (l : List (ℕ × ℕ)) : ps ((p, e) :: l) = sigmaPE p e * ps l := by
  simp [ps]
private lemma pp_append (a b : List (ℕ × ℕ)) : pp (a ++ b) = pp a * pp b := by
  simp [pp, List.map_append, List.prod_append]
private lemma ps_append (a b : List (ℕ × ℕ)) : ps (a ++ b) = ps a * ps b := by
  simp [ps, List.map_append, List.prod_append]

private lemma pp_pos : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, 0 < x.1) → 0 < pp l
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons]
    have hp : 0 < p := h (p, e) (by simp)
    exact Nat.mul_pos (pow_pos hp e) (pp_pos t (fun x hx => h x (by simp [hx])))

private lemma sigma_pp (l : List (ℕ × ℕ)) (h1 : ∀ x ∈ l, x.1.Prime)
    (h2 : l.Pairwise (fun x y => x.1 < y.1)) : ∑ d ∈ (pp l).divisors, d = ps l :=
  sum_divisors_eq_prod_sigmaPE l h1 h2

private lemma two_lt_sigma {n : ℕ} (hn : 0 < n) (hW : n.Weird) : 2 * n < ∑ d ∈ n.divisors, d := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have h1 : n < ∑ i ∈ n.properDivisors, i := hW.1
  omega

private lemma tail_ratio {p : ℕ} (hp : 2 ≤ p) : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1) →
    ps ys * (p - 1) ^ ys.length ≤ pp ys * p ^ ys.length
  | [], _ => by simp [pp, ps]
  | (q, a) :: t, h => by
    have hq : p ≤ q := h (q, a) (by simp)
    have ih := tail_ratio hp t (fun y hy => h y (by simp [hy]))
    have h1 := sigmaPE_mul_sub_lt_of_le hp hq a
    rw [ps_cons, pp_cons, List.length_cons, pow_succ, pow_succ]
    calc sigmaPE q a * ps t * ((p - 1) ^ t.length * (p - 1))
        = (sigmaPE q a * (p - 1)) * (ps t * (p - 1) ^ t.length) := by ring
      _ ≤ (q ^ a * p) * (pp t * p ^ t.length) := Nat.mul_le_mul h1.le ih
      _ = q ^ a * pp t * (p ^ t.length * p) := by ring

private lemma tail_size {p : ℕ} : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1 ∧ 0 < y.2) →
    p ^ ys.length ≤ pp ys
  | [], _ => by simp [pp]
  | (q, a) :: t, h => by
    have hq := h (q, a) (by simp)
    have ha : 0 < a := hq.2
    have hq1 : p ≤ q := hq.1
    have ih := tail_size t (fun y hy => h y (by simp [hy]))
    rw [pp_cons, List.length_cons, pow_succ']
    have h1 : p ≤ q ^ a := le_trans hq1 (Nat.le_self_pow (by omega) q)
    exact Nat.mul_le_mul h1 ih

private def F : ℕ × ℕ → (ℕ → Prop) → ℕ → Prop := fun x rest cutoff =>
  cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)

private lemma foldr_all : ∀ (ys : List (ℕ × ℕ)) (c : ℕ), ys.foldr F (fun _ => True) c →
    ∀ y ∈ ys, c ≤ y.1 ∧ 0 < y.2
  | [], _, _ => by simp
  | (q, a) :: t, c, h => by
    simp only [List.foldr_cons, F] at h
    obtain ⟨hc, _, _, _, ha, hr⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hc, ha⟩
    · have h2 := foldr_all t (q + 2) hr y hy
      have h3 := h2.1
      exact ⟨by omega, h2.2⟩

private def drops : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | (p, e) :: t => ((p, e - 1) :: t) :: (drops t).map (fun g => (p, e) :: g)

private lemma drops_spec : ∀ (fs : List (ℕ × ℕ)), (∀ x ∈ fs, 0 < x.2) → ∀ g ∈ drops fs,
    g.map Prod.fst = fs.map Prod.fst ∧ ∃ x ∈ fs, pp g * x.1 = pp fs
  | [], _, g, hg => by simp [drops] at hg
  | (p, e) :: t, hpos, g, hg => by
    simp only [drops, List.mem_cons, List.mem_map] at hg
    have he : 0 < e := hpos (p, e) (by simp)
    rcases hg with rfl | ⟨g', hg', rfl⟩
    · refine ⟨by simp, (p, e), by simp, ?_⟩
      rw [pp_cons, pp_cons]
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    · obtain ⟨hmap, x, hx, hxe⟩ := drops_spec t (fun y hy => hpos y (by simp [hy])) g' hg'
      refine ⟨by simp [hmap], x, by simp [hx], ?_⟩
      rw [pp_cons, pp_cons, ← hxe]; ring

private def hasDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then false else if p % d = 0 then true else hasDiv p f (d + 2)

private lemma hasDiv_spec {p : ℕ} (hp : p.Prime) : ∀ f d, 2 ≤ d → hasDiv p f d = true → False
  | 0, d, _, h => by simp [hasDiv] at h
  | f + 1, d, hd, h => by
    simp only [hasDiv] at h
    by_cases h1 : p < d * d
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h2
        rcases hp.eq_one_or_self_of_dvd d hdvd with h3 | h3
        · omega
        · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
          omega
      · rw [if_neg h2] at h
        exact hasDiv_spec hp f (d + 2) (by omega) h

private def gcdL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private def gcdM : ℕ := 9795170322499541715631254099103190523061986195294684111941302664484333158189935330925975824394741160798114779557718009574594764862607633364146141495426324511681365696202008969571005479130696817479735741878598360836121705033559258113830566567596244424494957446078594154339948437568719759669451984047452774875193203553016918293330341769600505817958950019952247532601649874771492996567334907402659237040290603945562955

private lemma gcdL_prod : gcdL.prod = gcdM := by decide +kernel

private lemma gcdL_le : ∀ l ∈ gcdL, 0 < l ∧ l ≤ 1000 := by decide +kernel

/-- composite test: trial division up to 1000, a gcd with the product of the odd primes below 1000 above -/
private def isComp (p : ℕ) : Bool := if 1000 < p then decide (1 < Nat.gcd gcdM p) else hasDiv p p 3

private lemma isComp_spec {p : ℕ} (hp : p.Prime) (h : isComp p = true) : False := by
  unfold isComp at h
  split_ifs at h with h1
  · have h2 : 1 < Nat.gcd gcdM p := of_decide_eq_true h
    rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right gcdM p) with h4 | h4
    · omega
    · have h5 : p ∣ gcdM := by
        have h6 := Nat.gcd_dvd_left gcdM p
        rwa [h4] at h6
      rw [← gcdL_prod] at h5
      obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp h5
      have h6 := gcdL_le z hz
      have h7 := Nat.le_of_dvd h6.1 hdz
      omega
  · exact hasDiv_spec hp _ _ (by norm_num) h

private def nextOdd (m : ℕ) : ℕ := 2 * ((m + 1) / 2) + 1

private lemma ndvd_pp {fs : List (ℕ × ℕ)} {q : ℕ} (hq : q.Prime) (hfpr : ∀ x ∈ fs, x.1.Prime)
    (hlt : ∀ x ∈ fs, x.1 < q) : ¬ q ∣ pp fs := by
  intro hd
  unfold pp at hd
  obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hq)).mp hd
  obtain ⟨⟨r, e2⟩, hx, rfl⟩ := List.mem_map.mp hz
  have h1 := (Nat.prime_dvd_prime_iff_eq hq (hfpr (r, e2) hx)).mp (hq.dvd_of_dvd_pow hdz)
  have h2 := hlt (r, e2) hx
  simp only at h1 h2
  omega

private def decode : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | (p, e) :: t, c => p ^ (c % (e + 1)) * decode t (c / (e + 1))

private def descB : List ℕ → Bool
  | a :: b :: t => decide (b < a) && descB (b :: t)
  | _ => true

private lemma descB_pw : ∀ l : List ℕ, descB l = true → l.Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    simp only [descB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := descB_pw (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans (List.rel_of_pairwise_cons ih hx) h.1

private def witOK (N S : ℕ) (ds : List ℕ) : Bool :=
  descB ds && ds.all (fun d => decide (N % d = 0) && decide (d < N)) && decide (ds.sum + 2 * N = S)

private def leafF (fs : List (ℕ × ℕ)) (N S : ℕ) (ws : List (List ℕ)) : Option (List (List ℕ)) :=
  if S ≤ 2 * N then some ws
  else if (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) then some ws
  else match ws with
    | [] => none
    | w :: ws' => if witOK N S (w.map (decode fs)) then some ws' else none

private abbrev Fn := List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → Option (List (List ℕ))

private def Ext (fs : List (ℕ × ℕ)) (start U k : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), (U = 0 ∨ ∀ x ∈ ys.head?, x.1 < U) →
    ys.foldr F (fun _ => True) start → ys.length = k →
    (∀ x ∈ fs ++ ys, x.1.Prime) → (fs ++ ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ ys) < 10 ^ 21 → (pp (fs ++ ys)).Weird →
    (∀ d ∈ (pp (fs ++ ys)).properDivisors, d.Deficient) → False

private def Sound (g : Fn) (k : ℕ) : Prop :=
  ∀ fs N S start U ivs ws ws', g fs N S start U ivs ws = some ws' → N = pp fs → S = ps fs →
    (∀ x ∈ fs, 0 < x.2) → start % 2 = 1 → 3 ≤ start → ValidIvs N.divisors ivs → Ext fs start U k

private def leafG : Fn := fun fs N S _ _ _ ws => leafF fs N S ws

private lemma leaf_sound : Sound leafG 0 := by
  intro fs N S start U ivs ws ws' h hN hS hpos _ _ _ ys _ _ hlen hpr hpw hlt hW hD
  simp only [leafG] at h
  rcases ys with _ | ⟨y, ys⟩
  swap
  · simp at hlen
  simp only [List.append_nil] at hpr hpw hlt hW hD
  rw [← hN] at hW hD
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hpr x hx).pos)
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hpr hpw
  have hab := two_lt_sigma hNpos hW
  simp only [leafF] at h
  by_cases h1 : S ≤ 2 * N
  · omega
  rw [if_neg h1] at h
  by_cases h2 : (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) = true
  · obtain ⟨g, hg, hgc⟩ := List.any_eq_true.mp h2
    have hgc' : 2 * pp g ≤ ps g := of_decide_eq_true hgc
    obtain ⟨hmap, x, hx, hxe⟩ := drops_spec fs hpos g hg
    have hxp : x.1.Prime := hpr x hx
    have hgpr : ∀ y ∈ g, y.1.Prime := by
      intro y hy
      have h3 : y.1 ∈ g.map Prod.fst := List.mem_map_of_mem hy
      rw [hmap] at h3
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp h3
      rw [← hzy]; exact hpr z hz
    have hgpw : g.Pairwise (fun x y => x.1 < y.1) := by
      have h3 : (fs.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr hpw
      rw [← hmap] at h3
      exact List.pairwise_map.mp h3
    have hgσ := sigma_pp g hgpr hgpw
    have hgpos : 0 < pp g := pp_pos g (fun y hy => (hgpr y hy).pos)
    have hmem : pp g ∈ N.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨x.1, by rw [hN, ← hxe]⟩, ?_⟩
      rw [hN, ← hxe]
      have h4 := hxp.two_le
      have h5 : pp g * 2 ≤ pp g * x.1 := Nat.mul_le_mul_left _ h4
      omega
    have hdef : ∑ d ∈ (pp g).properDivisors, d < pp g := hD _ hmem
    have hsplit : ∑ d ∈ (pp g).divisors, d = (∑ d ∈ (pp g).properDivisors, d) + pp g := by
      rw [← Nat.insert_self_properDivisors hgpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  rw [if_neg h2] at h
  rcases ws with _ | ⟨w, ws''⟩
  · simp at h
  simp only at h
  by_cases h3 : witOK N S (w.map (decode fs)) = true
  · simp only [witOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
    obtain ⟨⟨hdesc, hall⟩, hsum⟩ := h3
    have hnd : (w.map (decode fs)).Nodup :=
      (descB_pw _ hdesc).imp (fun h => (Nat.ne_of_lt h).symm)
    have hT : (w.map (decode fs)).toFinset ⊆ N.properDivisors := by
      intro d hd
      rw [List.mem_toFinset] at hd
      have h4 := hall d hd
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4.1, h4.2⟩
    have hTs : ∑ d ∈ (w.map (decode fs)).toFinset, d = (∑ d ∈ N.divisors, d) - 2 * N := by
      rw [List.sum_toFinset _ hnd, hsig, List.map_id']
      omega
    exact hW.2 (pseudoperfect_of_complement hNpos (by omega) hT hTs)
  · rw [if_neg h3] at h; simp at h

private def shiftIvs (ivs0 : List (ℕ × ℕ)) (p : ℕ) (iv2 : ℕ × ℕ) : List (ℕ × ℕ) :=
  (ivs0.filter (fun iv => decide (iv.1 + p ≤ iv.2 + 1))).map (fun iv => (iv.1 + p * iv2.1, iv.2 + p * iv2.2))

private def minkIvs (ivs0 : List (ℕ × ℕ)) (p : ℕ) (ivs2 : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (ivs2.filter (fun iv2 => decide (iv2.1 ≤ iv2.2))).foldl (fun out iv2 => mergeIvs out (shiftIvs ivs0 p iv2)) ivs0

private lemma validIvs_mink_one {A B C : Finset ℕ} {p a1 b1 a2 b2 : ℕ} (hp : 0 < p) (hw : a1 + p ≤ b1 + 1)
    (hA : ∀ t, a1 ≤ t → t ≤ b1 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hB : ∀ t, a2 ≤ t → t ≤ b2 → ∃ T ⊆ B, ∑ d ∈ T, d = t) (hle : a2 ≤ b2)
    (hAC : A ⊆ C) (hBC : ∀ b ∈ B, p * b ∈ C) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ p * b) :
    ∀ t, a1 + p * a2 ≤ t → t ≤ b1 + p * b2 → ∃ T ⊆ C, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨x, y, hxy, hx1, hx2, hy1, hy2⟩ : ∃ x y, t = x + p * y ∧ a1 ≤ x ∧ x ≤ b1 ∧ a2 ≤ y ∧ y ≤ b2 := by
    have hdm := Nat.div_add_mod (t - a1) p
    have hmod := Nat.mod_lt (t - a1) hp
    have hc2 : p * a2 = a2 * p := Nat.mul_comm _ _
    by_cases hc : (t - a1) / p ≤ b2
    · refine ⟨a1 + (t - a1) % p, (t - a1) / p, by omega, by omega, by omega, ?_, hc⟩
      rw [Nat.le_div_iff_mul_le hp]
      omega
    · have hc' : (b2 + 1) * p ≤ t - a1 := (Nat.le_div_iff_mul_le hp).mp (by omega)
      have hc3 : (b2 + 1) * p = p * b2 + p := by ring
      exact ⟨t - p * b2, b2, by omega, by omega, by omega, hle, le_rfl⟩
  obtain ⟨T1, hT1, hs1⟩ := hA x hx1 hx2
  obtain ⟨T2, hT2, hs2⟩ := hB y hy1 hy2
  refine ⟨T1 ∪ T2.image (fun d => p * d), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hAC (hT1 hz)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      exact hBC b (hT2 hb)
  · rw [Finset.sum_union, Finset.sum_image, ← Finset.mul_sum, hs1, hs2]
    · exact hxy.symm
    · intro u _ v _ huv
      exact Nat.eq_of_mul_eq_mul_left hp huv
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨b, hb, hbz⟩ := Finset.mem_image.mp hz2
      exact hdisj z (hT1 hz1) b (hT2 hb) hbz.symm

private lemma validIvs_mink {A B C : Finset ℕ} {p : ℕ} (hp : 0 < p) (hAC : A ⊆ C)
    (hBC : ∀ b ∈ B, p * b ∈ C) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ p * b) {ivs0 ivs2 : List (ℕ × ℕ)}
    (hA : ValidIvs A ivs0) (hB : ValidIvs B ivs2) : ValidIvs C (minkIvs ivs0 p ivs2) := by
  unfold minkIvs
  have key : ∀ (l acc : List (ℕ × ℕ)), (∀ iv2 ∈ l, iv2.1 ≤ iv2.2 ∧ iv2 ∈ ivs2) → ValidIvs C acc →
      ValidIvs C (l.foldl (fun out iv2 => mergeIvs out (shiftIvs ivs0 p iv2)) acc) := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h
    | cons iv2 l ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      apply validIvs_mergeIvs hacc
      obtain ⟨hle, hmem⟩ := hl iv2 (by simp)
      intro j hj t ht1 ht2
      simp only [shiftIvs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hj
      obtain ⟨iv, ⟨hiv, hw⟩, rfl⟩ := hj
      exact validIvs_mink_one hp hw (hA iv hiv) (hB iv2 hmem) hle hAC hBC hdisj t ht1 ht2
  exact key _ ivs0 (fun x hx => by
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨hx.2, hx.1⟩) (validIvs_sub hAC hA)

private lemma validIvs_step {N p e : ℕ} {ivs cur : List (ℕ × ℕ)} (hpP : p.Prime) (hndvd : ¬ p ∣ N)
    (hN0 : N ≠ 0) (hv : ValidIvs N.divisors ivs) (hc : ValidIvs (N * p ^ e).divisors cur) :
    ValidIvs (N * p ^ (e + 1)).divisors (minkIvs ivs p cur) := by
  have hne : N * p ^ (e + 1) ≠ 0 := mul_ne_zero hN0 (pow_ne_zero _ hpP.ne_zero)
  apply validIvs_mink hpP.pos _ _ _ hv hc
  · exact Nat.divisors_subset_of_dvd hne (dvd_mul_right N _)
  · intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    refine ⟨?_, hne⟩
    have h1 : N * p ^ (e + 1) = p * (N * p ^ e) := by ring
    rw [h1]
    exact Nat.mul_dvd_mul_left p hb.1
  · intro a ha b _ hab
    apply hndvd
    exact (Dvd.intro b hab.symm).trans (Nat.dvd_of_mem_divisors ha)

private def loopE (g : Fn) (fs : List (ℕ × ℕ)) (N S k p : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _, _ => none
  | f + 1, e, cur, ws =>
    if 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k then some ws
    else match g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 (minkIvs ivs p cur) ws with
      | none => none
      | some ws' => loopE g fs N S k p ivs f (e + 1) (minkIvs ivs p cur) ws'

private lemma loopE_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S p : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hp : p % 2 = 1) (hp3 : 3 ≤ p)
    {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) :
    ∀ f e cur ws ws', 1 ≤ e → (p.Prime → ¬ p ∣ N → ValidIvs (N * p ^ (e - 1)).divisors cur) →
    loopE g fs N S k p ivs f e cur ws = some ws' →
    ∀ a ys, e ≤ a → ys.foldr F (fun _ => True) (p + 2) → ys.length = k →
    (∀ x ∈ fs ++ (p, a) :: ys, x.1.Prime) → (fs ++ (p, a) :: ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ (p, a) :: ys) < 10 ^ 21 → (pp (fs ++ (p, a) :: ys)).Weird →
    (∀ d ∈ (pp (fs ++ (p, a) :: ys)).properDivisors, d.Deficient) → False := by
  intro f
  induction f with
  | zero => intro e cur ws ws' _ _ h; simp [loopE] at h
  | succ f ih =>
    intro e cur ws ws' he hcur h a ys hea hF hlen hpr hpw hlt hW hD
    simp only [loopE] at h
    by_cases hbig : 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k
    · have h1 : (p + 2) ^ k ≤ pp ys := by
        have h0 := tail_size ys (fun y hy => foldr_all ys (p + 2) hF y hy)
        rwa [hlen] at h0
      have h2 : p ^ e ≤ p ^ a := Nat.pow_le_pow_right (by omega) hea
      have h3 : pp (fs ++ (p, a) :: ys) = N * (p ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
      have h4 : N * p ^ e * (p + 2) ^ k ≤ N * (p ^ a * pp ys) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
      omega
    · rw [if_neg hbig] at h
      have hpP : p.Prime := hpr (p, a) (by simp)
      obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
      have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
      have hN0 : N ≠ 0 := (hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)).ne'
      have hndvd : ¬ p ∣ N := by
        intro hd
        rw [hN] at hd
        unfold pp at hd
        obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hpP)).mp hd
        obtain ⟨⟨q, e2⟩, hx, rfl⟩ := List.mem_map.mp hz
        have hxp := hfpr (q, e2) hx
        have h1 := (Nat.prime_dvd_prime_iff_eq hpP hxp).mp (hpP.dvd_of_dvd_pow hdz)
        have h2 := hcross (q, e2) hx (p, a) (by simp)
        simp only at h2 h1
        omega
      have hcur' : ValidIvs (N * p ^ e).divisors (minkIvs ivs p cur) := by
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        exact validIvs_step hpP hndvd hN0 hv (by simpa using hcur hpP hndvd)
      cases hres : g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 (minkIvs ivs p cur) ws with
      | none => rw [hres] at h; simp at h
      | some ws'' =>
        rw [hres] at h
        simp only at h
        rcases Nat.eq_or_lt_of_le hea with rfl | hlt'
        · have hext := hg _ _ _ _ _ _ _ _ hres
            (by rw [pp_append, pp_cons, pp_nil, hN]; ring)
            (by rw [ps_append, ps_cons, ps_nil, hS]; ring)
            (by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hpos x hx
              · simp only [List.mem_singleton] at hx
                subst hx
                show 0 < e
                omega)
            (by omega) (by omega) hcur'
          have heq : fs ++ [(p, e)] ++ ys = fs ++ (p, e) :: ys := by simp
          have h5 := hext ys (Or.inl rfl) hF hlen
          rw [heq] at h5
          exact h5 hpr hpw hlt hW hD
        · exact ih (e + 1) (minkIvs ivs p cur) ws'' ws' (by omega) (fun _ _ => by simpa using hcur') h a ys hlt' hF hlen hpr hpw hlt hW hD

private lemma cut_core {fs ys : List (ℕ × ℕ)} {N S q a : ℕ} (hN : N = pp fs) (hS : S = ps fs)
    (ha : 0 < a) (hys : 2 ≤ pp ys)
    (hpr : ∀ x ∈ fs ++ (q, a) :: ys, x.1.Prime) (hpw : (fs ++ (q, a) :: ys).Pairwise (fun x y => x.1 < y.1))
    (hD : ∀ d ∈ (pp (fs ++ (q, a) :: ys)).properDivisors, d.Deficient)
    (hNS : S < 2 * N) (hqD : q * (2 * N - S) ≤ S) : False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∑ d ∈ (N * q).divisors, d = S * sigmaPE q 1 := by
    have h1 := sigma_pp (fs ++ [(q, 1)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one, pow_one] at h1
    exact h1
  have hs1 : sigmaPE q 1 = 1 + q := by simp [sigmaPE]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hq2 := hqp.two_le
  have hn : pp (fs ++ (q, a) :: ys) = N * (q ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
  have hqa : q ≤ q ^ a := Nat.le_self_pow ha.ne' q
  have hmem : N * q ∈ (pp (fs ++ (q, a) :: ys)).properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    refine ⟨Nat.mul_dvd_mul_left N (Dvd.dvd.mul_right (dvd_pow_self q ha.ne') _), ?_⟩
    apply Nat.mul_lt_mul_of_pos_left _ hNpos
    have h3 : q ^ a * 2 ≤ q ^ a * pp ys := Nat.mul_le_mul_left _ hys
    omega
  have hdef : ∑ d ∈ (N * q).properDivisors, d < N * q := hD _ hmem
  have hcpos : 0 < N * q := Nat.mul_pos hNpos (by omega)
  have hsplit : ∑ d ∈ (N * q).divisors, d = (∑ d ∈ (N * q).properDivisors, d) + N * q := by
    rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  rw [hsig, hs1] at hsplit
  have e1 : S * (1 + q) = S + q * S := by ring
  have e2 : 2 * (N * q) = q * (2 * N - S) + q * S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNS.le]; ring
  omega

private def loopP (g : Fn) (fs : List (ℕ × ℕ)) (N S k U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨ 10 ^ 21 ≤ N * p ^ (k + 1) then
      some ws
    else if 0 < k ∧ S < 2 * N ∧ p * (2 * N - S) ≤ S then
      loopP g fs N S k U ivs f (nextOdd (S / (2 * N - S))) ws
    else if isComp p then loopP g fs N S k U ivs f (p + 2) ws
    else match loopE g fs N S k p ivs 64 1 ivs ws with
      | none => none
      | some ws' => loopP g fs N S k U ivs f (p + 2) ws'

private lemma loopP_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S U : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2)
    {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → loopP g fs N S k U ivs f p ws = some ws' → Ext fs p U (k + 1) := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [loopP] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    simp only [loopP] at h
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
        10 ^ 21 ≤ N * p ^ (k + 1)
    · rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
      · rcases hU with h0 | hU
        · exact hU0 h0
        · have h4 := hU (q, a) (by simp)
          simp only at h4 hpq
          omega
      · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
        have hab := two_lt_sigma hnpos hW
        rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
        have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
        rw [List.length_cons, hlen'] at hr
        have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
        have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
            2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
          calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
              = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
            _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
            _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
            _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
            _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
        have h5 := Nat.le_of_mul_le_mul_right h4 hpow
        omega
      · have h1 := tail_size ((q, a) :: ys) hall
        rw [List.length_cons, hlen'] at h1
        have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
        omega
    · rw [if_neg hstop] at h
      try simp only at hpq h2q hqp hqodd ha
      have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
      have hF2 : p + 2 ≤ q → ((q, a) :: ys).foldr F (fun _ => True) (p + 2) := by
        intro h2
        simp only [List.foldr_cons, F]
        exact ⟨h2, h2q, hqp, hqodd, ha, hF'⟩
      by_cases hcut : 0 < k ∧ S < 2 * N ∧ p * (2 * N - S) ≤ S
      · rw [if_pos hcut] at h
        obtain ⟨hk, hNS, hpD⟩ := hcut
        have hD0 : 0 < 2 * N - S := by omega
        have hmp : p ≤ S / (2 * N - S) := (Nat.le_div_iff_mul_le hD0).mpr hpD
        by_cases hqm : q ≤ S / (2 * N - S)
        · have hqD : q * (2 * N - S) ≤ S :=
            le_trans (Nat.mul_le_mul_right _ hqm) (Nat.div_mul_le_self _ _)
          have hys : 2 ≤ pp ys := by
            have h1 := tail_size ys (fun y hy => foldr_all ys (q + 2) hF' y hy)
            rw [hlen'] at h1
            have h2 : q + 2 ≤ (q + 2) ^ k := Nat.le_self_pow hk.ne' _
            omega
          exact cut_core hN hS ha hys hpr hpw hD hNS hqD
        · have hle : nextOdd (S / (2 * N - S)) ≤ q := by
            unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega
          exact ih _ ws ws' (by unfold nextOdd; omega) (by unfold nextOdd; omega) h ((q, a) :: ys) hU
            (by simp only [List.foldr_cons, F]; exact ⟨hle, h2q, hqp, hqodd, ha, hF'⟩) hlen hpr hpw hlt hW hD
      rw [if_neg hcut] at h
      by_cases hd : isComp p = true
      · rw [if_pos hd] at h
        rcases hcase with rfl | h2
        · exact isComp_spec hqp hd
        · exact ih (p + 2) ws ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr hpw
            hlt hW hD
      · rw [if_neg hd] at h
        cases hres : loopE g fs N S k p ivs 64 1 ivs ws with
        | none => rw [hres] at h; simp at h
        | some ws'' =>
          rw [hres] at h
          simp only at h
          rcases hcase with rfl | h2
          · exact loopE_sound hg hN hS hpos hp hp3 hv 64 1 ivs ws ws'' le_rfl (fun _ _ => by simpa using hv) hres a ys ha hF' hlen' hpr
              hpw hlt hW hD
          · exact ih (p + 2) ws'' ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr
              hpw hlt hW hD

/- Part 2c: the last prime in closed form (s169): prune, interval jumps and the exponent walk -/

private lemma stop_false {fs : List (ℕ × ℕ)} {N S U k p q a : ℕ} {ys : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hp3 : 3 ≤ p)
    (hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2) (hlen' : ys.length = k)
    (hU : U = 0 ∨ ∀ x ∈ ((q, a) :: ys).head?, x.1 < U)
    (hpr : ∀ x ∈ fs ++ (q, a) :: ys, x.1.Prime) (hpw : (fs ++ (q, a) :: ys).Pairwise (fun x y => x.1 < y.1))
    (hlt : pp (fs ++ (q, a) :: ys) < 10 ^ 21) (hW : (pp (fs ++ (q, a) :: ys)).Weird)
    (hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
      10 ^ 21 ≤ N * p ^ (k + 1)) : False := by
  have hpq : p ≤ q := (hall (q, a) (by simp)).1
  have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
  rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
  · rcases hU with h0 | hU
    · exact hU0 h0
    · have h4 := hU (q, a) (by simp)
      simp only at h4
      omega
  · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
    have hab := two_lt_sigma hnpos hW
    rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
    have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
    rw [List.length_cons, hlen'] at hr
    have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
    have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
        2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
      calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
          = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
        _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
        _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
        _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
        _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
    have h5 := Nat.le_of_mul_le_mul_right h4 hpow
    omega
  · have h1 := tail_size ((q, a) :: ys) hall
    rw [List.length_cons, hlen'] at h1
    have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
    omega

private lemma prune_ext {fs : List (ℕ × ℕ)} {N S start U k : ℕ} (hN : N = pp fs) (hS : S = ps fs)
    (hNS : 2 * N ≤ S) : Ext fs start U (k + 1) := by
  intro ys _ hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨_, h2q, _, _, ha, _⟩ := hF0
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  have hfpw : fs.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw).1
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hyspos : 0 < pp ys := pp_pos ys (fun x hx => (hpr x (by simp [hx])).pos)
  have hqa : q ≤ q ^ a := Nat.le_self_pow (by omega) q
  have hn : pp (fs ++ (q, a) :: ys) = N * (q ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
  have hm : 2 ≤ q ^ a * pp ys := by
    have : q ^ a ≤ q ^ a * pp ys := Nat.le_mul_of_pos_right _ hyspos
    omega
  have hmem : N ∈ (pp (fs ++ (q, a) :: ys)).properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    refine ⟨dvd_mul_right N _, ?_⟩
    have : N * 2 ≤ N * (q ^ a * pp ys) := Nat.mul_le_mul_left _ hm
    omega
  have hdef : ∑ d ∈ N.properDivisors, d < N := hD N hmem
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hfpr hfpw
  have hsplit : ∑ d ∈ N.divisors, d = (∑ d ∈ N.properDivisors, d) + N := by
    rw [← Nat.insert_self_properDivisors hNpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private def findLo : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | iv :: rest, x => if iv.1 ≤ x ∧ x ≤ iv.2 then some iv.1 else findLo rest x

private lemma findLo_spec : ∀ {ivs : List (ℕ × ℕ)} {x a : ℕ}, findLo ivs x = some a →
    ∃ b, (a, b) ∈ ivs ∧ a ≤ x ∧ x ≤ b
  | [], _, _, h => by simp [findLo] at h
  | iv :: rest, x, a, h => by
    simp only [findLo] at h
    split_ifs at h with h1
    · obtain rfl := Option.some_inj.mp h
      exact ⟨iv.2, by simp, h1.1, h1.2⟩
    · obtain ⟨b, hb, h2⟩ := findLo_spec h
      exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩

private def walk (q S : ℕ) (ivs : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, P, δ =>
    if 10 ^ 21 ≤ P * q then true
    else if q * δ ≤ S then covd ivs (S - q * δ)
    else walk q S ivs f (P * q) (q * δ - S)

private lemma lp_core {fs : List (ℕ × ℕ)} {N S q a : ℕ} {ivs : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hv : ValidIvs N.divisors ivs) (ha : 0 < a)
    (hpr : ∀ x ∈ fs ++ [(q, a)], x.1.Prime)
    (hpw : (fs ++ [(q, a)]).Pairwise (fun x y => x.1 < y.1))
    (hlt : pp (fs ++ [(q, a)]) < 10 ^ 21) (hW : (pp (fs ++ [(q, a)])).Weird)
    (hD : ∀ d ∈ (pp (fs ++ [(q, a)])).properDivisors, d.Deficient) :
    ∀ f P δ b, b < a → P = N * q ^ b → δ + S * sigmaPE q b = 2 * P →
      walk q S ivs f P δ = true → False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hq2 := hqp.two_le
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∀ c, ∑ d ∈ (N * q ^ c).divisors, d = S * sigmaPE q c := by
    intro c
    have h1 := sigma_pp (fs ++ [(q, c)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one] at h1
    exact h1
  have hn : pp (fs ++ [(q, a)]) = N * q ^ a := by rw [pp_append, pp_cons, pp_nil, ← hN, mul_one]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  rw [hn] at hlt hW hD
  have hnpos : 0 < N * q ^ a := Nat.mul_pos hNpos (pow_pos (by omega) a)
  have hab0 := two_lt_sigma hnpos hW
  have hab : 2 * (N * q ^ a) < S * sigmaPE q a := by rw [← hsig a]; exact hab0
  have hdef : ∀ c, c < a → S * sigmaPE q c < 2 * (N * q ^ c) := by
    intro c hc
    have hmem : N * q ^ c ∈ (N * q ^ a).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.mul_dvd_mul_left N (Nat.pow_dvd_pow q hc.le), ?_⟩
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq2 hc) hNpos
    have h1 : ∑ d ∈ (N * q ^ c).properDivisors, d < N * q ^ c := hD _ hmem
    have hcpos : 0 < N * q ^ c := Nat.mul_pos hNpos (pow_pos (by omega) c)
    have hsplit : ∑ d ∈ (N * q ^ c).divisors, d = (∑ d ∈ (N * q ^ c).properDivisors, d) + N * q ^ c := by
      rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig c] at hsplit
    omega
  have hcovF : ∀ x, (∃ T ⊆ N.divisors, ∑ d ∈ T, d = x) →
      S * sigmaPE q a = 2 * (N * q ^ a) + x → False := by
    intro x ⟨T, hT, hTs⟩ heq
    apply hW.2
    refine pseudoperfect_of_complement hnpos hab0 (T := T) ?_ ?_
    · intro d hd
      have hdN := Nat.mem_divisors.mp (hT hd)
      rw [Nat.mem_properDivisors]
      refine ⟨Dvd.dvd.mul_right hdN.1 _, ?_⟩
      have hle := Nat.le_of_dvd hNpos hdN.1
      have : N < N * q ^ a := lt_mul_of_one_lt_right hNpos (Nat.one_lt_pow ha.ne' (by omega))
      omega
    · rw [hsig a, hTs]; omega
  have hstep : ∀ P δ b, b < a → P = N * q ^ b → δ + S * sigmaPE q b = 2 * P → q * δ ≤ S →
      (∃ T ⊆ N.divisors, ∑ d ∈ T, d = S - q * δ) → False := by
    intro P δ b hb hP hδ hle hc
    have hs1 : S * sigmaPE q (b + 1) = q * (S * sigmaPE q b) + S := by rw [sigmaPE_succ_eq]; ring
    have hm : q * δ + q * (S * sigmaPE q b) = 2 * (P * q) := by rw [← mul_add, hδ]; ring
    have hEq : S * sigmaPE q (b + 1) = 2 * (P * q) + (S - q * δ) := by rw [hs1]; omega
    have hPq : P * q = N * q ^ (b + 1) := by rw [hP, pow_succ, mul_assoc]
    rw [hPq] at hEq
    rcases Nat.lt_or_ge (b + 1) a with hlt' | hge
    · have := hdef (b + 1) hlt'
      omega
    · have hb1 : b + 1 = a := by omega
      subst hb1
      exact hcovF _ hc hEq
  intro f
  induction f with
  | zero => intro P δ b _ _ _ h; simp [walk] at h
  | succ f ih =>
    intro P δ b hb hP hδ h
    simp only [walk] at h
    have hPq : P * q = N * q ^ (b + 1) := by rw [hP, pow_succ, mul_assoc]
    split_ifs at h with h1 h2
    · have : N * q ^ (b + 1) ≤ N * q ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)
      omega
    · exact hstep P δ b hb hP hδ h2 (covd_spec hv h)
    · have hs1 : S * sigmaPE q (b + 1) = q * (S * sigmaPE q b) + S := by rw [sigmaPE_succ_eq]; ring
      have hm : q * δ + q * (S * sigmaPE q b) = 2 * (P * q) := by rw [← mul_add, hδ]; ring
      have hb1 : b + 1 < a := by
        by_contra hc
        have hba : b + 1 = a := by omega
        subst hba
        rw [hs1] at hab
        rw [hPq] at hm
        omega
      refine ih (P * q) (q * δ - S) (b + 1) hb1 hPq ?_ h
      rw [hs1]; omega

/-- the r-range closed by a pair of intervals: N r is pseudoperfect when S - r (2N - S) = t1 + r t2 -/
private def pairHi (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : ℕ :=
  if iv2.1 ≤ iv2.2 ∧ iv1.1 + p ≤ iv1.2 + 1 ∧ p * (2 * N - S + iv2.1) + iv1.1 ≤ S ∧
      S ≤ iv1.2 + p * (2 * N - S + iv2.2) then
    min ((S - iv1.1) / (2 * N - S + iv2.1)) (iv1.2 + 1 - iv1.1)
  else 0

private def pairHiB (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : ℕ :=
  bif Nat.ble (iv1.1 + p) (iv1.2 + 1) && Nat.ble iv2.1 iv2.2 && Nat.ble (p * (2 * N - S + iv2.1) + iv1.1) S &&
      Nat.ble S (iv1.2 + p * (2 * N - S + iv2.2)) then
    (bif Nat.ble ((S - iv1.1) / (2 * N - S + iv2.1)) (iv1.2 + 1 - iv1.1) then (S - iv1.1) / (2 * N - S + iv2.1) else iv1.2 + 1 - iv1.1)
  else 0

private lemma pairHiB_eq (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : pairHiB N S p iv1 iv2 = pairHi N S p iv1 iv2 := by
  unfold pairHiB pairHi
  by_cases h1 : iv1.1 + p ≤ iv1.2 + 1 <;> by_cases h2 : iv2.1 ≤ iv2.2 <;>
    by_cases h3 : p * (2 * N - S + iv2.1) + iv1.1 ≤ S <;> by_cases h4 : S ≤ iv1.2 + p * (2 * N - S + iv2.2) <;>
    simp [h1, h2, h3, h4, Nat.ble_eq, Nat.min_def, Bool.cond_eq_ite]

private def maxOver (f : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => maxOver f xs (bif Nat.ble acc (f x) then f x else acc)

private lemma maxOver_spec (f : ℕ × ℕ → ℕ) :
    ∀ l acc, maxOver f l acc = acc ∨ ∃ x ∈ l, maxOver f l acc = f x
  | [], acc => Or.inl rfl
  | x :: xs, acc => by
    rcases maxOver_spec f xs (bif Nat.ble acc (f x) then f x else acc) with h | ⟨y, hy, h⟩
    · simp only [maxOver]
      rw [h]
      cases Nat.ble acc (f x)
      · left; rfl
      · right; exact ⟨x, by simp, rfl⟩
    · right
      exact ⟨y, List.mem_cons_of_mem _ hy, by simp only [maxOver]; exact h⟩

private def bestHi (N S p : ℕ) (ivs : List (ℕ × ℕ)) : ℕ :=
  maxOver (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0

private lemma bestHi_spec {N S p : ℕ} {ivs : List (ℕ × ℕ)} (h : 0 < bestHi N S p ivs) :
    ∃ iv1 ∈ ivs, ∃ iv2 ∈ ivs, pairHi N S p iv1 iv2 = bestHi N S p ivs := by
  unfold bestHi at h ⊢
  rcases maxOver_spec (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0 with h1 | ⟨iv1, h1m', h1⟩
  · rw [h1] at h; omega
  have h1m : iv1 ∈ ivs := (List.mem_filter.mp h1m').1
  have h1' : maxOver (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0 =
      maxOver (pairHiB N S p iv1) ivs 0 := h1
  rw [h1'] at h ⊢
  rcases maxOver_spec (pairHiB N S p iv1) ivs 0 with h2 | ⟨iv2, h2m, h2⟩
  · rw [h2] at h; omega
  exact ⟨iv1, h1m, iv2, h2m, by rw [h2, pairHiB_eq]⟩

private lemma pair_T {N q x : ℕ} {ivs : List (ℕ × ℕ)} {iv1 iv2 : ℕ × ℕ} (hv : ValidIvs N.divisors ivs)
    (h1 : iv1 ∈ ivs) (h2 : iv2 ∈ ivs) (hqP : q.Prime) (hndvd : ¬ q ∣ N) (hN0 : N ≠ 0)
    (hw : iv1.1 + q ≤ iv1.2 + 1) (hle : iv2.1 ≤ iv2.2) (hx1 : iv1.1 + q * iv2.1 ≤ x)
    (hx2 : x ≤ iv1.2 + q * iv2.2) : ∃ T ⊆ (N * q).divisors, ∑ d ∈ T, d = x := by
  have hne : N * q ≠ 0 := mul_ne_zero hN0 hqP.ne_zero
  refine validIvs_mink_one hqP.pos hw (hv iv1 h1) (hv iv2 h2) hle
    (Nat.divisors_subset_of_dvd hne (dvd_mul_right N q)) ?_ ?_ x hx1 hx2
  · intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    refine ⟨?_, hne⟩
    rw [mul_comm N q]
    exact Nat.mul_dvd_mul_left q hb.1
  · intro a ha b _ hab
    apply hndvd
    exact (Dvd.intro b hab.symm).trans (Nat.dvd_of_mem_divisors ha)

private lemma pair_close {fs : List (ℕ × ℕ)} {N S q a : ℕ} (hN : N = pp fs) (hS : S = ps fs) (ha : 0 < a)
    (hpr : ∀ x ∈ fs ++ [(q, a)], x.1.Prime)
    (hpw : (fs ++ [(q, a)]).Pairwise (fun x y => x.1 < y.1))
    (hW : (pp (fs ++ [(q, a)])).Weird)
    (hD : ∀ d ∈ (pp (fs ++ [(q, a)])).properDivisors, d.Deficient) (hNS : S < 2 * N)
    (hqD : q * (2 * N - S) ≤ S)
    (hT : ∃ T ⊆ (N * q).divisors, ∑ d ∈ T, d = S - q * (2 * N - S)) : False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∑ d ∈ (N * q).divisors, d = S * sigmaPE q 1 := by
    have h1 := sigma_pp (fs ++ [(q, 1)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one, pow_one] at h1
    exact h1
  have hs1 : sigmaPE q 1 = 1 + q := by simp [sigmaPE]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hq2 := hqp.two_le
  have hcpos : 0 < N * q := Nat.mul_pos hNpos (by omega)
  have e1 : S * (1 + q) = S + q * S := by ring
  have e2 : 2 * (N * q) = q * (2 * N - S) + q * S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNS.le]; ring
  have e3 : N * 2 ≤ N * q := Nat.mul_le_mul_left N hq2
  have hn : pp (fs ++ [(q, a)]) = N * q ^ a := by rw [pp_append, pp_cons, pp_nil, ← hN, mul_one]
  rw [hn] at hW hD
  rcases Nat.lt_or_ge 1 a with ha2 | ha1
  · have hmem : N * q ∈ (N * q ^ a).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.mul_dvd_mul_left N (dvd_pow_self q ha.ne'), ?_⟩
      apply Nat.mul_lt_mul_of_pos_left _ hNpos
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ a := Nat.pow_lt_pow_right hq2 ha2
    have hdef : ∑ d ∈ (N * q).properDivisors, d < N * q := hD _ hmem
    have hsplit : ∑ d ∈ (N * q).divisors, d = (∑ d ∈ (N * q).properDivisors, d) + N * q := by
      rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig, hs1] at hsplit
    omega
  · obtain rfl : a = 1 := by omega
    rw [pow_one] at hW hD
    obtain ⟨T, hT, hTs⟩ := hT
    have hab0 := two_lt_sigma hcpos hW
    apply hW.2
    refine pseudoperfect_of_complement hcpos hab0 (T := T) ?_ ?_
    · intro d hd
      have hdN := hT hd
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.dvd_of_mem_divisors hdN, ?_⟩
      have hle := Nat.le_of_dvd hcpos (Nat.dvd_of_mem_divisors hdN)
      rcases Nat.lt_or_ge d (N * q) with h5 | h5
      · exact h5
      · have h6 : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
        omega
    · rw [hsig, hs1, hTs]; omega

private def lpLoop (fs : List (ℕ × ℕ)) (N S U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨ 10 ^ 21 ≤ N * p ^ (0 + 1) then
      some ws
    else if p ≤ bestHi N S p ivs then lpLoop fs N S U ivs f (nextOdd (bestHi N S p ivs)) ws
    else match (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
      | some a => lpLoop fs N S U ivs f (nextOdd ((S - a) / (2 * N - S))) ws
      | none =>
        if walk p S ivs 64 N (2 * N - S) then lpLoop fs N S U ivs f (p + 2) ws
        else if isComp p then lpLoop fs N S U ivs f (p + 2) ws
        else match loopE leafG fs N S 0 p ivs 64 1 ivs ws with
          | none => none
          | some ws' => lpLoop fs N S U ivs f (p + 2) ws'

private lemma lpLoop_sound {fs : List (ℕ × ℕ)} {N S U : ℕ} {ivs : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hNS : S < 2 * N)
    (hv : ValidIvs N.divisors ivs) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → lpLoop fs N S U ivs f p ws = some ws' → Ext fs p U 1 := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [lpLoop] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = 0 := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    simp only [lpLoop] at h
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨
        10 ^ 21 ≤ N * p ^ (0 + 1)
    · exact stop_false hN hS hp3 hall hlen' hU hpr hpw hlt hW hstop
    rw [if_neg hstop] at h
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero hlen'
    try simp only at hpq h2q hqp hqodd ha
    have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    have hcore := lp_core hN hS hv ha hpr hpw hlt hW hD
    have hrec : ∀ p', p' % 2 = 1 → 3 ≤ p' → p' ≤ q → ∀ ws1 ws1',
        lpLoop fs N S U ivs f p' ws1 = some ws1' → False := by
      intro p' hp' hp3' hle ws1 ws1' h1
      exact ih p' ws1 ws1' hp' hp3' h1 [(q, a)] hU
        (by simp only [List.foldr_cons, List.foldr_nil, F]; exact ⟨hle, h2q, hqp, hqodd, ha, trivial⟩)
        hlen hpr hpw hlt hW hD
    have hD0 : 0 < 2 * N - S := by omega
    have hw0 : ∀ f', walk q S ivs f' N (2 * N - S) = true → False := fun f' hw =>
      hcore f' N (2 * N - S) 0 ha (by simp) (by simp only [sigmaPE]; omega) hw
    by_cases hbh : p ≤ bestHi N S p ivs
    · rw [if_pos hbh] at h
      obtain ⟨iv1, h1m, iv2, h2m, heq⟩ := bestHi_spec (N := N) (S := S) (p := p) (ivs := ivs) (by omega)
      by_cases hqh : q ≤ bestHi N S p ivs
      · rw [← heq] at hqh hbh
        unfold pairHi at hqh hbh
        split_ifs at hqh hbh with hc
        · obtain ⟨hle2, _, _, hhi⟩ := hc
          have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
          have hqP : q.Prime := hpr (q, a) (by simp)
          have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
          have hndvd : ¬ q ∣ N := by
            rw [hN]
            apply ndvd_pp hqP hfpr
            intro x hx
            exact (List.pairwise_append.mp hpw).2.2 x hx (q, a) (by simp)
          have hm1 : q ≤ (S - iv1.1) / (2 * N - S + iv2.1) := le_trans hqh (min_le_left _ _)
          have hm2 : q ≤ iv1.2 + 1 - iv1.1 := le_trans hqh (min_le_right _ _)
          have hA : q * (2 * N - S + iv2.1) ≤ S - iv1.1 := (Nat.le_div_iff_mul_le (by omega)).mp hm1
          have hB : p * (2 * N - S + iv2.2) ≤ q * (2 * N - S + iv2.2) := Nat.mul_le_mul_right _ hpq
          have hexp1 : q * (2 * N - S + iv2.1) = q * (2 * N - S) + q * iv2.1 := by ring
          have hexp2 : q * (2 * N - S + iv2.2) = q * (2 * N - S) + q * iv2.2 := by ring
          have hqD : q * (2 * N - S) ≤ S := by omega
          have hTx := pair_T (x := S - q * (2 * N - S)) hv h1m h2m hqP hndvd hNpos.ne' (by omega) hle2
            (by omega) (by omega)
          exact pair_close hN hS ha hpr hpw hW hD hNS hqD hTx
        · omega
      · exact hrec _ (by unfold nextOdd; omega) (by unfold nextOdd; omega)
          (by unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega) ws ws' h
    rw [if_neg hbh] at h
    cases hfl : (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
    | some a0 =>
      rw [hfl] at h
      simp only at h
      by_cases hpD : p * (2 * N - S) ≤ S
      swap
      · rw [if_neg hpD] at hfl; simp at hfl
      rw [if_pos hpD] at hfl
      obtain ⟨b0, hmem, h1, h2⟩ := findLo_spec hfl
      have hmp : p ≤ (S - a0) / (2 * N - S) := (Nat.le_div_iff_mul_le hD0).mpr (by omega)
      by_cases hqm : q ≤ (S - a0) / (2 * N - S)
      · have hqD : q * (2 * N - S) ≤ S - a0 :=
          le_trans (Nat.mul_le_mul_right _ hqm) (Nat.div_mul_le_self _ _)
        have hpq' : p * (2 * N - S) ≤ q * (2 * N - S) := Nat.mul_le_mul_right _ hpq
        have hcv : covd ivs (S - q * (2 * N - S)) = true := List.any_eq_true.mpr
          ⟨(a0, b0), hmem, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        apply hw0 1
        simp only [walk]
        split_ifs with h3 h4
        · rfl
        · exact hcv
        · omega
      · exact hrec _ (by unfold nextOdd; omega) (by unfold nextOdd; omega)
          (by unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega) ws ws' h
    | none =>
      rw [hfl] at h
      simp only at h
      by_cases hw : walk p S ivs 64 N (2 * N - S) = true
      · rw [if_pos hw] at h
        rcases hcase with rfl | h2
        · exact hw0 64 hw
        · exact hrec (p + 2) (by omega) (by omega) h2 ws ws' h
      · rw [if_neg hw] at h
        by_cases hd : isComp p = true
        · rw [if_pos hd] at h
          rcases hcase with rfl | h2
          · exact isComp_spec hqp hd
          · exact hrec (p + 2) (by omega) (by omega) h2 ws ws' h
        · rw [if_neg hd] at h
          cases hres : loopE leafG fs N S 0 p ivs 64 1 ivs ws with
          | none => rw [hres] at h; simp at h
          | some ws'' =>
            rw [hres] at h
            simp only at h
            rcases hcase with rfl | h2
            · exact loopE_sound leaf_sound hN hS hpos hp hp3 hv 64 1 ivs ws ws'' le_rfl (fun _ _ => by simpa using hv) hres a [] ha trivial
                rfl hpr hpw hlt hW hD
            · exact hrec (p + 2) (by omega) (by omega) h2 ws'' ws' h

private def go : ℕ → Fn
  | 0 => leafG
  | 1 => fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else lpLoop fs N S U ivs 100000 start ws
  | k + 2 => fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else loopP (go (k + 1)) fs N S (k + 1) U ivs 100000 start ws

private lemma go_sound : ∀ k, Sound (go k) k
  | 0 => leaf_sound
  | 1 => by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    simp only [go] at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact lpLoop_sound hN hS hpos (by omega) hv 100000 start ws ws' hodd h3 h
  | k + 2 => by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    simp only [go] at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact loopP_sound (go_sound (k + 1)) hN hS hpos hv 100000 start ws ws' hodd h3 h

private lemma run_sound {k : ℕ} {fs : List (ℕ × ℕ)} {N S start U : ℕ} {dl : List ℕ}
    {ws : List (List ℕ)} {ivs : List (ℕ × ℕ)} (h : (go k fs N S start U ivs ws).isSome = true)
    (hI : subsetSumIvs dl = ivs) (hdl : nodupBool dl = true) (hdv : dl.all (fun d => decide (N % d = 0)) = true)
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hodd : start % 2 = 1)
    (h3 : 3 ≤ start) (hN0 : 0 < N) : Ext fs start U k := by
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs N.divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs dl (nodup_of_nodupBool hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact go_sound k fs N S start U _ ws ws' h' hN hS hpos hodd h3 hv

theorem ext_split {fs : List (ℕ × ℕ)} {s m U k : ℕ} (h1 : Ext fs s m k) (h2 : Ext fs m U k) :
    Ext fs s U k := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨y, ys⟩
  · exact h1 [] (Or.inr (by simp)) hF hlen hpr hpw hlt hW hD
  · by_cases hy : y.1 < m
    · exact h1 (y :: ys) (Or.inr (by simpa using hy)) hF hlen hpr hpw hlt hW hD
    · refine h2 (y :: ys) hU ?_ hlen hpr hpw hlt hW hD
      simp only [List.foldr_cons, F] at hF ⊢
      exact ⟨by omega, hF.2⟩

theorem ext_peel {fs : List (ℕ × ℕ)} {s U k p E : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) (p + 2) 0 k)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * (p + 2) ^ k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    by_cases haE : a ≤ E
    · have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
      rw [e1] at hpr hpw hlt hW hD
      exact h3 a ha haE ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
    · have hall := foldr_all ys _ hF'
      have h5 := tail_size ys hall
      rw [hlen'] at h5
      have h6 : p ^ (E + 1) ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
      have h7 : pp fs * p ^ (E + 1) * (p + 2) ^ k ≤ pp fs * p ^ a * pp ys :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
      rw [pp_append, pp_cons] at hlt
      have h8 : pp fs * (p ^ a * pp ys) = pp fs * p ^ a * pp ys := by ring
      exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩

theorem ext_all_e {fs : List (ℕ × ℕ)} {p s U k E : ℕ} (hp : 0 < p)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * s ^ k)
    (h : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) s U k) :
    ∀ e, 0 < e → Ext (fs ++ [(p, e)]) s U k := by
  intro e he
  by_cases heE : e ≤ E
  · exact h e he heE
  intro ys hU hF hlen hpr hpw hlt hW hD
  have hall := foldr_all ys _ hF
  have h5 := tail_size ys hall
  rw [hlen] at h5
  have h6 : p ^ (E + 1) ≤ p ^ e := Nat.pow_le_pow_right hp (by omega)
  have h7 : pp fs * p ^ (E + 1) * s ^ k ≤ pp fs * p ^ e * pp ys :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
  rw [pp_append, pp_append, pp_cons, pp_nil] at hlt
  have h8 : pp fs * (p ^ e * 1) * pp ys = pp fs * p ^ e * pp ys := by ring
  exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)

theorem ext_peel' {fs : List (ℕ × ℕ)} {s U k p : ℕ} (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → Ext (fs ++ [(p, e)]) (p + 2) 0 k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
    rw [e1] at hpr hpw hlt hW hD
    exact h3 a ha ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩


/- Part 4 (worker s175): premise covers inside the search.
A cover pattern (slots, next, rem) is a premise of the link. When the search reaches a prefix that
matches the slots with rem primes left, the premise closes every case from next on, so the search
only runs below next. -/

def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

theorem ext_empty {fs : List (ℕ × ℕ)} {p k : ℕ} (hp : 0 < p) : Ext fs p p (k + 1) := by
  intro ys hU hF hlen _ _ _ _ _
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  simp only [List.foldr_cons, F] at hF
  obtain ⟨hpq, _⟩ := hF
  rcases hU with h | h
  · omega
  · have h2 := h (q, a) (by simp)
    simp only at h2
    omega

private def matchS : List (ℕ × ℕ × Bool) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | s :: ss, x :: xs => (Nat.beq s.1 x.1 && Nat.ble s.2.1 x.2 && (!s.2.2 || Nat.beq s.2.1 x.2)) && matchS ss xs
  | _, _ => false

private lemma matchS_spec : ∀ (ss : List (ℕ × ℕ × Bool)) (xs : List (ℕ × ℕ)), matchS ss xs = true →
    (∀ x ∈ xs, x.1.Prime) →
    List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) ss xs
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, h, _ => by simp [matchS] at h
  | _ :: _, [], h, _ => by simp [matchS] at h
  | s :: ss, x :: xs, h, hp => by
    simp only [matchS, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine List.Forall₂.cons ⟨hp x (by simp), h1, h2, fun hx => ?_⟩
      (matchS_spec ss xs h4 (fun y hy => hp y (by simp [hy])))
    rcases h3 with h3 | h3
    · rw [hx] at h3; cases h3
    · exact h3

private def covN (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) (fs : List (ℕ × ℕ)) (k : ℕ) : Option ℕ :=
  (pats.find? (fun P => Nat.beq P.2.2 k && matchS P.1 fs)).map (fun P => P.2.1)

private def PatsOK (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) : Prop :=
  ∀ P ∈ pats, Closes P.1 P.2.1 P.2.2 (10 ^ 21)

private lemma covN_ext {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} {fs : List (ℕ × ℕ)} {k nx : ℕ}
    (hP : PatsOK pats) (h : covN pats fs k = some nx) : Ext fs nx 0 k := by
  unfold covN at h
  rcases hf : pats.find? (fun P => Nat.beq P.2.2 k && matchS P.1 fs) with _ | P
  · rw [hf] at h; cases h
  rw [hf] at h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  have hmem := List.mem_of_find?_eq_some hf
  have hpr := List.find?_some hf
  simp only [Bool.and_eq_true, Nat.beq_eq] at hpr
  obtain ⟨hk, hm⟩ := hpr
  intro ys _ hF hlen hpr' hpw hlt hW hD
  exact hP P hmem fs ys ⟨matchS_spec P.1 fs hm (fun x hx => hpr' x (List.mem_append_left _ hx)), hF,
    hlen.trans hk.symm⟩ ⟨hpr', hpw⟩ hlt hW hD

private lemma foldr_mono : ∀ (ys : List (ℕ × ℕ)) {s t : ℕ}, s ≤ t →
    ys.foldr F (fun _ => True) t → ys.foldr F (fun _ => True) s
  | [], _, _, _, h => h
  | y :: ys, s, t, hst, h => by
    simp only [List.foldr_cons, F] at h ⊢
    exact ⟨le_trans hst h.1, h.2⟩

private lemma ext_up {fs : List (ℕ × ℕ)} {s t U k : ℕ} (h : Ext fs s 0 k) (hst : s ≤ t) : Ext fs t U k := by
  intro ys _ hF hlen hpr hpw hlt hW hD
  exact h ys (Or.inl rfl) (foldr_mono ys hst hF) hlen hpr hpw hlt hW hD

private def wrap (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) (k : ℕ) (g : Fn) : Fn :=
  fun fs N S start U ivs ws =>
    match covN pats fs k with
    | none => g fs N S start U ivs ws
    | some nx => if nx ≤ start then some ws else
        if U ≠ 0 ∧ U ≤ nx then g fs N S start U ivs ws else g fs N S start nx ivs ws

private lemma wrap_sound {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} {k : ℕ} {g : Fn}
    (hP : PatsOK pats) (hg : Sound g k) : Sound (wrap pats k g) k := by
  intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
  unfold wrap at h
  rcases hc : covN pats fs k with _ | nx
  · rw [hc] at h; exact hg _ _ _ _ _ _ _ _ h hN hS hpos hodd h3 hv
  · rw [hc] at h
    simp only at h
    have hcov := covN_ext hP hc
    by_cases h1 : nx ≤ start
    · exact ext_up hcov h1
    · rw [if_neg h1] at h
      by_cases h2 : U ≠ 0 ∧ U ≤ nx
      · rw [if_pos h2] at h; exact hg _ _ _ _ _ _ _ _ h hN hS hpos hodd h3 hv
      · rw [if_neg h2] at h
        exact ext_split (hg _ _ _ _ _ _ _ _ h hN hS hpos hodd h3 hv) (ext_up hcov le_rfl)

private def goW (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) : ℕ → Fn
  | 0 => wrap pats 0 leafG
  | 1 => wrap pats 1 (fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else lpLoop fs N S U ivs 100000 start ws)
  | k + 2 => wrap pats (k + 2) (fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else loopP (goW pats (k + 1)) fs N S (k + 1) U ivs 100000 start ws)

private lemma goW_sound {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) :
    ∀ k, Sound (goW pats k) k
  | 0 => wrap_sound hP leaf_sound
  | 1 => wrap_sound hP (by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    dsimp only at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact lpLoop_sound hN hS hpos (by omega) hv 100000 start ws ws' hodd h3 h)
  | k + 2 => wrap_sound hP (by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    dsimp only at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact loopP_sound (goW_sound hP (k + 1)) hN hS hpos hv 100000 start ws ws' hodd h3 h)

private lemma runW_sound {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) {k : ℕ}
    {fs : List (ℕ × ℕ)} {N S start U : ℕ} {dl : List ℕ}
    {ws : List (List ℕ)} {ivs : List (ℕ × ℕ)} (h : (goW pats k fs N S start U ivs ws).isSome = true)
    (hI : subsetSumIvs dl = ivs) (hdl : nodupBool dl = true) (hdv : dl.all (fun d => decide (N % d = 0)) = true)
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hodd : start % 2 = 1)
    (h3 : 3 ≤ start) (hN0 : 0 < N) : Ext fs start U k := by
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs N.divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs dl (nodup_of_nodupBool hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact goW_sound hP k fs N S start U _ ws ws' h' hN hS hpos hodd h3 hv

private def divL : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: t => (List.range (e + 1)).flatMap (fun a => (divL t).map (fun d => p ^ a * d))

private lemma pp_le_of {l1 l2 : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun x y : ℕ × ℕ => x.1 = y.1 ∧ x.2 ≤ y.2 ∧ 0 < x.1) l1 l2) : pp l1 ≤ pp l2 := by
  induction h with
  | nil => exact le_rfl
  | @cons x y t1 t2 hxy _ ih =>
    obtain ⟨h1, h2, h3⟩ := hxy
    rcases x with ⟨p, e⟩
    rcases y with ⟨q, f⟩
    simp only at h1 h2 h3
    subst h1
    rw [pp_cons, pp_cons]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right h3 h2) ih

private lemma ext_kill {l1 l2 : List (ℕ × ℕ)} {s U k : ℕ}
    (hle : List.Forall₂ (fun x y : ℕ × ℕ => x.1 = y.1 ∧ x.2 ≤ y.2 ∧ 0 < x.1) l1 l2)
    (hk : 10 ^ 21 ≤ pp l1 * s ^ k) : Ext l2 s U k := by
  intro ys _ hF hlen _ _ hlt _ _
  have h5 := tail_size ys (foldr_all ys _ hF)
  rw [hlen] at h5
  rw [pp_append] at hlt
  have := Nat.mul_le_mul (pp_le_of hle) h5
  omega

/- Cheaper root check: divisors built already sorted (descending) by merging, nodup read off strict order. -/
private def mergeF : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys => bif Nat.ble y x then x :: mergeF f xs (y :: ys) else y :: mergeF f (x :: xs) ys

private def powsMerge (p : ℕ) (acc : List ℕ) : ℕ → List ℕ
  | 0 => acc
  | e + 1 => mergeF (acc.length * (e + 2)) (acc.map (fun d => d * p ^ (e + 1))) (powsMerge p acc e)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ :=
  fs.foldr (fun pe acc => powsMerge pe.1 acc pe.2) [1]

private def sdec : List ℕ → Bool
  | x :: y :: t => Nat.blt y x && sdec (y :: t)
  | _ => true

private lemma sdec_pw : ∀ l : List ℕ, sdec l = true → l.Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: t, h => by
    simp only [sdec, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := sdec_pw (y :: t) h.2
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans ((List.pairwise_cons.mp ih).1 z hz) h.1

private lemma sdec_nodup {l : List ℕ} (h : sdec l = true) : l.Nodup :=
  (sdec_pw l h).imp (fun hab => ne_of_gt hab)

private def RootS (fs gs : List (ℕ × ℕ)) (ivs : List (ℕ × ℕ)) : Bool :=
  decide (subsetSumIvs (divsS gs) = ivs) && sdec (divsS gs) &&
    (divsS gs).all (fun d => decide (pp fs % d = 0)) && fs.all (fun x => decide (0 < x.2)) && decide (0 < pp fs)

private lemma runS {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) {k : ℕ}
    {fs gs : List (ℕ × ℕ)} {ivs : List (ℕ × ℕ)} {s u : ℕ} {ws : List (List ℕ)}
    (hR : RootS fs gs ivs = true) (h : (goW pats k fs (pp fs) (ps fs) s u ivs ws).isSome = true)
    (hodd : s % 2 = 1) (h3 : 3 ≤ s) : Ext fs s u k := by
  simp only [RootS, Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨hI, hdl⟩, hdv⟩, hpos⟩, hN0⟩ := hR
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs (pp fs).divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (sdec_nodup hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact goW_sound hP k fs (pp fs) (ps fs) s u _ ws ws' h' rfl rfl
    (fun x hx => by simpa using List.all_eq_true.mp hpos x hx) hodd h3 hv

private def PATS : List (List (ℕ × ℕ × Bool) × ℕ × ℕ) :=
  [([(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false)], 33, 4),
   ([(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false), (31, 1, false)], 43, 3)]

def IV (fs : List (ℕ × ℕ)) : List (ℕ × ℕ) := subsetSumIvs (divsS fs)
def GW (k : ℕ) (fs : List (ℕ × ℕ)) (s u : ℕ) (ivs : List (ℕ × ℕ)) (ws : List (List ℕ)) : Bool :=
  (goW PATS k fs (pp fs) (ps fs) s u ivs ws).isSome

private def Facts : Prop :=
  Closes [(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false)] 33 4 (10 ^ 21) ∧
  Closes [(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false), (31, 1, false)] 43 3 (10 ^ 21)

private lemma hPats (hf : Facts) : PatsOK PATS := by
  intro P hP
  simp only [PATS, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl
  · exact hf.1
  · exact hf.2

noncomputable def F_r0 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r0 : PLift (RootS F_r0 F_r0 (IV F_r0) = true) := ⟨by decide +kernel⟩
noncomputable def c_w0 : PLift (GW 3 F_r0 41 0 (IV F_r0) [] = true) := ⟨by decide +kernel⟩
private lemma n0 (hP : PatsOK PATS) : Ext F_r0 41 0 3 :=
  (runS hP V_r0.down c_w0.down (by decide) (by decide))

noncomputable def F_r1 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r1 : PLift (RootS F_r1 F_r1 (IV F_r1) = true) := ⟨by decide +kernel⟩
noncomputable def c_w1 : PLift (GW 3 F_r1 41 0 (IV F_r1) [[1066, 1192, 563, 533, 55, 28, 73, 0]] = true) := ⟨by decide +kernel⟩
private lemma n1 (hP : PatsOK PATS) : Ext F_r1 41 0 3 :=
  (runS hP V_r1.down c_w1.down (by decide) (by decide))

noncomputable def F_r2 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 3)]
noncomputable def V_r2 : PLift (RootS F_r2 F_r2 (IV F_r2) = true) := ⟨by decide +kernel⟩
noncomputable def c_w2 : PLift (GW 3 F_r2 41 0 (IV F_r2) [] = true) := ⟨by decide +kernel⟩
private lemma n2 (hP : PatsOK PATS) : Ext F_r2 41 0 3 :=
  (runS hP V_r2.down c_w2.down (by decide) (by decide))

noncomputable def F_r3 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 4)]
noncomputable def V_r3 : PLift (RootS F_r3 F_r3 (IV F_r3) = true) := ⟨by decide +kernel⟩
noncomputable def c_w3 : PLift (GW 3 F_r3 41 0 (IV F_r3) [] = true) := ⟨by decide +kernel⟩
private lemma n3 (hP : PatsOK PATS) : Ext F_r3 41 0 3 :=
  (runS hP V_r3.down c_w3.down (by decide) (by decide))

noncomputable def F_r4 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 5)]
noncomputable def V_r4 : PLift (RootS F_r4 F_r4 (IV F_r4) = true) := ⟨by decide +kernel⟩
noncomputable def c_w4 : PLift (GW 3 F_r4 41 0 (IV F_r4) [] = true) := ⟨by decide +kernel⟩
private lemma n4 (hP : PatsOK PATS) : Ext F_r4 41 0 3 :=
  (runS hP V_r4.down c_w4.down (by decide) (by decide))

noncomputable def F_r5 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 6)]
noncomputable def V_r5 : PLift (RootS F_r5 F_r5 (IV F_r5) = true) := ⟨by decide +kernel⟩
noncomputable def c_w5 : PLift (GW 3 F_r5 41 0 (IV F_r5) [] = true) := ⟨by decide +kernel⟩
private lemma n5 (hP : PatsOK PATS) : Ext F_r5 41 0 3 :=
  (runS hP V_r5.down c_w5.down (by decide) (by decide))

noncomputable def F_r6 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 7)]
noncomputable def V_r6 : PLift (RootS F_r6 F_r6 (IV F_r6) = true) := ⟨by decide +kernel⟩
noncomputable def c_w6 : PLift (GW 3 F_r6 41 0 (IV F_r6) [] = true) := ⟨by decide +kernel⟩
private lemma n6 (hP : PatsOK PATS) : Ext F_r6 41 0 3 :=
  (runS hP V_r6.down c_w6.down (by decide) (by decide))

noncomputable def F_r7 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r7 : PLift (RootS F_r7 F_r7 (IV F_r7) = true) := ⟨by decide +kernel⟩
noncomputable def c_w7 : PLift (GW 3 F_r7 41 0 (IV F_r7) [] = true) := ⟨by decide +kernel⟩
private lemma n7 (hP : PatsOK PATS) : Ext F_r7 41 0 3 :=
  (runS hP V_r7.down c_w7.down (by decide) (by decide))

noncomputable def F_r8 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 2)]
noncomputable def V_r8 : PLift (RootS F_r8 F_r8 (IV F_r8) = true) := ⟨by decide +kernel⟩
noncomputable def c_w8 : PLift (GW 3 F_r8 41 0 (IV F_r8) [] = true) := ⟨by decide +kernel⟩
private lemma n8 (hP : PatsOK PATS) : Ext F_r8 41 0 3 :=
  (runS hP V_r8.down c_w8.down (by decide) (by decide))

noncomputable def F_r9 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 3)]
noncomputable def V_r9 : PLift (RootS F_r9 F_r9 (IV F_r9) = true) := ⟨by decide +kernel⟩
noncomputable def c_w9 : PLift (GW 3 F_r9 41 0 (IV F_r9) [] = true) := ⟨by decide +kernel⟩
private lemma n9 (hP : PatsOK PATS) : Ext F_r9 41 0 3 :=
  (runS hP V_r9.down c_w9.down (by decide) (by decide))

noncomputable def F_r10 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 4)]
noncomputable def V_r10 : PLift (RootS F_r10 F_r10 (IV F_r10) = true) := ⟨by decide +kernel⟩
noncomputable def c_w10 : PLift (GW 3 F_r10 41 0 (IV F_r10) [] = true) := ⟨by decide +kernel⟩
private lemma n10 (hP : PatsOK PATS) : Ext F_r10 41 0 3 :=
  (runS hP V_r10.down c_w10.down (by decide) (by decide))

noncomputable def F_r11 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 5)]
noncomputable def V_r11 : PLift (RootS F_r11 F_r11 (IV F_r11) = true) := ⟨by decide +kernel⟩
noncomputable def c_w11 : PLift (GW 3 F_r11 41 0 (IV F_r11) [] = true) := ⟨by decide +kernel⟩
private lemma n11 (hP : PatsOK PATS) : Ext F_r11 41 0 3 :=
  (runS hP V_r11.down c_w11.down (by decide) (by decide))

noncomputable def F_r12 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 6)]
noncomputable def V_r12 : PLift (RootS F_r12 F_r12 (IV F_r12) = true) := ⟨by decide +kernel⟩
noncomputable def c_w12 : PLift (GW 3 F_r12 41 0 (IV F_r12) [] = true) := ⟨by decide +kernel⟩
private lemma n12 (hP : PatsOK PATS) : Ext F_r12 41 0 3 :=
  (runS hP V_r12.down c_w12.down (by decide) (by decide))

noncomputable def F_r13 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 1)]
noncomputable def V_r13 : PLift (RootS F_r13 F_r13 (IV F_r13) = true) := ⟨by decide +kernel⟩
noncomputable def c_w13 : PLift (GW 3 F_r13 41 0 (IV F_r13) [] = true) := ⟨by decide +kernel⟩
private lemma n13 (hP : PatsOK PATS) : Ext F_r13 41 0 3 :=
  (runS hP V_r13.down c_w13.down (by decide) (by decide))

noncomputable def F_r14 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 2)]
noncomputable def V_r14 : PLift (RootS F_r14 F_r14 (IV F_r14) = true) := ⟨by decide +kernel⟩
noncomputable def c_w14 : PLift (GW 3 F_r14 41 0 (IV F_r14) [] = true) := ⟨by decide +kernel⟩
private lemma n14 (hP : PatsOK PATS) : Ext F_r14 41 0 3 :=
  (runS hP V_r14.down c_w14.down (by decide) (by decide))

noncomputable def F_r15 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 3)]
noncomputable def V_r15 : PLift (RootS F_r15 F_r15 (IV F_r15) = true) := ⟨by decide +kernel⟩
noncomputable def c_w15 : PLift (GW 3 F_r15 41 0 (IV F_r15) [] = true) := ⟨by decide +kernel⟩
private lemma n15 (hP : PatsOK PATS) : Ext F_r15 41 0 3 :=
  (runS hP V_r15.down c_w15.down (by decide) (by decide))

noncomputable def F_r16 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 4)]
noncomputable def V_r16 : PLift (RootS F_r16 F_r16 (IV F_r16) = true) := ⟨by decide +kernel⟩
noncomputable def c_w16 : PLift (GW 3 F_r16 41 0 (IV F_r16) [] = true) := ⟨by decide +kernel⟩
private lemma n16 (hP : PatsOK PATS) : Ext F_r16 41 0 3 :=
  (runS hP V_r16.down c_w16.down (by decide) (by decide))

noncomputable def F_r17 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 5)]
noncomputable def V_r17 : PLift (RootS F_r17 F_r17 (IV F_r17) = true) := ⟨by decide +kernel⟩
noncomputable def c_w17 : PLift (GW 3 F_r17 41 0 (IV F_r17) [] = true) := ⟨by decide +kernel⟩
private lemma n17 (hP : PatsOK PATS) : Ext F_r17 41 0 3 :=
  (runS hP V_r17.down c_w17.down (by decide) (by decide))

noncomputable def F_r18 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 6)]
noncomputable def V_r18 : PLift (RootS F_r18 F_r18 (IV F_r18) = true) := ⟨by decide +kernel⟩
noncomputable def c_w18 : PLift (GW 3 F_r18 41 0 (IV F_r18) [] = true) := ⟨by decide +kernel⟩
private lemma n18 (hP : PatsOK PATS) : Ext F_r18 41 0 3 :=
  (runS hP V_r18.down c_w18.down (by decide) (by decide))

noncomputable def F_r19 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 4), (31, 1)]
noncomputable def V_r19 : PLift (RootS F_r19 F_r19 (IV F_r19) = true) := ⟨by decide +kernel⟩
noncomputable def c_w19 : PLift (GW 3 F_r19 41 0 (IV F_r19) [] = true) := ⟨by decide +kernel⟩
private lemma n19 (hP : PatsOK PATS) : Ext F_r19 41 0 3 :=
  (runS hP V_r19.down c_w19.down (by decide) (by decide))

noncomputable def F_r20 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 4), (31, 2)]
noncomputable def V_r20 : PLift (RootS F_r20 F_r20 (IV F_r20) = true) := ⟨by decide +kernel⟩
noncomputable def c_w20 : PLift (GW 3 F_r20 41 0 (IV F_r20) [] = true) := ⟨by decide +kernel⟩
private lemma n20 (hP : PatsOK PATS) : Ext F_r20 41 0 3 :=
  (runS hP V_r20.down c_w20.down (by decide) (by decide))

noncomputable def F_r21 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 4), (31, 3)]
noncomputable def V_r21 : PLift (RootS F_r21 F_r21 (IV F_r21) = true) := ⟨by decide +kernel⟩
noncomputable def c_w21 : PLift (GW 3 F_r21 41 0 (IV F_r21) [] = true) := ⟨by decide +kernel⟩
private lemma n21 (hP : PatsOK PATS) : Ext F_r21 41 0 3 :=
  (runS hP V_r21.down c_w21.down (by decide) (by decide))

noncomputable def F_r22 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 4), (31, 4)]
noncomputable def V_r22 : PLift (RootS F_r22 F_r22 (IV F_r22) = true) := ⟨by decide +kernel⟩
noncomputable def c_w22 : PLift (GW 3 F_r22 41 0 (IV F_r22) [] = true) := ⟨by decide +kernel⟩
private lemma n22 (hP : PatsOK PATS) : Ext F_r22 41 0 3 :=
  (runS hP V_r22.down c_w22.down (by decide) (by decide))

noncomputable def F_r23 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 4), (31, 5)]
noncomputable def V_r23 : PLift (RootS F_r23 F_r23 (IV F_r23) = true) := ⟨by decide +kernel⟩
noncomputable def c_w23 : PLift (GW 3 F_r23 41 0 (IV F_r23) [] = true) := ⟨by decide +kernel⟩
private lemma n23 (hP : PatsOK PATS) : Ext F_r23 41 0 3 :=
  (runS hP V_r23.down c_w23.down (by decide) (by decide))

noncomputable def F_r24 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 5), (31, 1)]
noncomputable def V_r24 : PLift (RootS F_r24 F_r24 (IV F_r24) = true) := ⟨by decide +kernel⟩
noncomputable def c_w24 : PLift (GW 3 F_r24 41 0 (IV F_r24) [] = true) := ⟨by decide +kernel⟩
private lemma n24 (hP : PatsOK PATS) : Ext F_r24 41 0 3 :=
  (runS hP V_r24.down c_w24.down (by decide) (by decide))

noncomputable def F_r25 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 5), (31, 2)]
noncomputable def V_r25 : PLift (RootS F_r25 F_r25 (IV F_r25) = true) := ⟨by decide +kernel⟩
noncomputable def c_w25 : PLift (GW 3 F_r25 41 0 (IV F_r25) [] = true) := ⟨by decide +kernel⟩
private lemma n25 (hP : PatsOK PATS) : Ext F_r25 41 0 3 :=
  (runS hP V_r25.down c_w25.down (by decide) (by decide))

noncomputable def F_r26 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 5), (31, 3)]
noncomputable def V_r26 : PLift (RootS F_r26 F_r26 (IV F_r26) = true) := ⟨by decide +kernel⟩
noncomputable def c_w26 : PLift (GW 3 F_r26 41 0 (IV F_r26) [] = true) := ⟨by decide +kernel⟩
private lemma n26 (hP : PatsOK PATS) : Ext F_r26 41 0 3 :=
  (runS hP V_r26.down c_w26.down (by decide) (by decide))

noncomputable def F_r27 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 5), (31, 4)]
noncomputable def V_r27 : PLift (RootS F_r27 F_r27 (IV F_r27) = true) := ⟨by decide +kernel⟩
noncomputable def c_w27 : PLift (GW 3 F_r27 41 0 (IV F_r27) [] = true) := ⟨by decide +kernel⟩
private lemma n27 (hP : PatsOK PATS) : Ext F_r27 41 0 3 :=
  (runS hP V_r27.down c_w27.down (by decide) (by decide))

noncomputable def F_r28 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 6), (31, 1)]
noncomputable def V_r28 : PLift (RootS F_r28 F_r28 (IV F_r28) = true) := ⟨by decide +kernel⟩
noncomputable def c_w28 : PLift (GW 3 F_r28 41 0 (IV F_r28) [] = true) := ⟨by decide +kernel⟩
private lemma n28 (hP : PatsOK PATS) : Ext F_r28 41 0 3 :=
  (runS hP V_r28.down c_w28.down (by decide) (by decide))

noncomputable def F_r29 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 6), (31, 2)]
noncomputable def V_r29 : PLift (RootS F_r29 F_r29 (IV F_r29) = true) := ⟨by decide +kernel⟩
noncomputable def c_w29 : PLift (GW 3 F_r29 41 0 (IV F_r29) [] = true) := ⟨by decide +kernel⟩
private lemma n29 (hP : PatsOK PATS) : Ext F_r29 41 0 3 :=
  (runS hP V_r29.down c_w29.down (by decide) (by decide))

noncomputable def F_r30 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 6), (31, 3)]
noncomputable def V_r30 : PLift (RootS F_r30 F_r30 (IV F_r30) = true) := ⟨by decide +kernel⟩
noncomputable def c_w30 : PLift (GW 3 F_r30 41 0 (IV F_r30) [] = true) := ⟨by decide +kernel⟩
private lemma n30 (hP : PatsOK PATS) : Ext F_r30 41 0 3 :=
  (runS hP V_r30.down c_w30.down (by decide) (by decide))

noncomputable def F_r31 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 7), (31, 1)]
noncomputable def V_r31 : PLift (RootS F_r31 F_r31 (IV F_r31) = true) := ⟨by decide +kernel⟩
noncomputable def c_w31 : PLift (GW 3 F_r31 41 0 (IV F_r31) [] = true) := ⟨by decide +kernel⟩
private lemma n31 (hP : PatsOK PATS) : Ext F_r31 41 0 3 :=
  (runS hP V_r31.down c_w31.down (by decide) (by decide))

noncomputable def F_r32 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 7), (31, 2)]
noncomputable def V_r32 : PLift (RootS F_r32 F_r32 (IV F_r32) = true) := ⟨by decide +kernel⟩
noncomputable def c_w32 : PLift (GW 3 F_r32 41 0 (IV F_r32) [] = true) := ⟨by decide +kernel⟩
private lemma n32 (hP : PatsOK PATS) : Ext F_r32 41 0 3 :=
  (runS hP V_r32.down c_w32.down (by decide) (by decide))

noncomputable def F_r33 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 1), (23, 8), (31, 1)]
noncomputable def V_r33 : PLift (RootS F_r33 F_r33 (IV F_r33) = true) := ⟨by decide +kernel⟩
noncomputable def c_w33 : PLift (GW 3 F_r33 41 0 (IV F_r33) [] = true) := ⟨by decide +kernel⟩
private lemma n33 (hP : PatsOK PATS) : Ext F_r33 41 0 3 :=
  (runS hP V_r33.down c_w33.down (by decide) (by decide))

noncomputable def F_r34 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r34 : PLift (RootS F_r34 F_r34 (IV F_r34) = true) := ⟨by decide +kernel⟩
noncomputable def c_w34 : PLift (GW 3 F_r34 41 0 (IV F_r34) [] = true) := ⟨by decide +kernel⟩
private lemma n34 (hP : PatsOK PATS) : Ext F_r34 41 0 3 :=
  (runS hP V_r34.down c_w34.down (by decide) (by decide))

noncomputable def F_r35 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 2)]
noncomputable def V_r35 : PLift (RootS F_r35 F_r35 (IV F_r35) = true) := ⟨by decide +kernel⟩
noncomputable def c_w35 : PLift (GW 3 F_r35 41 0 (IV F_r35) [] = true) := ⟨by decide +kernel⟩
private lemma n35 (hP : PatsOK PATS) : Ext F_r35 41 0 3 :=
  (runS hP V_r35.down c_w35.down (by decide) (by decide))

noncomputable def F_r36 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 3)]
noncomputable def V_r36 : PLift (RootS F_r36 F_r36 (IV F_r36) = true) := ⟨by decide +kernel⟩
noncomputable def c_w36 : PLift (GW 3 F_r36 41 0 (IV F_r36) [] = true) := ⟨by decide +kernel⟩
private lemma n36 (hP : PatsOK PATS) : Ext F_r36 41 0 3 :=
  (runS hP V_r36.down c_w36.down (by decide) (by decide))

noncomputable def F_r37 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 4)]
noncomputable def V_r37 : PLift (RootS F_r37 F_r37 (IV F_r37) = true) := ⟨by decide +kernel⟩
noncomputable def c_w37 : PLift (GW 3 F_r37 41 0 (IV F_r37) [] = true) := ⟨by decide +kernel⟩
private lemma n37 (hP : PatsOK PATS) : Ext F_r37 41 0 3 :=
  (runS hP V_r37.down c_w37.down (by decide) (by decide))

noncomputable def F_r38 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 5)]
noncomputable def V_r38 : PLift (RootS F_r38 F_r38 (IV F_r38) = true) := ⟨by decide +kernel⟩
noncomputable def c_w38 : PLift (GW 3 F_r38 41 0 (IV F_r38) [] = true) := ⟨by decide +kernel⟩
private lemma n38 (hP : PatsOK PATS) : Ext F_r38 41 0 3 :=
  (runS hP V_r38.down c_w38.down (by decide) (by decide))

noncomputable def F_r39 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 6)]
noncomputable def V_r39 : PLift (RootS F_r39 F_r39 (IV F_r39) = true) := ⟨by decide +kernel⟩
noncomputable def c_w39 : PLift (GW 3 F_r39 41 0 (IV F_r39) [] = true) := ⟨by decide +kernel⟩
private lemma n39 (hP : PatsOK PATS) : Ext F_r39 41 0 3 :=
  (runS hP V_r39.down c_w39.down (by decide) (by decide))

noncomputable def F_r40 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 7)]
noncomputable def V_r40 : PLift (RootS F_r40 F_r40 (IV F_r40) = true) := ⟨by decide +kernel⟩
noncomputable def c_w40 : PLift (GW 3 F_r40 41 0 (IV F_r40) [] = true) := ⟨by decide +kernel⟩
private lemma n40 (hP : PatsOK PATS) : Ext F_r40 41 0 3 :=
  (runS hP V_r40.down c_w40.down (by decide) (by decide))

noncomputable def F_r41 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 1)]
noncomputable def V_r41 : PLift (RootS F_r41 F_r41 (IV F_r41) = true) := ⟨by decide +kernel⟩
noncomputable def c_w41 : PLift (GW 3 F_r41 41 0 (IV F_r41) [] = true) := ⟨by decide +kernel⟩
private lemma n41 (hP : PatsOK PATS) : Ext F_r41 41 0 3 :=
  (runS hP V_r41.down c_w41.down (by decide) (by decide))

noncomputable def F_r42 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 2)]
noncomputable def V_r42 : PLift (RootS F_r42 F_r42 (IV F_r42) = true) := ⟨by decide +kernel⟩
noncomputable def c_w42 : PLift (GW 3 F_r42 41 0 (IV F_r42) [] = true) := ⟨by decide +kernel⟩
private lemma n42 (hP : PatsOK PATS) : Ext F_r42 41 0 3 :=
  (runS hP V_r42.down c_w42.down (by decide) (by decide))

noncomputable def F_r43 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 3)]
noncomputable def V_r43 : PLift (RootS F_r43 F_r43 (IV F_r43) = true) := ⟨by decide +kernel⟩
noncomputable def c_w43 : PLift (GW 3 F_r43 41 0 (IV F_r43) [] = true) := ⟨by decide +kernel⟩
private lemma n43 (hP : PatsOK PATS) : Ext F_r43 41 0 3 :=
  (runS hP V_r43.down c_w43.down (by decide) (by decide))

noncomputable def F_r44 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 4)]
noncomputable def V_r44 : PLift (RootS F_r44 F_r44 (IV F_r44) = true) := ⟨by decide +kernel⟩
noncomputable def c_w44 : PLift (GW 3 F_r44 41 0 (IV F_r44) [] = true) := ⟨by decide +kernel⟩
private lemma n44 (hP : PatsOK PATS) : Ext F_r44 41 0 3 :=
  (runS hP V_r44.down c_w44.down (by decide) (by decide))

noncomputable def F_r45 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 5)]
noncomputable def V_r45 : PLift (RootS F_r45 F_r45 (IV F_r45) = true) := ⟨by decide +kernel⟩
noncomputable def c_w45 : PLift (GW 3 F_r45 41 0 (IV F_r45) [] = true) := ⟨by decide +kernel⟩
private lemma n45 (hP : PatsOK PATS) : Ext F_r45 41 0 3 :=
  (runS hP V_r45.down c_w45.down (by decide) (by decide))

noncomputable def F_r46 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 6)]
noncomputable def V_r46 : PLift (RootS F_r46 F_r46 (IV F_r46) = true) := ⟨by decide +kernel⟩
noncomputable def c_w46 : PLift (GW 3 F_r46 41 0 (IV F_r46) [] = true) := ⟨by decide +kernel⟩
private lemma n46 (hP : PatsOK PATS) : Ext F_r46 41 0 3 :=
  (runS hP V_r46.down c_w46.down (by decide) (by decide))

noncomputable def F_r47 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 3), (31, 1)]
noncomputable def V_r47 : PLift (RootS F_r47 F_r47 (IV F_r47) = true) := ⟨by decide +kernel⟩
noncomputable def c_w47 : PLift (GW 3 F_r47 41 0 (IV F_r47) [] = true) := ⟨by decide +kernel⟩
private lemma n47 (hP : PatsOK PATS) : Ext F_r47 41 0 3 :=
  (runS hP V_r47.down c_w47.down (by decide) (by decide))

noncomputable def F_r48 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 3), (31, 2)]
noncomputable def V_r48 : PLift (RootS F_r48 F_r48 (IV F_r48) = true) := ⟨by decide +kernel⟩
noncomputable def c_w48 : PLift (GW 3 F_r48 41 0 (IV F_r48) [] = true) := ⟨by decide +kernel⟩
private lemma n48 (hP : PatsOK PATS) : Ext F_r48 41 0 3 :=
  (runS hP V_r48.down c_w48.down (by decide) (by decide))

noncomputable def F_r49 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 3), (31, 3)]
noncomputable def V_r49 : PLift (RootS F_r49 F_r49 (IV F_r49) = true) := ⟨by decide +kernel⟩
noncomputable def c_w49 : PLift (GW 3 F_r49 41 0 (IV F_r49) [] = true) := ⟨by decide +kernel⟩
private lemma n49 (hP : PatsOK PATS) : Ext F_r49 41 0 3 :=
  (runS hP V_r49.down c_w49.down (by decide) (by decide))

noncomputable def F_r50 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 3), (31, 4)]
noncomputable def V_r50 : PLift (RootS F_r50 F_r50 (IV F_r50) = true) := ⟨by decide +kernel⟩
noncomputable def c_w50 : PLift (GW 3 F_r50 41 0 (IV F_r50) [] = true) := ⟨by decide +kernel⟩
private lemma n50 (hP : PatsOK PATS) : Ext F_r50 41 0 3 :=
  (runS hP V_r50.down c_w50.down (by decide) (by decide))

noncomputable def F_r51 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 3), (31, 5)]
noncomputable def V_r51 : PLift (RootS F_r51 F_r51 (IV F_r51) = true) := ⟨by decide +kernel⟩
noncomputable def c_w51 : PLift (GW 3 F_r51 41 0 (IV F_r51) [] = true) := ⟨by decide +kernel⟩
private lemma n51 (hP : PatsOK PATS) : Ext F_r51 41 0 3 :=
  (runS hP V_r51.down c_w51.down (by decide) (by decide))

noncomputable def F_r52 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 4), (31, 1)]
noncomputable def V_r52 : PLift (RootS F_r52 F_r52 (IV F_r52) = true) := ⟨by decide +kernel⟩
noncomputable def c_w52 : PLift (GW 3 F_r52 41 0 (IV F_r52) [] = true) := ⟨by decide +kernel⟩
private lemma n52 (hP : PatsOK PATS) : Ext F_r52 41 0 3 :=
  (runS hP V_r52.down c_w52.down (by decide) (by decide))

noncomputable def F_r53 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 4), (31, 2)]
noncomputable def V_r53 : PLift (RootS F_r53 F_r53 (IV F_r53) = true) := ⟨by decide +kernel⟩
noncomputable def c_w53 : PLift (GW 3 F_r53 41 0 (IV F_r53) [] = true) := ⟨by decide +kernel⟩
private lemma n53 (hP : PatsOK PATS) : Ext F_r53 41 0 3 :=
  (runS hP V_r53.down c_w53.down (by decide) (by decide))

noncomputable def F_r54 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 4), (31, 3)]
noncomputable def V_r54 : PLift (RootS F_r54 F_r54 (IV F_r54) = true) := ⟨by decide +kernel⟩
noncomputable def c_w54 : PLift (GW 3 F_r54 41 0 (IV F_r54) [] = true) := ⟨by decide +kernel⟩
private lemma n54 (hP : PatsOK PATS) : Ext F_r54 41 0 3 :=
  (runS hP V_r54.down c_w54.down (by decide) (by decide))

noncomputable def F_r55 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 4), (31, 4)]
noncomputable def G_r55 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 3), (31, 4)]
noncomputable def V_r55 : PLift (RootS F_r55 G_r55 (IV G_r55) = true) := ⟨by decide +kernel⟩
noncomputable def c_w55 : PLift (GW 3 F_r55 41 0 (IV G_r55) [] = true) := ⟨by decide +kernel⟩
private lemma n55 (hP : PatsOK PATS) : Ext F_r55 41 0 3 :=
  (runS hP V_r55.down c_w55.down (by decide) (by decide))

noncomputable def F_r56 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 5), (31, 1)]
noncomputable def V_r56 : PLift (RootS F_r56 F_r56 (IV F_r56) = true) := ⟨by decide +kernel⟩
noncomputable def c_w56 : PLift (GW 3 F_r56 41 0 (IV F_r56) [] = true) := ⟨by decide +kernel⟩
private lemma n56 (hP : PatsOK PATS) : Ext F_r56 41 0 3 :=
  (runS hP V_r56.down c_w56.down (by decide) (by decide))

noncomputable def F_r57 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 5), (31, 2)]
noncomputable def V_r57 : PLift (RootS F_r57 F_r57 (IV F_r57) = true) := ⟨by decide +kernel⟩
noncomputable def c_w57 : PLift (GW 3 F_r57 41 0 (IV F_r57) [] = true) := ⟨by decide +kernel⟩
private lemma n57 (hP : PatsOK PATS) : Ext F_r57 41 0 3 :=
  (runS hP V_r57.down c_w57.down (by decide) (by decide))

noncomputable def F_r58 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 5), (31, 3)]
noncomputable def V_r58 : PLift (RootS F_r58 F_r58 (IV F_r58) = true) := ⟨by decide +kernel⟩
noncomputable def c_w58 : PLift (GW 3 F_r58 41 0 (IV F_r58) [] = true) := ⟨by decide +kernel⟩
private lemma n58 (hP : PatsOK PATS) : Ext F_r58 41 0 3 :=
  (runS hP V_r58.down c_w58.down (by decide) (by decide))

noncomputable def F_r59 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 6), (31, 1)]
noncomputable def V_r59 : PLift (RootS F_r59 F_r59 (IV F_r59) = true) := ⟨by decide +kernel⟩
noncomputable def c_w59 : PLift (GW 3 F_r59 41 0 (IV F_r59) [] = true) := ⟨by decide +kernel⟩
private lemma n59 (hP : PatsOK PATS) : Ext F_r59 41 0 3 :=
  (runS hP V_r59.down c_w59.down (by decide) (by decide))

noncomputable def F_r60 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 6), (31, 2)]
noncomputable def V_r60 : PLift (RootS F_r60 F_r60 (IV F_r60) = true) := ⟨by decide +kernel⟩
noncomputable def c_w60 : PLift (GW 3 F_r60 41 0 (IV F_r60) [] = true) := ⟨by decide +kernel⟩
private lemma n60 (hP : PatsOK PATS) : Ext F_r60 41 0 3 :=
  (runS hP V_r60.down c_w60.down (by decide) (by decide))

noncomputable def F_r61 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 2), (23, 7), (31, 1)]
noncomputable def V_r61 : PLift (RootS F_r61 F_r61 (IV F_r61) = true) := ⟨by decide +kernel⟩
noncomputable def c_w61 : PLift (GW 3 F_r61 41 0 (IV F_r61) [] = true) := ⟨by decide +kernel⟩
private lemma n61 (hP : PatsOK PATS) : Ext F_r61 41 0 3 :=
  (runS hP V_r61.down c_w61.down (by decide) (by decide))

noncomputable def F_r62 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 1)]
noncomputable def V_r62 : PLift (RootS F_r62 F_r62 (IV F_r62) = true) := ⟨by decide +kernel⟩
noncomputable def c_w62 : PLift (GW 3 F_r62 41 0 (IV F_r62) [] = true) := ⟨by decide +kernel⟩
private lemma n62 (hP : PatsOK PATS) : Ext F_r62 41 0 3 :=
  (runS hP V_r62.down c_w62.down (by decide) (by decide))

noncomputable def F_r63 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 2)]
noncomputable def V_r63 : PLift (RootS F_r63 F_r63 (IV F_r63) = true) := ⟨by decide +kernel⟩
noncomputable def c_w63 : PLift (GW 3 F_r63 41 0 (IV F_r63) [[3693, 3569, 2548, 3228, 2653, 86, 290, 434, 144, 0]] = true) := ⟨by decide +kernel⟩
private lemma n63 (hP : PatsOK PATS) : Ext F_r63 41 0 3 :=
  (runS hP V_r63.down c_w63.down (by decide) (by decide))

noncomputable def F_r64 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 3)]
noncomputable def V_r64 : PLift (RootS F_r64 F_r64 (IV F_r64) = true) := ⟨by decide +kernel⟩
noncomputable def c_w64 : PLift (GW 3 F_r64 41 0 (IV F_r64) [] = true) := ⟨by decide +kernel⟩
private lemma n64 (hP : PatsOK PATS) : Ext F_r64 41 0 3 :=
  (runS hP V_r64.down c_w64.down (by decide) (by decide))

noncomputable def F_r65 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 4)]
noncomputable def V_r65 : PLift (RootS F_r65 F_r65 (IV F_r65) = true) := ⟨by decide +kernel⟩
noncomputable def c_w65 : PLift (GW 3 F_r65 41 0 (IV F_r65) [] = true) := ⟨by decide +kernel⟩
private lemma n65 (hP : PatsOK PATS) : Ext F_r65 41 0 3 :=
  (runS hP V_r65.down c_w65.down (by decide) (by decide))

noncomputable def F_r66 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 5)]
noncomputable def V_r66 : PLift (RootS F_r66 F_r66 (IV F_r66) = true) := ⟨by decide +kernel⟩
noncomputable def c_w66 : PLift (GW 3 F_r66 41 0 (IV F_r66) [] = true) := ⟨by decide +kernel⟩
private lemma n66 (hP : PatsOK PATS) : Ext F_r66 41 0 3 :=
  (runS hP V_r66.down c_w66.down (by decide) (by decide))

noncomputable def F_r67 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 6)]
noncomputable def V_r67 : PLift (RootS F_r67 F_r67 (IV F_r67) = true) := ⟨by decide +kernel⟩
noncomputable def c_w67 : PLift (GW 3 F_r67 41 0 (IV F_r67) [] = true) := ⟨by decide +kernel⟩
private lemma n67 (hP : PatsOK PATS) : Ext F_r67 41 0 3 :=
  (runS hP V_r67.down c_w67.down (by decide) (by decide))

noncomputable def F_r68 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 1)]
noncomputable def V_r68 : PLift (RootS F_r68 F_r68 (IV F_r68) = true) := ⟨by decide +kernel⟩
noncomputable def c_w68 : PLift (GW 3 F_r68 41 0 (IV F_r68) [] = true) := ⟨by decide +kernel⟩
private lemma n68 (hP : PatsOK PATS) : Ext F_r68 41 0 3 :=
  (runS hP V_r68.down c_w68.down (by decide) (by decide))

noncomputable def F_r69 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r69 : PLift (RootS F_r69 F_r69 (IV F_r69) = true) := ⟨by decide +kernel⟩
noncomputable def c_w69 : PLift (GW 3 F_r69 41 0 (IV F_r69) [] = true) := ⟨by decide +kernel⟩
private lemma n69 (hP : PatsOK PATS) : Ext F_r69 41 0 3 :=
  (runS hP V_r69.down c_w69.down (by decide) (by decide))

noncomputable def F_r70 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 3)]
noncomputable def V_r70 : PLift (RootS F_r70 F_r70 (IV F_r70) = true) := ⟨by decide +kernel⟩
noncomputable def c_w70 : PLift (GW 3 F_r70 41 0 (IV F_r70) [] = true) := ⟨by decide +kernel⟩
private lemma n70 (hP : PatsOK PATS) : Ext F_r70 41 0 3 :=
  (runS hP V_r70.down c_w70.down (by decide) (by decide))

noncomputable def F_r71 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 4)]
noncomputable def V_r71 : PLift (RootS F_r71 F_r71 (IV F_r71) = true) := ⟨by decide +kernel⟩
noncomputable def c_w71 : PLift (GW 3 F_r71 41 0 (IV F_r71) [] = true) := ⟨by decide +kernel⟩
private lemma n71 (hP : PatsOK PATS) : Ext F_r71 41 0 3 :=
  (runS hP V_r71.down c_w71.down (by decide) (by decide))

noncomputable def F_r72 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 5)]
noncomputable def V_r72 : PLift (RootS F_r72 F_r72 (IV F_r72) = true) := ⟨by decide +kernel⟩
noncomputable def c_w72 : PLift (GW 3 F_r72 41 0 (IV F_r72) [] = true) := ⟨by decide +kernel⟩
private lemma n72 (hP : PatsOK PATS) : Ext F_r72 41 0 3 :=
  (runS hP V_r72.down c_w72.down (by decide) (by decide))

noncomputable def F_r73 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 3), (31, 1)]
noncomputable def V_r73 : PLift (RootS F_r73 F_r73 (IV F_r73) = true) := ⟨by decide +kernel⟩
noncomputable def c_w73 : PLift (GW 3 F_r73 41 0 (IV F_r73) [] = true) := ⟨by decide +kernel⟩
private lemma n73 (hP : PatsOK PATS) : Ext F_r73 41 0 3 :=
  (runS hP V_r73.down c_w73.down (by decide) (by decide))

noncomputable def F_r74 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r74 : PLift (RootS F_r74 F_r74 (IV F_r74) = true) := ⟨by decide +kernel⟩
noncomputable def c_w74 : PLift (GW 3 F_r74 41 0 (IV F_r74) [] = true) := ⟨by decide +kernel⟩
private lemma n74 (hP : PatsOK PATS) : Ext F_r74 41 0 3 :=
  (runS hP V_r74.down c_w74.down (by decide) (by decide))

noncomputable def F_r75 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 3), (31, 3)]
noncomputable def V_r75 : PLift (RootS F_r75 F_r75 (IV F_r75) = true) := ⟨by decide +kernel⟩
noncomputable def c_w75 : PLift (GW 3 F_r75 41 0 (IV F_r75) [] = true) := ⟨by decide +kernel⟩
private lemma n75 (hP : PatsOK PATS) : Ext F_r75 41 0 3 :=
  (runS hP V_r75.down c_w75.down (by decide) (by decide))

noncomputable def F_r76 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 3), (31, 4)]
noncomputable def G_r76 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 4)]
noncomputable def V_r76 : PLift (RootS F_r76 G_r76 (IV G_r76) = true) := ⟨by decide +kernel⟩
noncomputable def c_w76 : PLift (GW 3 F_r76 41 0 (IV G_r76) [] = true) := ⟨by decide +kernel⟩
private lemma n76 (hP : PatsOK PATS) : Ext F_r76 41 0 3 :=
  (runS hP V_r76.down c_w76.down (by decide) (by decide))

noncomputable def F_r77 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 4), (31, 1)]
noncomputable def V_r77 : PLift (RootS F_r77 F_r77 (IV F_r77) = true) := ⟨by decide +kernel⟩
noncomputable def c_w77 : PLift (GW 3 F_r77 41 0 (IV F_r77) [] = true) := ⟨by decide +kernel⟩
private lemma n77 (hP : PatsOK PATS) : Ext F_r77 41 0 3 :=
  (runS hP V_r77.down c_w77.down (by decide) (by decide))

noncomputable def F_r78 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 4), (31, 2)]
noncomputable def V_r78 : PLift (RootS F_r78 F_r78 (IV F_r78) = true) := ⟨by decide +kernel⟩
noncomputable def c_w78 : PLift (GW 3 F_r78 41 0 (IV F_r78) [] = true) := ⟨by decide +kernel⟩
private lemma n78 (hP : PatsOK PATS) : Ext F_r78 41 0 3 :=
  (runS hP V_r78.down c_w78.down (by decide) (by decide))

noncomputable def F_r79 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 4), (31, 3)]
noncomputable def G_r79 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 3), (31, 3)]
noncomputable def V_r79 : PLift (RootS F_r79 G_r79 (IV G_r79) = true) := ⟨by decide +kernel⟩
noncomputable def c_w79 : PLift (GW 3 F_r79 41 0 (IV G_r79) [] = true) := ⟨by decide +kernel⟩
private lemma n79 (hP : PatsOK PATS) : Ext F_r79 41 0 3 :=
  (runS hP V_r79.down c_w79.down (by decide) (by decide))

noncomputable def F_r80 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 5), (31, 1)]
noncomputable def V_r80 : PLift (RootS F_r80 F_r80 (IV F_r80) = true) := ⟨by decide +kernel⟩
noncomputable def c_w80 : PLift (GW 3 F_r80 41 0 (IV F_r80) [] = true) := ⟨by decide +kernel⟩
private lemma n80 (hP : PatsOK PATS) : Ext F_r80 41 0 3 :=
  (runS hP V_r80.down c_w80.down (by decide) (by decide))

noncomputable def F_r81 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 5), (31, 2)]
noncomputable def V_r81 : PLift (RootS F_r81 F_r81 (IV F_r81) = true) := ⟨by decide +kernel⟩
noncomputable def c_w81 : PLift (GW 3 F_r81 41 0 (IV F_r81) [] = true) := ⟨by decide +kernel⟩
private lemma n81 (hP : PatsOK PATS) : Ext F_r81 41 0 3 :=
  (runS hP V_r81.down c_w81.down (by decide) (by decide))

noncomputable def F_r82 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 6), (31, 1)]
noncomputable def V_r82 : PLift (RootS F_r82 F_r82 (IV F_r82) = true) := ⟨by decide +kernel⟩
noncomputable def c_w82 : PLift (GW 3 F_r82 41 0 (IV F_r82) [] = true) := ⟨by decide +kernel⟩
private lemma n82 (hP : PatsOK PATS) : Ext F_r82 41 0 3 :=
  (runS hP V_r82.down c_w82.down (by decide) (by decide))

noncomputable def F_r83 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 1), (31, 1)]
noncomputable def V_r83 : PLift (RootS F_r83 F_r83 (IV F_r83) = true) := ⟨by decide +kernel⟩
noncomputable def c_w83 : PLift (GW 3 F_r83 41 0 (IV F_r83) [] = true) := ⟨by decide +kernel⟩
private lemma n83 (hP : PatsOK PATS) : Ext F_r83 41 0 3 :=
  (runS hP V_r83.down c_w83.down (by decide) (by decide))

noncomputable def F_r84 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 1), (31, 2)]
noncomputable def V_r84 : PLift (RootS F_r84 F_r84 (IV F_r84) = true) := ⟨by decide +kernel⟩
noncomputable def c_w84 : PLift (GW 3 F_r84 41 0 (IV F_r84) [] = true) := ⟨by decide +kernel⟩
private lemma n84 (hP : PatsOK PATS) : Ext F_r84 41 0 3 :=
  (runS hP V_r84.down c_w84.down (by decide) (by decide))

noncomputable def F_r85 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 1), (31, 3)]
noncomputable def V_r85 : PLift (RootS F_r85 F_r85 (IV F_r85) = true) := ⟨by decide +kernel⟩
noncomputable def c_w85 : PLift (GW 3 F_r85 41 0 (IV F_r85) [] = true) := ⟨by decide +kernel⟩
private lemma n85 (hP : PatsOK PATS) : Ext F_r85 41 0 3 :=
  (runS hP V_r85.down c_w85.down (by decide) (by decide))

noncomputable def F_r86 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 1), (31, 4)]
noncomputable def V_r86 : PLift (RootS F_r86 F_r86 (IV F_r86) = true) := ⟨by decide +kernel⟩
noncomputable def c_w86 : PLift (GW 3 F_r86 41 0 (IV F_r86) [] = true) := ⟨by decide +kernel⟩
private lemma n86 (hP : PatsOK PATS) : Ext F_r86 41 0 3 :=
  (runS hP V_r86.down c_w86.down (by decide) (by decide))

noncomputable def F_r87 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 1), (31, 5)]
noncomputable def V_r87 : PLift (RootS F_r87 F_r87 (IV F_r87) = true) := ⟨by decide +kernel⟩
noncomputable def c_w87 : PLift (GW 3 F_r87 41 0 (IV F_r87) [] = true) := ⟨by decide +kernel⟩
private lemma n87 (hP : PatsOK PATS) : Ext F_r87 41 0 3 :=
  (runS hP V_r87.down c_w87.down (by decide) (by decide))

noncomputable def F_r88 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 2), (31, 1)]
noncomputable def V_r88 : PLift (RootS F_r88 F_r88 (IV F_r88) = true) := ⟨by decide +kernel⟩
noncomputable def c_w88 : PLift (GW 3 F_r88 41 0 (IV F_r88) [] = true) := ⟨by decide +kernel⟩
private lemma n88 (hP : PatsOK PATS) : Ext F_r88 41 0 3 :=
  (runS hP V_r88.down c_w88.down (by decide) (by decide))

noncomputable def F_r89 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 2), (31, 2)]
noncomputable def V_r89 : PLift (RootS F_r89 F_r89 (IV F_r89) = true) := ⟨by decide +kernel⟩
noncomputable def c_w89 : PLift (GW 3 F_r89 41 0 (IV F_r89) [] = true) := ⟨by decide +kernel⟩
private lemma n89 (hP : PatsOK PATS) : Ext F_r89 41 0 3 :=
  (runS hP V_r89.down c_w89.down (by decide) (by decide))

noncomputable def F_r90 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 2), (31, 3)]
noncomputable def V_r90 : PLift (RootS F_r90 F_r90 (IV F_r90) = true) := ⟨by decide +kernel⟩
noncomputable def c_w90 : PLift (GW 3 F_r90 41 0 (IV F_r90) [] = true) := ⟨by decide +kernel⟩
private lemma n90 (hP : PatsOK PATS) : Ext F_r90 41 0 3 :=
  (runS hP V_r90.down c_w90.down (by decide) (by decide))

noncomputable def F_r91 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 2), (31, 4)]
noncomputable def G_r91 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 4)]
noncomputable def V_r91 : PLift (RootS F_r91 G_r91 (IV G_r91) = true) := ⟨by decide +kernel⟩
noncomputable def c_w91 : PLift (GW 3 F_r91 41 0 (IV G_r91) [] = true) := ⟨by decide +kernel⟩
private lemma n91 (hP : PatsOK PATS) : Ext F_r91 41 0 3 :=
  (runS hP V_r91.down c_w91.down (by decide) (by decide))

noncomputable def F_r92 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 3), (31, 1)]
noncomputable def V_r92 : PLift (RootS F_r92 F_r92 (IV F_r92) = true) := ⟨by decide +kernel⟩
noncomputable def c_w92 : PLift (GW 3 F_r92 41 0 (IV F_r92) [] = true) := ⟨by decide +kernel⟩
private lemma n92 (hP : PatsOK PATS) : Ext F_r92 41 0 3 :=
  (runS hP V_r92.down c_w92.down (by decide) (by decide))

noncomputable def F_r93 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 3), (31, 2)]
noncomputable def V_r93 : PLift (RootS F_r93 F_r93 (IV F_r93) = true) := ⟨by decide +kernel⟩
noncomputable def c_w93 : PLift (GW 3 F_r93 41 0 (IV F_r93) [] = true) := ⟨by decide +kernel⟩
private lemma n93 (hP : PatsOK PATS) : Ext F_r93 41 0 3 :=
  (runS hP V_r93.down c_w93.down (by decide) (by decide))

noncomputable def F_r94 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 3), (31, 3)]
noncomputable def G_r94 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 3), (23, 3), (31, 3)]
noncomputable def V_r94 : PLift (RootS F_r94 G_r94 (IV G_r94) = true) := ⟨by decide +kernel⟩
noncomputable def c_w94 : PLift (GW 3 F_r94 41 0 (IV G_r94) [] = true) := ⟨by decide +kernel⟩
private lemma n94 (hP : PatsOK PATS) : Ext F_r94 41 0 3 :=
  (runS hP V_r94.down c_w94.down (by decide) (by decide))

noncomputable def F_r95 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 4), (31, 1)]
noncomputable def V_r95 : PLift (RootS F_r95 F_r95 (IV F_r95) = true) := ⟨by decide +kernel⟩
noncomputable def c_w95 : PLift (GW 3 F_r95 41 0 (IV F_r95) [] = true) := ⟨by decide +kernel⟩
private lemma n95 (hP : PatsOK PATS) : Ext F_r95 41 0 3 :=
  (runS hP V_r95.down c_w95.down (by decide) (by decide))

noncomputable def F_r96 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 4), (31, 2)]
noncomputable def G_r96 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 3), (31, 2)]
noncomputable def V_r96 : PLift (RootS F_r96 G_r96 (IV G_r96) = true) := ⟨by decide +kernel⟩
noncomputable def c_w96 : PLift (GW 3 F_r96 41 0 (IV G_r96) [] = true) := ⟨by decide +kernel⟩
private lemma n96 (hP : PatsOK PATS) : Ext F_r96 41 0 3 :=
  (runS hP V_r96.down c_w96.down (by decide) (by decide))

noncomputable def F_r97 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 4), (23, 5), (31, 1)]
noncomputable def V_r97 : PLift (RootS F_r97 F_r97 (IV F_r97) = true) := ⟨by decide +kernel⟩
noncomputable def c_w97 : PLift (GW 3 F_r97 41 0 (IV F_r97) [] = true) := ⟨by decide +kernel⟩
private lemma n97 (hP : PatsOK PATS) : Ext F_r97 41 0 3 :=
  (runS hP V_r97.down c_w97.down (by decide) (by decide))

noncomputable def F_r98 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 1), (31, 1)]
noncomputable def V_r98 : PLift (RootS F_r98 F_r98 (IV F_r98) = true) := ⟨by decide +kernel⟩
noncomputable def c_w98 : PLift (GW 3 F_r98 41 0 (IV F_r98) [] = true) := ⟨by decide +kernel⟩
private lemma n98 (hP : PatsOK PATS) : Ext F_r98 41 0 3 :=
  (runS hP V_r98.down c_w98.down (by decide) (by decide))

noncomputable def F_r99 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 1), (31, 2)]
noncomputable def V_r99 : PLift (RootS F_r99 F_r99 (IV F_r99) = true) := ⟨by decide +kernel⟩
noncomputable def c_w99 : PLift (GW 3 F_r99 41 0 (IV F_r99) [] = true) := ⟨by decide +kernel⟩
private lemma n99 (hP : PatsOK PATS) : Ext F_r99 41 0 3 :=
  (runS hP V_r99.down c_w99.down (by decide) (by decide))

noncomputable def F_r100 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 1), (31, 3)]
noncomputable def V_r100 : PLift (RootS F_r100 F_r100 (IV F_r100) = true) := ⟨by decide +kernel⟩
noncomputable def c_w100 : PLift (GW 3 F_r100 41 0 (IV F_r100) [] = true) := ⟨by decide +kernel⟩
private lemma n100 (hP : PatsOK PATS) : Ext F_r100 41 0 3 :=
  (runS hP V_r100.down c_w100.down (by decide) (by decide))

noncomputable def F_r101 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 1), (31, 4)]
noncomputable def V_r101 : PLift (RootS F_r101 F_r101 (IV F_r101) = true) := ⟨by decide +kernel⟩
noncomputable def c_w101 : PLift (GW 3 F_r101 41 0 (IV F_r101) [] = true) := ⟨by decide +kernel⟩
private lemma n101 (hP : PatsOK PATS) : Ext F_r101 41 0 3 :=
  (runS hP V_r101.down c_w101.down (by decide) (by decide))

noncomputable def F_r102 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 2), (31, 1)]
noncomputable def V_r102 : PLift (RootS F_r102 F_r102 (IV F_r102) = true) := ⟨by decide +kernel⟩
noncomputable def c_w102 : PLift (GW 3 F_r102 41 0 (IV F_r102) [] = true) := ⟨by decide +kernel⟩
private lemma n102 (hP : PatsOK PATS) : Ext F_r102 41 0 3 :=
  (runS hP V_r102.down c_w102.down (by decide) (by decide))

noncomputable def F_r103 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 2), (31, 2)]
noncomputable def V_r103 : PLift (RootS F_r103 F_r103 (IV F_r103) = true) := ⟨by decide +kernel⟩
noncomputable def c_w103 : PLift (GW 3 F_r103 41 0 (IV F_r103) [] = true) := ⟨by decide +kernel⟩
private lemma n103 (hP : PatsOK PATS) : Ext F_r103 41 0 3 :=
  (runS hP V_r103.down c_w103.down (by decide) (by decide))

noncomputable def F_r104 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 2), (31, 3)]
noncomputable def V_r104 : PLift (RootS F_r104 F_r104 (IV F_r104) = true) := ⟨by decide +kernel⟩
noncomputable def c_w104 : PLift (GW 3 F_r104 41 0 (IV F_r104) [] = true) := ⟨by decide +kernel⟩
private lemma n104 (hP : PatsOK PATS) : Ext F_r104 41 0 3 :=
  (runS hP V_r104.down c_w104.down (by decide) (by decide))

noncomputable def F_r105 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 3), (31, 1)]
noncomputable def V_r105 : PLift (RootS F_r105 F_r105 (IV F_r105) = true) := ⟨by decide +kernel⟩
noncomputable def c_w105 : PLift (GW 3 F_r105 41 0 (IV F_r105) [] = true) := ⟨by decide +kernel⟩
private lemma n105 (hP : PatsOK PATS) : Ext F_r105 41 0 3 :=
  (runS hP V_r105.down c_w105.down (by decide) (by decide))

noncomputable def F_r106 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 3), (31, 2)]
noncomputable def V_r106 : PLift (RootS F_r106 F_r106 (IV F_r106) = true) := ⟨by decide +kernel⟩
noncomputable def c_w106 : PLift (GW 3 F_r106 41 0 (IV F_r106) [] = true) := ⟨by decide +kernel⟩
private lemma n106 (hP : PatsOK PATS) : Ext F_r106 41 0 3 :=
  (runS hP V_r106.down c_w106.down (by decide) (by decide))

noncomputable def F_r107 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 5), (23, 4), (31, 1)]
noncomputable def V_r107 : PLift (RootS F_r107 F_r107 (IV F_r107) = true) := ⟨by decide +kernel⟩
noncomputable def c_w107 : PLift (GW 3 F_r107 41 0 (IV F_r107) [] = true) := ⟨by decide +kernel⟩
private lemma n107 (hP : PatsOK PATS) : Ext F_r107 41 0 3 :=
  (runS hP V_r107.down c_w107.down (by decide) (by decide))

noncomputable def F_r108 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 6), (23, 1), (31, 1)]
noncomputable def V_r108 : PLift (RootS F_r108 F_r108 (IV F_r108) = true) := ⟨by decide +kernel⟩
noncomputable def c_w108 : PLift (GW 3 F_r108 41 0 (IV F_r108) [] = true) := ⟨by decide +kernel⟩
private lemma n108 (hP : PatsOK PATS) : Ext F_r108 41 0 3 :=
  (runS hP V_r108.down c_w108.down (by decide) (by decide))

noncomputable def F_r109 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 6), (23, 1), (31, 2)]
noncomputable def V_r109 : PLift (RootS F_r109 F_r109 (IV F_r109) = true) := ⟨by decide +kernel⟩
noncomputable def c_w109 : PLift (GW 3 F_r109 41 0 (IV F_r109) [] = true) := ⟨by decide +kernel⟩
private lemma n109 (hP : PatsOK PATS) : Ext F_r109 41 0 3 :=
  (runS hP V_r109.down c_w109.down (by decide) (by decide))

noncomputable def F_r110 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 6), (23, 1), (31, 3)]
noncomputable def V_r110 : PLift (RootS F_r110 F_r110 (IV F_r110) = true) := ⟨by decide +kernel⟩
noncomputable def c_w110 : PLift (GW 3 F_r110 41 0 (IV F_r110) [] = true) := ⟨by decide +kernel⟩
private lemma n110 (hP : PatsOK PATS) : Ext F_r110 41 0 3 :=
  (runS hP V_r110.down c_w110.down (by decide) (by decide))

noncomputable def F_r111 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 6), (23, 2), (31, 1)]
noncomputable def V_r111 : PLift (RootS F_r111 F_r111 (IV F_r111) = true) := ⟨by decide +kernel⟩
noncomputable def c_w111 : PLift (GW 3 F_r111 41 0 (IV F_r111) [] = true) := ⟨by decide +kernel⟩
private lemma n111 (hP : PatsOK PATS) : Ext F_r111 41 0 3 :=
  (runS hP V_r111.down c_w111.down (by decide) (by decide))

noncomputable def F_r112 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 6), (23, 2), (31, 2)]
noncomputable def V_r112 : PLift (RootS F_r112 F_r112 (IV F_r112) = true) := ⟨by decide +kernel⟩
noncomputable def c_w112 : PLift (GW 3 F_r112 41 0 (IV F_r112) [] = true) := ⟨by decide +kernel⟩
private lemma n112 (hP : PatsOK PATS) : Ext F_r112 41 0 3 :=
  (runS hP V_r112.down c_w112.down (by decide) (by decide))

noncomputable def F_r113 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 6), (23, 3), (31, 1)]
noncomputable def V_r113 : PLift (RootS F_r113 F_r113 (IV F_r113) = true) := ⟨by decide +kernel⟩
noncomputable def c_w113 : PLift (GW 3 F_r113 41 0 (IV F_r113) [] = true) := ⟨by decide +kernel⟩
private lemma n113 (hP : PatsOK PATS) : Ext F_r113 41 0 3 :=
  (runS hP V_r113.down c_w113.down (by decide) (by decide))

noncomputable def F_r114 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 7), (23, 1), (31, 1)]
noncomputable def V_r114 : PLift (RootS F_r114 F_r114 (IV F_r114) = true) := ⟨by decide +kernel⟩
noncomputable def c_w114 : PLift (GW 3 F_r114 41 0 (IV F_r114) [] = true) := ⟨by decide +kernel⟩
private lemma n114 (hP : PatsOK PATS) : Ext F_r114 41 0 3 :=
  (runS hP V_r114.down c_w114.down (by decide) (by decide))

noncomputable def F_r115 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 7), (23, 1), (31, 2)]
noncomputable def V_r115 : PLift (RootS F_r115 F_r115 (IV F_r115) = true) := ⟨by decide +kernel⟩
noncomputable def c_w115 : PLift (GW 3 F_r115 41 0 (IV F_r115) [] = true) := ⟨by decide +kernel⟩
private lemma n115 (hP : PatsOK PATS) : Ext F_r115 41 0 3 :=
  (runS hP V_r115.down c_w115.down (by decide) (by decide))

noncomputable def F_r116 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 7), (23, 2), (31, 1)]
noncomputable def V_r116 : PLift (RootS F_r116 F_r116 (IV F_r116) = true) := ⟨by decide +kernel⟩
noncomputable def c_w116 : PLift (GW 3 F_r116 41 0 (IV F_r116) [] = true) := ⟨by decide +kernel⟩
private lemma n116 (hP : PatsOK PATS) : Ext F_r116 41 0 3 :=
  (runS hP V_r116.down c_w116.down (by decide) (by decide))

noncomputable def F_r117 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 7), (23, 3), (31, 1)]
noncomputable def V_r117 : PLift (RootS F_r117 F_r117 (IV F_r117) = true) := ⟨by decide +kernel⟩
noncomputable def c_w117 : PLift (GW 3 F_r117 41 0 (IV F_r117) [] = true) := ⟨by decide +kernel⟩
private lemma n117 (hP : PatsOK PATS) : Ext F_r117 41 0 3 :=
  (runS hP V_r117.down c_w117.down (by decide) (by decide))

noncomputable def F_r118 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 8), (23, 1), (31, 1)]
noncomputable def V_r118 : PLift (RootS F_r118 F_r118 (IV F_r118) = true) := ⟨by decide +kernel⟩
noncomputable def c_w118 : PLift (GW 3 F_r118 41 0 (IV F_r118) [] = true) := ⟨by decide +kernel⟩
private lemma n118 (hP : PatsOK PATS) : Ext F_r118 41 0 3 :=
  (runS hP V_r118.down c_w118.down (by decide) (by decide))

noncomputable def F_r119 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 8), (23, 1), (31, 2)]
noncomputable def V_r119 : PLift (RootS F_r119 F_r119 (IV F_r119) = true) := ⟨by decide +kernel⟩
noncomputable def c_w119 : PLift (GW 3 F_r119 41 0 (IV F_r119) [] = true) := ⟨by decide +kernel⟩
private lemma n119 (hP : PatsOK PATS) : Ext F_r119 41 0 3 :=
  (runS hP V_r119.down c_w119.down (by decide) (by decide))

noncomputable def F_r120 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 8), (23, 2), (31, 1)]
noncomputable def V_r120 : PLift (RootS F_r120 F_r120 (IV F_r120) = true) := ⟨by decide +kernel⟩
noncomputable def c_w120 : PLift (GW 3 F_r120 41 0 (IV F_r120) [] = true) := ⟨by decide +kernel⟩
private lemma n120 (hP : PatsOK PATS) : Ext F_r120 41 0 3 :=
  (runS hP V_r120.down c_w120.down (by decide) (by decide))

noncomputable def F_r121 : List (ℕ × ℕ) := [(3, 1), (5, 2), (17, 9), (23, 1), (31, 1)]
noncomputable def V_r121 : PLift (RootS F_r121 F_r121 (IV F_r121) = true) := ⟨by decide +kernel⟩
noncomputable def c_w121 : PLift (GW 3 F_r121 41 0 (IV F_r121) [] = true) := ⟨by decide +kernel⟩
private lemma n121 (hP : PatsOK PATS) : Ext F_r121 41 0 3 :=
  (runS hP V_r121.down c_w121.down (by decide) (by decide))

noncomputable def F_r122 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r122 : PLift (RootS F_r122 F_r122 (IV F_r122) = true) := ⟨by decide +kernel⟩
noncomputable def c_w122 : PLift (GW 3 F_r122 41 0 (IV F_r122) [] = true) := ⟨by decide +kernel⟩
private lemma n122 (hP : PatsOK PATS) : Ext F_r122 41 0 3 :=
  (runS hP V_r122.down c_w122.down (by decide) (by decide))

noncomputable def F_r123 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r123 : PLift (RootS F_r123 F_r123 (IV F_r123) = true) := ⟨by decide +kernel⟩
noncomputable def c_w123 : PLift (GW 3 F_r123 41 0 (IV F_r123) [] = true) := ⟨by decide +kernel⟩
private lemma n123 (hP : PatsOK PATS) : Ext F_r123 41 0 3 :=
  (runS hP V_r123.down c_w123.down (by decide) (by decide))

noncomputable def F_r124 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 3)]
noncomputable def V_r124 : PLift (RootS F_r124 F_r124 (IV F_r124) = true) := ⟨by decide +kernel⟩
noncomputable def c_w124 : PLift (GW 3 F_r124 41 0 (IV F_r124) [] = true) := ⟨by decide +kernel⟩
private lemma n124 (hP : PatsOK PATS) : Ext F_r124 41 0 3 :=
  (runS hP V_r124.down c_w124.down (by decide) (by decide))

noncomputable def F_r125 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 4)]
noncomputable def V_r125 : PLift (RootS F_r125 F_r125 (IV F_r125) = true) := ⟨by decide +kernel⟩
noncomputable def c_w125 : PLift (GW 3 F_r125 41 0 (IV F_r125) [] = true) := ⟨by decide +kernel⟩
private lemma n125 (hP : PatsOK PATS) : Ext F_r125 41 0 3 :=
  (runS hP V_r125.down c_w125.down (by decide) (by decide))

noncomputable def F_r126 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 5)]
noncomputable def V_r126 : PLift (RootS F_r126 F_r126 (IV F_r126) = true) := ⟨by decide +kernel⟩
noncomputable def c_w126 : PLift (GW 3 F_r126 41 0 (IV F_r126) [] = true) := ⟨by decide +kernel⟩
private lemma n126 (hP : PatsOK PATS) : Ext F_r126 41 0 3 :=
  (runS hP V_r126.down c_w126.down (by decide) (by decide))

noncomputable def F_r127 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 6)]
noncomputable def V_r127 : PLift (RootS F_r127 F_r127 (IV F_r127) = true) := ⟨by decide +kernel⟩
noncomputable def c_w127 : PLift (GW 3 F_r127 41 0 (IV F_r127) [] = true) := ⟨by decide +kernel⟩
private lemma n127 (hP : PatsOK PATS) : Ext F_r127 41 0 3 :=
  (runS hP V_r127.down c_w127.down (by decide) (by decide))

noncomputable def F_r128 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 7)]
noncomputable def V_r128 : PLift (RootS F_r128 F_r128 (IV F_r128) = true) := ⟨by decide +kernel⟩
noncomputable def c_w128 : PLift (GW 3 F_r128 41 0 (IV F_r128) [] = true) := ⟨by decide +kernel⟩
private lemma n128 (hP : PatsOK PATS) : Ext F_r128 41 0 3 :=
  (runS hP V_r128.down c_w128.down (by decide) (by decide))

noncomputable def F_r129 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r129 : PLift (RootS F_r129 F_r129 (IV F_r129) = true) := ⟨by decide +kernel⟩
noncomputable def c_w129 : PLift (GW 3 F_r129 41 0 (IV F_r129) [] = true) := ⟨by decide +kernel⟩
private lemma n129 (hP : PatsOK PATS) : Ext F_r129 41 0 3 :=
  (runS hP V_r129.down c_w129.down (by decide) (by decide))

noncomputable def F_r130 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 2)]
noncomputable def V_r130 : PLift (RootS F_r130 F_r130 (IV F_r130) = true) := ⟨by decide +kernel⟩
noncomputable def c_w130 : PLift (GW 3 F_r130 41 0 (IV F_r130) [] = true) := ⟨by decide +kernel⟩
private lemma n130 (hP : PatsOK PATS) : Ext F_r130 41 0 3 :=
  (runS hP V_r130.down c_w130.down (by decide) (by decide))

noncomputable def F_r131 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 3)]
noncomputable def V_r131 : PLift (RootS F_r131 F_r131 (IV F_r131) = true) := ⟨by decide +kernel⟩
noncomputable def c_w131 : PLift (GW 3 F_r131 41 0 (IV F_r131) [] = true) := ⟨by decide +kernel⟩
private lemma n131 (hP : PatsOK PATS) : Ext F_r131 41 0 3 :=
  (runS hP V_r131.down c_w131.down (by decide) (by decide))

noncomputable def F_r132 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 4)]
noncomputable def V_r132 : PLift (RootS F_r132 F_r132 (IV F_r132) = true) := ⟨by decide +kernel⟩
noncomputable def c_w132 : PLift (GW 3 F_r132 41 0 (IV F_r132) [] = true) := ⟨by decide +kernel⟩
private lemma n132 (hP : PatsOK PATS) : Ext F_r132 41 0 3 :=
  (runS hP V_r132.down c_w132.down (by decide) (by decide))

noncomputable def F_r133 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 5)]
noncomputable def V_r133 : PLift (RootS F_r133 F_r133 (IV F_r133) = true) := ⟨by decide +kernel⟩
noncomputable def c_w133 : PLift (GW 3 F_r133 41 0 (IV F_r133) [] = true) := ⟨by decide +kernel⟩
private lemma n133 (hP : PatsOK PATS) : Ext F_r133 41 0 3 :=
  (runS hP V_r133.down c_w133.down (by decide) (by decide))

noncomputable def F_r134 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 6)]
noncomputable def V_r134 : PLift (RootS F_r134 F_r134 (IV F_r134) = true) := ⟨by decide +kernel⟩
noncomputable def c_w134 : PLift (GW 3 F_r134 41 0 (IV F_r134) [] = true) := ⟨by decide +kernel⟩
private lemma n134 (hP : PatsOK PATS) : Ext F_r134 41 0 3 :=
  (runS hP V_r134.down c_w134.down (by decide) (by decide))

noncomputable def F_r135 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 3), (31, 1)]
noncomputable def V_r135 : PLift (RootS F_r135 F_r135 (IV F_r135) = true) := ⟨by decide +kernel⟩
noncomputable def c_w135 : PLift (GW 3 F_r135 41 0 (IV F_r135) [] = true) := ⟨by decide +kernel⟩
private lemma n135 (hP : PatsOK PATS) : Ext F_r135 41 0 3 :=
  (runS hP V_r135.down c_w135.down (by decide) (by decide))

noncomputable def F_r136 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 3), (31, 2)]
noncomputable def V_r136 : PLift (RootS F_r136 F_r136 (IV F_r136) = true) := ⟨by decide +kernel⟩
noncomputable def c_w136 : PLift (GW 3 F_r136 41 0 (IV F_r136) [] = true) := ⟨by decide +kernel⟩
private lemma n136 (hP : PatsOK PATS) : Ext F_r136 41 0 3 :=
  (runS hP V_r136.down c_w136.down (by decide) (by decide))

noncomputable def F_r137 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 3), (31, 3)]
noncomputable def V_r137 : PLift (RootS F_r137 F_r137 (IV F_r137) = true) := ⟨by decide +kernel⟩
noncomputable def c_w137 : PLift (GW 3 F_r137 41 0 (IV F_r137) [] = true) := ⟨by decide +kernel⟩
private lemma n137 (hP : PatsOK PATS) : Ext F_r137 41 0 3 :=
  (runS hP V_r137.down c_w137.down (by decide) (by decide))

noncomputable def F_r138 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 3), (31, 4)]
noncomputable def V_r138 : PLift (RootS F_r138 F_r138 (IV F_r138) = true) := ⟨by decide +kernel⟩
noncomputable def c_w138 : PLift (GW 3 F_r138 41 0 (IV F_r138) [] = true) := ⟨by decide +kernel⟩
private lemma n138 (hP : PatsOK PATS) : Ext F_r138 41 0 3 :=
  (runS hP V_r138.down c_w138.down (by decide) (by decide))

noncomputable def F_r139 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 3), (31, 5)]
noncomputable def V_r139 : PLift (RootS F_r139 F_r139 (IV F_r139) = true) := ⟨by decide +kernel⟩
noncomputable def c_w139 : PLift (GW 3 F_r139 41 0 (IV F_r139) [] = true) := ⟨by decide +kernel⟩
private lemma n139 (hP : PatsOK PATS) : Ext F_r139 41 0 3 :=
  (runS hP V_r139.down c_w139.down (by decide) (by decide))

noncomputable def F_r140 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 4), (31, 1)]
noncomputable def V_r140 : PLift (RootS F_r140 F_r140 (IV F_r140) = true) := ⟨by decide +kernel⟩
noncomputable def c_w140 : PLift (GW 3 F_r140 41 0 (IV F_r140) [] = true) := ⟨by decide +kernel⟩
private lemma n140 (hP : PatsOK PATS) : Ext F_r140 41 0 3 :=
  (runS hP V_r140.down c_w140.down (by decide) (by decide))

noncomputable def F_r141 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 4), (31, 2)]
noncomputable def V_r141 : PLift (RootS F_r141 F_r141 (IV F_r141) = true) := ⟨by decide +kernel⟩
noncomputable def c_w141 : PLift (GW 3 F_r141 41 0 (IV F_r141) [] = true) := ⟨by decide +kernel⟩
private lemma n141 (hP : PatsOK PATS) : Ext F_r141 41 0 3 :=
  (runS hP V_r141.down c_w141.down (by decide) (by decide))

noncomputable def F_r142 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 4), (31, 3)]
noncomputable def V_r142 : PLift (RootS F_r142 F_r142 (IV F_r142) = true) := ⟨by decide +kernel⟩
noncomputable def c_w142 : PLift (GW 3 F_r142 41 0 (IV F_r142) [] = true) := ⟨by decide +kernel⟩
private lemma n142 (hP : PatsOK PATS) : Ext F_r142 41 0 3 :=
  (runS hP V_r142.down c_w142.down (by decide) (by decide))

noncomputable def F_r143 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 4), (31, 4)]
noncomputable def V_r143 : PLift (RootS F_r143 F_r143 (IV F_r143) = true) := ⟨by decide +kernel⟩
noncomputable def c_w143 : PLift (GW 3 F_r143 41 0 (IV F_r143) [] = true) := ⟨by decide +kernel⟩
private lemma n143 (hP : PatsOK PATS) : Ext F_r143 41 0 3 :=
  (runS hP V_r143.down c_w143.down (by decide) (by decide))

noncomputable def F_r144 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 5), (31, 1)]
noncomputable def V_r144 : PLift (RootS F_r144 F_r144 (IV F_r144) = true) := ⟨by decide +kernel⟩
noncomputable def c_w144 : PLift (GW 3 F_r144 41 0 (IV F_r144) [] = true) := ⟨by decide +kernel⟩
private lemma n144 (hP : PatsOK PATS) : Ext F_r144 41 0 3 :=
  (runS hP V_r144.down c_w144.down (by decide) (by decide))

noncomputable def F_r145 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 5), (31, 2)]
noncomputable def V_r145 : PLift (RootS F_r145 F_r145 (IV F_r145) = true) := ⟨by decide +kernel⟩
noncomputable def c_w145 : PLift (GW 3 F_r145 41 0 (IV F_r145) [] = true) := ⟨by decide +kernel⟩
private lemma n145 (hP : PatsOK PATS) : Ext F_r145 41 0 3 :=
  (runS hP V_r145.down c_w145.down (by decide) (by decide))

noncomputable def F_r146 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 5), (31, 3)]
noncomputable def V_r146 : PLift (RootS F_r146 F_r146 (IV F_r146) = true) := ⟨by decide +kernel⟩
noncomputable def c_w146 : PLift (GW 3 F_r146 41 0 (IV F_r146) [] = true) := ⟨by decide +kernel⟩
private lemma n146 (hP : PatsOK PATS) : Ext F_r146 41 0 3 :=
  (runS hP V_r146.down c_w146.down (by decide) (by decide))

noncomputable def F_r147 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 6), (31, 1)]
noncomputable def V_r147 : PLift (RootS F_r147 F_r147 (IV F_r147) = true) := ⟨by decide +kernel⟩
noncomputable def c_w147 : PLift (GW 3 F_r147 41 0 (IV F_r147) [] = true) := ⟨by decide +kernel⟩
private lemma n147 (hP : PatsOK PATS) : Ext F_r147 41 0 3 :=
  (runS hP V_r147.down c_w147.down (by decide) (by decide))

noncomputable def F_r148 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 6), (31, 2)]
noncomputable def V_r148 : PLift (RootS F_r148 F_r148 (IV F_r148) = true) := ⟨by decide +kernel⟩
noncomputable def c_w148 : PLift (GW 3 F_r148 41 0 (IV F_r148) [] = true) := ⟨by decide +kernel⟩
private lemma n148 (hP : PatsOK PATS) : Ext F_r148 41 0 3 :=
  (runS hP V_r148.down c_w148.down (by decide) (by decide))

noncomputable def F_r149 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 7), (31, 1)]
noncomputable def V_r149 : PLift (RootS F_r149 F_r149 (IV F_r149) = true) := ⟨by decide +kernel⟩
noncomputable def c_w149 : PLift (GW 3 F_r149 41 0 (IV F_r149) [] = true) := ⟨by decide +kernel⟩
private lemma n149 (hP : PatsOK PATS) : Ext F_r149 41 0 3 :=
  (runS hP V_r149.down c_w149.down (by decide) (by decide))

noncomputable def F_r150 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r150 : PLift (RootS F_r150 F_r150 (IV F_r150) = true) := ⟨by decide +kernel⟩
noncomputable def c_w150 : PLift (GW 3 F_r150 41 0 (IV F_r150) [] = true) := ⟨by decide +kernel⟩
private lemma n150 (hP : PatsOK PATS) : Ext F_r150 41 0 3 :=
  (runS hP V_r150.down c_w150.down (by decide) (by decide))

noncomputable def F_r151 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 2)]
noncomputable def V_r151 : PLift (RootS F_r151 F_r151 (IV F_r151) = true) := ⟨by decide +kernel⟩
noncomputable def c_w151 : PLift (GW 3 F_r151 41 0 (IV F_r151) [] = true) := ⟨by decide +kernel⟩
private lemma n151 (hP : PatsOK PATS) : Ext F_r151 41 0 3 :=
  (runS hP V_r151.down c_w151.down (by decide) (by decide))

noncomputable def F_r152 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 3)]
noncomputable def V_r152 : PLift (RootS F_r152 F_r152 (IV F_r152) = true) := ⟨by decide +kernel⟩
noncomputable def c_w152 : PLift (GW 3 F_r152 41 0 (IV F_r152) [] = true) := ⟨by decide +kernel⟩
private lemma n152 (hP : PatsOK PATS) : Ext F_r152 41 0 3 :=
  (runS hP V_r152.down c_w152.down (by decide) (by decide))

noncomputable def F_r153 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 4)]
noncomputable def V_r153 : PLift (RootS F_r153 F_r153 (IV F_r153) = true) := ⟨by decide +kernel⟩
noncomputable def c_w153 : PLift (GW 3 F_r153 41 0 (IV F_r153) [] = true) := ⟨by decide +kernel⟩
private lemma n153 (hP : PatsOK PATS) : Ext F_r153 41 0 3 :=
  (runS hP V_r153.down c_w153.down (by decide) (by decide))

noncomputable def F_r154 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 5)]
noncomputable def V_r154 : PLift (RootS F_r154 F_r154 (IV F_r154) = true) := ⟨by decide +kernel⟩
noncomputable def c_w154 : PLift (GW 3 F_r154 41 0 (IV F_r154) [] = true) := ⟨by decide +kernel⟩
private lemma n154 (hP : PatsOK PATS) : Ext F_r154 41 0 3 :=
  (runS hP V_r154.down c_w154.down (by decide) (by decide))

noncomputable def F_r155 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 6)]
noncomputable def V_r155 : PLift (RootS F_r155 F_r155 (IV F_r155) = true) := ⟨by decide +kernel⟩
noncomputable def c_w155 : PLift (GW 3 F_r155 41 0 (IV F_r155) [] = true) := ⟨by decide +kernel⟩
private lemma n155 (hP : PatsOK PATS) : Ext F_r155 41 0 3 :=
  (runS hP V_r155.down c_w155.down (by decide) (by decide))

noncomputable def F_r156 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 1)]
noncomputable def V_r156 : PLift (RootS F_r156 F_r156 (IV F_r156) = true) := ⟨by decide +kernel⟩
noncomputable def c_w156 : PLift (GW 3 F_r156 41 0 (IV F_r156) [] = true) := ⟨by decide +kernel⟩
private lemma n156 (hP : PatsOK PATS) : Ext F_r156 41 0 3 :=
  (runS hP V_r156.down c_w156.down (by decide) (by decide))

noncomputable def F_r157 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 2)]
noncomputable def V_r157 : PLift (RootS F_r157 F_r157 (IV F_r157) = true) := ⟨by decide +kernel⟩
noncomputable def c_w157 : PLift (GW 3 F_r157 41 0 (IV F_r157) [] = true) := ⟨by decide +kernel⟩
private lemma n157 (hP : PatsOK PATS) : Ext F_r157 41 0 3 :=
  (runS hP V_r157.down c_w157.down (by decide) (by decide))

noncomputable def F_r158 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 3)]
noncomputable def V_r158 : PLift (RootS F_r158 F_r158 (IV F_r158) = true) := ⟨by decide +kernel⟩
noncomputable def c_w158 : PLift (GW 3 F_r158 41 0 (IV F_r158) [] = true) := ⟨by decide +kernel⟩
private lemma n158 (hP : PatsOK PATS) : Ext F_r158 41 0 3 :=
  (runS hP V_r158.down c_w158.down (by decide) (by decide))

noncomputable def F_r159 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 4)]
noncomputable def V_r159 : PLift (RootS F_r159 F_r159 (IV F_r159) = true) := ⟨by decide +kernel⟩
noncomputable def c_w159 : PLift (GW 3 F_r159 41 0 (IV F_r159) [] = true) := ⟨by decide +kernel⟩
private lemma n159 (hP : PatsOK PATS) : Ext F_r159 41 0 3 :=
  (runS hP V_r159.down c_w159.down (by decide) (by decide))

noncomputable def F_r160 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 5)]
noncomputable def V_r160 : PLift (RootS F_r160 F_r160 (IV F_r160) = true) := ⟨by decide +kernel⟩
noncomputable def c_w160 : PLift (GW 3 F_r160 41 0 (IV F_r160) [] = true) := ⟨by decide +kernel⟩
private lemma n160 (hP : PatsOK PATS) : Ext F_r160 41 0 3 :=
  (runS hP V_r160.down c_w160.down (by decide) (by decide))

noncomputable def F_r161 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 1)]
noncomputable def V_r161 : PLift (RootS F_r161 F_r161 (IV F_r161) = true) := ⟨by decide +kernel⟩
noncomputable def c_w161 : PLift (GW 3 F_r161 41 0 (IV F_r161) [] = true) := ⟨by decide +kernel⟩
private lemma n161 (hP : PatsOK PATS) : Ext F_r161 41 0 3 :=
  (runS hP V_r161.down c_w161.down (by decide) (by decide))

noncomputable def F_r162 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 2)]
noncomputable def V_r162 : PLift (RootS F_r162 F_r162 (IV F_r162) = true) := ⟨by decide +kernel⟩
noncomputable def c_w162 : PLift (GW 3 F_r162 41 0 (IV F_r162) [] = true) := ⟨by decide +kernel⟩
private lemma n162 (hP : PatsOK PATS) : Ext F_r162 41 0 3 :=
  (runS hP V_r162.down c_w162.down (by decide) (by decide))

noncomputable def F_r163 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 3)]
noncomputable def V_r163 : PLift (RootS F_r163 F_r163 (IV F_r163) = true) := ⟨by decide +kernel⟩
noncomputable def c_w163 : PLift (GW 3 F_r163 41 0 (IV F_r163) [] = true) := ⟨by decide +kernel⟩
private lemma n163 (hP : PatsOK PATS) : Ext F_r163 41 0 3 :=
  (runS hP V_r163.down c_w163.down (by decide) (by decide))

noncomputable def F_r164 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 4)]
noncomputable def G_r164 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 4)]
noncomputable def V_r164 : PLift (RootS F_r164 G_r164 (IV G_r164) = true) := ⟨by decide +kernel⟩
noncomputable def c_w164 : PLift (GW 3 F_r164 41 0 (IV G_r164) [] = true) := ⟨by decide +kernel⟩
private lemma n164 (hP : PatsOK PATS) : Ext F_r164 41 0 3 :=
  (runS hP V_r164.down c_w164.down (by decide) (by decide))

noncomputable def F_r165 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 4), (31, 1)]
noncomputable def V_r165 : PLift (RootS F_r165 F_r165 (IV F_r165) = true) := ⟨by decide +kernel⟩
noncomputable def c_w165 : PLift (GW 3 F_r165 41 0 (IV F_r165) [] = true) := ⟨by decide +kernel⟩
private lemma n165 (hP : PatsOK PATS) : Ext F_r165 41 0 3 :=
  (runS hP V_r165.down c_w165.down (by decide) (by decide))

noncomputable def F_r166 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 4), (31, 2)]
noncomputable def V_r166 : PLift (RootS F_r166 F_r166 (IV F_r166) = true) := ⟨by decide +kernel⟩
noncomputable def c_w166 : PLift (GW 3 F_r166 41 0 (IV F_r166) [] = true) := ⟨by decide +kernel⟩
private lemma n166 (hP : PatsOK PATS) : Ext F_r166 41 0 3 :=
  (runS hP V_r166.down c_w166.down (by decide) (by decide))

noncomputable def F_r167 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 4), (31, 3)]
noncomputable def G_r167 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 3)]
noncomputable def V_r167 : PLift (RootS F_r167 G_r167 (IV G_r167) = true) := ⟨by decide +kernel⟩
noncomputable def c_w167 : PLift (GW 3 F_r167 41 0 (IV G_r167) [] = true) := ⟨by decide +kernel⟩
private lemma n167 (hP : PatsOK PATS) : Ext F_r167 41 0 3 :=
  (runS hP V_r167.down c_w167.down (by decide) (by decide))

noncomputable def F_r168 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 5), (31, 1)]
noncomputable def V_r168 : PLift (RootS F_r168 F_r168 (IV F_r168) = true) := ⟨by decide +kernel⟩
noncomputable def c_w168 : PLift (GW 3 F_r168 41 0 (IV F_r168) [] = true) := ⟨by decide +kernel⟩
private lemma n168 (hP : PatsOK PATS) : Ext F_r168 41 0 3 :=
  (runS hP V_r168.down c_w168.down (by decide) (by decide))

noncomputable def F_r169 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 5), (31, 2)]
noncomputable def V_r169 : PLift (RootS F_r169 F_r169 (IV F_r169) = true) := ⟨by decide +kernel⟩
noncomputable def c_w169 : PLift (GW 3 F_r169 41 0 (IV F_r169) [] = true) := ⟨by decide +kernel⟩
private lemma n169 (hP : PatsOK PATS) : Ext F_r169 41 0 3 :=
  (runS hP V_r169.down c_w169.down (by decide) (by decide))

noncomputable def F_r170 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 6), (31, 1)]
noncomputable def V_r170 : PLift (RootS F_r170 F_r170 (IV F_r170) = true) := ⟨by decide +kernel⟩
noncomputable def c_w170 : PLift (GW 3 F_r170 41 0 (IV F_r170) [] = true) := ⟨by decide +kernel⟩
private lemma n170 (hP : PatsOK PATS) : Ext F_r170 41 0 3 :=
  (runS hP V_r170.down c_w170.down (by decide) (by decide))

noncomputable def F_r171 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 7), (31, 1)]
noncomputable def V_r171 : PLift (RootS F_r171 F_r171 (IV F_r171) = true) := ⟨by decide +kernel⟩
noncomputable def c_w171 : PLift (GW 3 F_r171 41 0 (IV F_r171) [] = true) := ⟨by decide +kernel⟩
private lemma n171 (hP : PatsOK PATS) : Ext F_r171 41 0 3 :=
  (runS hP V_r171.down c_w171.down (by decide) (by decide))

noncomputable def F_r172 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 1), (31, 1)]
noncomputable def V_r172 : PLift (RootS F_r172 F_r172 (IV F_r172) = true) := ⟨by decide +kernel⟩
noncomputable def c_w172 : PLift (GW 3 F_r172 41 0 (IV F_r172) [] = true) := ⟨by decide +kernel⟩
private lemma n172 (hP : PatsOK PATS) : Ext F_r172 41 0 3 :=
  (runS hP V_r172.down c_w172.down (by decide) (by decide))

noncomputable def F_r173 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 1), (31, 2)]
noncomputable def V_r173 : PLift (RootS F_r173 F_r173 (IV F_r173) = true) := ⟨by decide +kernel⟩
noncomputable def c_w173 : PLift (GW 3 F_r173 41 0 (IV F_r173) [] = true) := ⟨by decide +kernel⟩
private lemma n173 (hP : PatsOK PATS) : Ext F_r173 41 0 3 :=
  (runS hP V_r173.down c_w173.down (by decide) (by decide))

noncomputable def F_r174 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 1), (31, 3)]
noncomputable def V_r174 : PLift (RootS F_r174 F_r174 (IV F_r174) = true) := ⟨by decide +kernel⟩
noncomputable def c_w174 : PLift (GW 3 F_r174 41 0 (IV F_r174) [] = true) := ⟨by decide +kernel⟩
private lemma n174 (hP : PatsOK PATS) : Ext F_r174 41 0 3 :=
  (runS hP V_r174.down c_w174.down (by decide) (by decide))

noncomputable def F_r175 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 1), (31, 4)]
noncomputable def V_r175 : PLift (RootS F_r175 F_r175 (IV F_r175) = true) := ⟨by decide +kernel⟩
noncomputable def c_w175 : PLift (GW 3 F_r175 41 0 (IV F_r175) [] = true) := ⟨by decide +kernel⟩
private lemma n175 (hP : PatsOK PATS) : Ext F_r175 41 0 3 :=
  (runS hP V_r175.down c_w175.down (by decide) (by decide))

noncomputable def F_r176 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 1), (31, 5)]
noncomputable def V_r176 : PLift (RootS F_r176 F_r176 (IV F_r176) = true) := ⟨by decide +kernel⟩
noncomputable def c_w176 : PLift (GW 3 F_r176 41 0 (IV F_r176) [] = true) := ⟨by decide +kernel⟩
private lemma n176 (hP : PatsOK PATS) : Ext F_r176 41 0 3 :=
  (runS hP V_r176.down c_w176.down (by decide) (by decide))

noncomputable def F_r177 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 1)]
noncomputable def V_r177 : PLift (RootS F_r177 F_r177 (IV F_r177) = true) := ⟨by decide +kernel⟩
noncomputable def c_w177 : PLift (GW 3 F_r177 41 0 (IV F_r177) [] = true) := ⟨by decide +kernel⟩
private lemma n177 (hP : PatsOK PATS) : Ext F_r177 41 0 3 :=
  (runS hP V_r177.down c_w177.down (by decide) (by decide))

noncomputable def F_r178 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r178 : PLift (RootS F_r178 F_r178 (IV F_r178) = true) := ⟨by decide +kernel⟩
noncomputable def c_w178 : PLift (GW 3 F_r178 41 0 (IV F_r178) [] = true) := ⟨by decide +kernel⟩
private lemma n178 (hP : PatsOK PATS) : Ext F_r178 41 0 3 :=
  (runS hP V_r178.down c_w178.down (by decide) (by decide))

noncomputable def F_r179 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 3)]
noncomputable def V_r179 : PLift (RootS F_r179 F_r179 (IV F_r179) = true) := ⟨by decide +kernel⟩
noncomputable def c_w179 : PLift (GW 3 F_r179 41 0 (IV F_r179) [] = true) := ⟨by decide +kernel⟩
private lemma n179 (hP : PatsOK PATS) : Ext F_r179 41 0 3 :=
  (runS hP V_r179.down c_w179.down (by decide) (by decide))

noncomputable def F_r180 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 4)]
noncomputable def G_r180 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 4)]
noncomputable def V_r180 : PLift (RootS F_r180 G_r180 (IV G_r180) = true) := ⟨by decide +kernel⟩
noncomputable def c_w180 : PLift (GW 3 F_r180 41 0 (IV G_r180) [] = true) := ⟨by decide +kernel⟩
private lemma n180 (hP : PatsOK PATS) : Ext F_r180 41 0 3 :=
  (runS hP V_r180.down c_w180.down (by decide) (by decide))

noncomputable def F_r181 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 1)]
noncomputable def V_r181 : PLift (RootS F_r181 F_r181 (IV F_r181) = true) := ⟨by decide +kernel⟩
noncomputable def c_w181 : PLift (GW 3 F_r181 41 0 (IV F_r181) [] = true) := ⟨by decide +kernel⟩
private lemma n181 (hP : PatsOK PATS) : Ext F_r181 41 0 3 :=
  (runS hP V_r181.down c_w181.down (by decide) (by decide))

noncomputable def F_r182 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r182 : PLift (RootS F_r182 F_r182 (IV F_r182) = true) := ⟨by decide +kernel⟩
noncomputable def c_w182 : PLift (GW 3 F_r182 41 0 (IV F_r182) [] = true) := ⟨by decide +kernel⟩
private lemma n182 (hP : PatsOK PATS) : Ext F_r182 41 0 3 :=
  (runS hP V_r182.down c_w182.down (by decide) (by decide))

noncomputable def F_r183 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 3)]
noncomputable def G_r183 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 3)]
noncomputable def V_r183 : PLift (RootS F_r183 G_r183 (IV G_r183) = true) := ⟨by decide +kernel⟩
noncomputable def c_w183 : PLift (GW 3 F_r183 41 0 (IV G_r183) [] = true) := ⟨by decide +kernel⟩
private lemma n183 (hP : PatsOK PATS) : Ext F_r183 41 0 3 :=
  (runS hP V_r183.down c_w183.down (by decide) (by decide))

noncomputable def F_r184 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 4), (31, 1)]
noncomputable def V_r184 : PLift (RootS F_r184 F_r184 (IV F_r184) = true) := ⟨by decide +kernel⟩
noncomputable def c_w184 : PLift (GW 3 F_r184 41 0 (IV F_r184) [] = true) := ⟨by decide +kernel⟩
private lemma n184 (hP : PatsOK PATS) : Ext F_r184 41 0 3 :=
  (runS hP V_r184.down c_w184.down (by decide) (by decide))

noncomputable def F_r185 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 4), (31, 2)]
noncomputable def G_r185 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r185 : PLift (RootS F_r185 G_r185 (IV G_r185) = true) := ⟨by decide +kernel⟩
noncomputable def c_w185 : PLift (GW 3 F_r185 41 0 (IV G_r185) [] = true) := ⟨by decide +kernel⟩
private lemma n185 (hP : PatsOK PATS) : Ext F_r185 41 0 3 :=
  (runS hP V_r185.down c_w185.down (by decide) (by decide))

noncomputable def F_r186 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 5), (31, 1)]
noncomputable def V_r186 : PLift (RootS F_r186 F_r186 (IV F_r186) = true) := ⟨by decide +kernel⟩
noncomputable def c_w186 : PLift (GW 3 F_r186 41 0 (IV F_r186) [] = true) := ⟨by decide +kernel⟩
private lemma n186 (hP : PatsOK PATS) : Ext F_r186 41 0 3 :=
  (runS hP V_r186.down c_w186.down (by decide) (by decide))

noncomputable def F_r187 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 5), (31, 2)]
noncomputable def G_r187 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r187 : PLift (RootS F_r187 G_r187 (IV G_r187) = true) := ⟨by decide +kernel⟩
noncomputable def c_w187 : PLift (GW 3 F_r187 41 0 (IV G_r187) [] = true) := ⟨by decide +kernel⟩
private lemma n187 (hP : PatsOK PATS) : Ext F_r187 41 0 3 :=
  (runS hP V_r187.down c_w187.down (by decide) (by decide))

noncomputable def F_r188 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 6), (31, 1)]
noncomputable def G_r188 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 5), (31, 1)]
noncomputable def V_r188 : PLift (RootS F_r188 G_r188 (IV G_r188) = true) := ⟨by decide +kernel⟩
noncomputable def c_w188 : PLift (GW 3 F_r188 41 0 (IV G_r188) [] = true) := ⟨by decide +kernel⟩
private lemma n188 (hP : PatsOK PATS) : Ext F_r188 41 0 3 :=
  (runS hP V_r188.down c_w188.down (by decide) (by decide))

noncomputable def F_r189 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 1), (31, 1)]
noncomputable def V_r189 : PLift (RootS F_r189 F_r189 (IV F_r189) = true) := ⟨by decide +kernel⟩
noncomputable def c_w189 : PLift (GW 3 F_r189 41 0 (IV F_r189) [] = true) := ⟨by decide +kernel⟩
private lemma n189 (hP : PatsOK PATS) : Ext F_r189 41 0 3 :=
  (runS hP V_r189.down c_w189.down (by decide) (by decide))

noncomputable def F_r190 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 1), (31, 2)]
noncomputable def V_r190 : PLift (RootS F_r190 F_r190 (IV F_r190) = true) := ⟨by decide +kernel⟩
noncomputable def c_w190 : PLift (GW 3 F_r190 41 0 (IV F_r190) [] = true) := ⟨by decide +kernel⟩
private lemma n190 (hP : PatsOK PATS) : Ext F_r190 41 0 3 :=
  (runS hP V_r190.down c_w190.down (by decide) (by decide))

noncomputable def F_r191 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 1), (31, 3)]
noncomputable def V_r191 : PLift (RootS F_r191 F_r191 (IV F_r191) = true) := ⟨by decide +kernel⟩
noncomputable def c_w191 : PLift (GW 3 F_r191 41 0 (IV F_r191) [] = true) := ⟨by decide +kernel⟩
private lemma n191 (hP : PatsOK PATS) : Ext F_r191 41 0 3 :=
  (runS hP V_r191.down c_w191.down (by decide) (by decide))

noncomputable def F_r192 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 1), (31, 4)]
noncomputable def V_r192 : PLift (RootS F_r192 F_r192 (IV F_r192) = true) := ⟨by decide +kernel⟩
noncomputable def c_w192 : PLift (GW 3 F_r192 41 0 (IV F_r192) [] = true) := ⟨by decide +kernel⟩
private lemma n192 (hP : PatsOK PATS) : Ext F_r192 41 0 3 :=
  (runS hP V_r192.down c_w192.down (by decide) (by decide))

noncomputable def F_r193 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 2), (31, 1)]
noncomputable def V_r193 : PLift (RootS F_r193 F_r193 (IV F_r193) = true) := ⟨by decide +kernel⟩
noncomputable def c_w193 : PLift (GW 3 F_r193 41 0 (IV F_r193) [] = true) := ⟨by decide +kernel⟩
private lemma n193 (hP : PatsOK PATS) : Ext F_r193 41 0 3 :=
  (runS hP V_r193.down c_w193.down (by decide) (by decide))

noncomputable def F_r194 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 2), (31, 2)]
noncomputable def V_r194 : PLift (RootS F_r194 F_r194 (IV F_r194) = true) := ⟨by decide +kernel⟩
noncomputable def c_w194 : PLift (GW 3 F_r194 41 0 (IV F_r194) [] = true) := ⟨by decide +kernel⟩
private lemma n194 (hP : PatsOK PATS) : Ext F_r194 41 0 3 :=
  (runS hP V_r194.down c_w194.down (by decide) (by decide))

noncomputable def F_r195 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 2), (31, 3)]
noncomputable def G_r195 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 3)]
noncomputable def V_r195 : PLift (RootS F_r195 G_r195 (IV G_r195) = true) := ⟨by decide +kernel⟩
noncomputable def c_w195 : PLift (GW 3 F_r195 41 0 (IV G_r195) [] = true) := ⟨by decide +kernel⟩
private lemma n195 (hP : PatsOK PATS) : Ext F_r195 41 0 3 :=
  (runS hP V_r195.down c_w195.down (by decide) (by decide))

noncomputable def F_r196 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 3), (31, 1)]
noncomputable def V_r196 : PLift (RootS F_r196 F_r196 (IV F_r196) = true) := ⟨by decide +kernel⟩
noncomputable def c_w196 : PLift (GW 3 F_r196 41 0 (IV F_r196) [] = true) := ⟨by decide +kernel⟩
private lemma n196 (hP : PatsOK PATS) : Ext F_r196 41 0 3 :=
  (runS hP V_r196.down c_w196.down (by decide) (by decide))

noncomputable def F_r197 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 3), (31, 2)]
noncomputable def G_r197 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r197 : PLift (RootS F_r197 G_r197 (IV G_r197) = true) := ⟨by decide +kernel⟩
noncomputable def c_w197 : PLift (GW 3 F_r197 41 0 (IV G_r197) [] = true) := ⟨by decide +kernel⟩
private lemma n197 (hP : PatsOK PATS) : Ext F_r197 41 0 3 :=
  (runS hP V_r197.down c_w197.down (by decide) (by decide))

noncomputable def F_r198 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 3), (31, 3)]
noncomputable def G_r198 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 3)]
noncomputable def V_r198 : PLift (RootS F_r198 G_r198 (IV G_r198) = true) := ⟨by decide +kernel⟩
noncomputable def c_w198 : PLift (GW 3 F_r198 41 0 (IV G_r198) [] = true) := ⟨by decide +kernel⟩
private lemma n198 (hP : PatsOK PATS) : Ext F_r198 41 0 3 :=
  (runS hP V_r198.down c_w198.down (by decide) (by decide))

noncomputable def F_r199 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 4), (31, 1)]
noncomputable def V_r199 : PLift (RootS F_r199 F_r199 (IV F_r199) = true) := ⟨by decide +kernel⟩
noncomputable def c_w199 : PLift (GW 3 F_r199 41 0 (IV F_r199) [] = true) := ⟨by decide +kernel⟩
private lemma n199 (hP : PatsOK PATS) : Ext F_r199 41 0 3 :=
  (runS hP V_r199.down c_w199.down (by decide) (by decide))

noncomputable def F_r200 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 4), (31, 2)]
noncomputable def G_r200 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r200 : PLift (RootS F_r200 G_r200 (IV G_r200) = true) := ⟨by decide +kernel⟩
noncomputable def c_w200 : PLift (GW 3 F_r200 41 0 (IV G_r200) [] = true) := ⟨by decide +kernel⟩
private lemma n200 (hP : PatsOK PATS) : Ext F_r200 41 0 3 :=
  (runS hP V_r200.down c_w200.down (by decide) (by decide))

noncomputable def F_r201 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 5), (31, 1)]
noncomputable def G_r201 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 4), (31, 1)]
noncomputable def V_r201 : PLift (RootS F_r201 G_r201 (IV G_r201) = true) := ⟨by decide +kernel⟩
noncomputable def c_w201 : PLift (GW 3 F_r201 41 0 (IV G_r201) [] = true) := ⟨by decide +kernel⟩
private lemma n201 (hP : PatsOK PATS) : Ext F_r201 41 0 3 :=
  (runS hP V_r201.down c_w201.down (by decide) (by decide))

noncomputable def F_r202 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 1), (31, 1)]
noncomputable def V_r202 : PLift (RootS F_r202 F_r202 (IV F_r202) = true) := ⟨by decide +kernel⟩
noncomputable def c_w202 : PLift (GW 3 F_r202 41 0 (IV F_r202) [] = true) := ⟨by decide +kernel⟩
private lemma n202 (hP : PatsOK PATS) : Ext F_r202 41 0 3 :=
  (runS hP V_r202.down c_w202.down (by decide) (by decide))

noncomputable def F_r203 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 1), (31, 2)]
noncomputable def V_r203 : PLift (RootS F_r203 F_r203 (IV F_r203) = true) := ⟨by decide +kernel⟩
noncomputable def c_w203 : PLift (GW 3 F_r203 41 0 (IV F_r203) [] = true) := ⟨by decide +kernel⟩
private lemma n203 (hP : PatsOK PATS) : Ext F_r203 41 0 3 :=
  (runS hP V_r203.down c_w203.down (by decide) (by decide))

noncomputable def F_r204 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 1), (31, 3)]
noncomputable def V_r204 : PLift (RootS F_r204 F_r204 (IV F_r204) = true) := ⟨by decide +kernel⟩
noncomputable def c_w204 : PLift (GW 3 F_r204 41 0 (IV F_r204) [] = true) := ⟨by decide +kernel⟩
private lemma n204 (hP : PatsOK PATS) : Ext F_r204 41 0 3 :=
  (runS hP V_r204.down c_w204.down (by decide) (by decide))

noncomputable def F_r205 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 1), (31, 4)]
noncomputable def G_r205 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 1), (31, 4)]
noncomputable def V_r205 : PLift (RootS F_r205 G_r205 (IV G_r205) = true) := ⟨by decide +kernel⟩
noncomputable def c_w205 : PLift (GW 3 F_r205 41 0 (IV G_r205) [] = true) := ⟨by decide +kernel⟩
private lemma n205 (hP : PatsOK PATS) : Ext F_r205 41 0 3 :=
  (runS hP V_r205.down c_w205.down (by decide) (by decide))

noncomputable def F_r206 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 2), (31, 1)]
noncomputable def V_r206 : PLift (RootS F_r206 F_r206 (IV F_r206) = true) := ⟨by decide +kernel⟩
noncomputable def c_w206 : PLift (GW 3 F_r206 41 0 (IV F_r206) [] = true) := ⟨by decide +kernel⟩
private lemma n206 (hP : PatsOK PATS) : Ext F_r206 41 0 3 :=
  (runS hP V_r206.down c_w206.down (by decide) (by decide))

noncomputable def F_r207 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 2), (31, 2)]
noncomputable def V_r207 : PLift (RootS F_r207 F_r207 (IV F_r207) = true) := ⟨by decide +kernel⟩
noncomputable def c_w207 : PLift (GW 3 F_r207 41 0 (IV F_r207) [] = true) := ⟨by decide +kernel⟩
private lemma n207 (hP : PatsOK PATS) : Ext F_r207 41 0 3 :=
  (runS hP V_r207.down c_w207.down (by decide) (by decide))

noncomputable def F_r208 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 2), (31, 3)]
noncomputable def G_r208 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 3)]
noncomputable def V_r208 : PLift (RootS F_r208 G_r208 (IV G_r208) = true) := ⟨by decide +kernel⟩
noncomputable def c_w208 : PLift (GW 3 F_r208 41 0 (IV G_r208) [] = true) := ⟨by decide +kernel⟩
private lemma n208 (hP : PatsOK PATS) : Ext F_r208 41 0 3 :=
  (runS hP V_r208.down c_w208.down (by decide) (by decide))

noncomputable def F_r209 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 3), (31, 1)]
noncomputable def V_r209 : PLift (RootS F_r209 F_r209 (IV F_r209) = true) := ⟨by decide +kernel⟩
noncomputable def c_w209 : PLift (GW 3 F_r209 41 0 (IV F_r209) [] = true) := ⟨by decide +kernel⟩
private lemma n209 (hP : PatsOK PATS) : Ext F_r209 41 0 3 :=
  (runS hP V_r209.down c_w209.down (by decide) (by decide))

noncomputable def F_r210 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 3), (31, 2)]
noncomputable def G_r210 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r210 : PLift (RootS F_r210 G_r210 (IV G_r210) = true) := ⟨by decide +kernel⟩
noncomputable def c_w210 : PLift (GW 3 F_r210 41 0 (IV G_r210) [] = true) := ⟨by decide +kernel⟩
private lemma n210 (hP : PatsOK PATS) : Ext F_r210 41 0 3 :=
  (runS hP V_r210.down c_w210.down (by decide) (by decide))

noncomputable def F_r211 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 4), (31, 1)]
noncomputable def G_r211 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 4), (23, 4), (31, 1)]
noncomputable def V_r211 : PLift (RootS F_r211 G_r211 (IV G_r211) = true) := ⟨by decide +kernel⟩
noncomputable def c_w211 : PLift (GW 3 F_r211 41 0 (IV G_r211) [] = true) := ⟨by decide +kernel⟩
private lemma n211 (hP : PatsOK PATS) : Ext F_r211 41 0 3 :=
  (runS hP V_r211.down c_w211.down (by decide) (by decide))

noncomputable def F_r212 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 6), (23, 1), (31, 1)]
noncomputable def V_r212 : PLift (RootS F_r212 F_r212 (IV F_r212) = true) := ⟨by decide +kernel⟩
noncomputable def c_w212 : PLift (GW 3 F_r212 41 0 (IV F_r212) [] = true) := ⟨by decide +kernel⟩
private lemma n212 (hP : PatsOK PATS) : Ext F_r212 41 0 3 :=
  (runS hP V_r212.down c_w212.down (by decide) (by decide))

noncomputable def F_r213 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 6), (23, 1), (31, 2)]
noncomputable def V_r213 : PLift (RootS F_r213 F_r213 (IV F_r213) = true) := ⟨by decide +kernel⟩
noncomputable def c_w213 : PLift (GW 3 F_r213 41 0 (IV F_r213) [] = true) := ⟨by decide +kernel⟩
private lemma n213 (hP : PatsOK PATS) : Ext F_r213 41 0 3 :=
  (runS hP V_r213.down c_w213.down (by decide) (by decide))

noncomputable def F_r214 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 6), (23, 1), (31, 3)]
noncomputable def G_r214 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 1), (31, 3)]
noncomputable def V_r214 : PLift (RootS F_r214 G_r214 (IV G_r214) = true) := ⟨by decide +kernel⟩
noncomputable def c_w214 : PLift (GW 3 F_r214 41 0 (IV G_r214) [] = true) := ⟨by decide +kernel⟩
private lemma n214 (hP : PatsOK PATS) : Ext F_r214 41 0 3 :=
  (runS hP V_r214.down c_w214.down (by decide) (by decide))

noncomputable def F_r215 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 6), (23, 2), (31, 1)]
noncomputable def V_r215 : PLift (RootS F_r215 F_r215 (IV F_r215) = true) := ⟨by decide +kernel⟩
noncomputable def c_w215 : PLift (GW 3 F_r215 41 0 (IV F_r215) [] = true) := ⟨by decide +kernel⟩
private lemma n215 (hP : PatsOK PATS) : Ext F_r215 41 0 3 :=
  (runS hP V_r215.down c_w215.down (by decide) (by decide))

noncomputable def F_r216 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 6), (23, 2), (31, 2)]
noncomputable def G_r216 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 2), (31, 2)]
noncomputable def V_r216 : PLift (RootS F_r216 G_r216 (IV G_r216) = true) := ⟨by decide +kernel⟩
noncomputable def c_w216 : PLift (GW 3 F_r216 41 0 (IV G_r216) [] = true) := ⟨by decide +kernel⟩
private lemma n216 (hP : PatsOK PATS) : Ext F_r216 41 0 3 :=
  (runS hP V_r216.down c_w216.down (by decide) (by decide))

noncomputable def F_r217 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 6), (23, 3), (31, 1)]
noncomputable def G_r217 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 5), (23, 3), (31, 1)]
noncomputable def V_r217 : PLift (RootS F_r217 G_r217 (IV G_r217) = true) := ⟨by decide +kernel⟩
noncomputable def c_w217 : PLift (GW 3 F_r217 41 0 (IV G_r217) [] = true) := ⟨by decide +kernel⟩
private lemma n217 (hP : PatsOK PATS) : Ext F_r217 41 0 3 :=
  (runS hP V_r217.down c_w217.down (by decide) (by decide))

noncomputable def F_r218 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 7), (23, 1), (31, 1)]
noncomputable def V_r218 : PLift (RootS F_r218 F_r218 (IV F_r218) = true) := ⟨by decide +kernel⟩
noncomputable def c_w218 : PLift (GW 3 F_r218 41 0 (IV F_r218) [] = true) := ⟨by decide +kernel⟩
private lemma n218 (hP : PatsOK PATS) : Ext F_r218 41 0 3 :=
  (runS hP V_r218.down c_w218.down (by decide) (by decide))

noncomputable def F_r219 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 7), (23, 1), (31, 2)]
noncomputable def V_r219 : PLift (RootS F_r219 F_r219 (IV F_r219) = true) := ⟨by decide +kernel⟩
noncomputable def c_w219 : PLift (GW 3 F_r219 41 0 (IV F_r219) [] = true) := ⟨by decide +kernel⟩
private lemma n219 (hP : PatsOK PATS) : Ext F_r219 41 0 3 :=
  (runS hP V_r219.down c_w219.down (by decide) (by decide))

noncomputable def F_r220 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 7), (23, 2), (31, 1)]
noncomputable def V_r220 : PLift (RootS F_r220 F_r220 (IV F_r220) = true) := ⟨by decide +kernel⟩
noncomputable def c_w220 : PLift (GW 3 F_r220 41 0 (IV F_r220) [] = true) := ⟨by decide +kernel⟩
private lemma n220 (hP : PatsOK PATS) : Ext F_r220 41 0 3 :=
  (runS hP V_r220.down c_w220.down (by decide) (by decide))

noncomputable def F_r221 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 8), (23, 1), (31, 1)]
noncomputable def V_r221 : PLift (RootS F_r221 F_r221 (IV F_r221) = true) := ⟨by decide +kernel⟩
noncomputable def c_w221 : PLift (GW 3 F_r221 41 0 (IV F_r221) [] = true) := ⟨by decide +kernel⟩
private lemma n221 (hP : PatsOK PATS) : Ext F_r221 41 0 3 :=
  (runS hP V_r221.down c_w221.down (by decide) (by decide))

noncomputable def F_r222 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r222 : PLift (RootS F_r222 F_r222 (IV F_r222) = true) := ⟨by decide +kernel⟩
noncomputable def c_w222 : PLift (GW 3 F_r222 41 0 (IV F_r222) [] = true) := ⟨by decide +kernel⟩
private lemma n222 (hP : PatsOK PATS) : Ext F_r222 41 0 3 :=
  (runS hP V_r222.down c_w222.down (by decide) (by decide))

noncomputable def F_r223 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r223 : PLift (RootS F_r223 F_r223 (IV F_r223) = true) := ⟨by decide +kernel⟩
noncomputable def c_w223 : PLift (GW 3 F_r223 41 0 (IV F_r223) [] = true) := ⟨by decide +kernel⟩
private lemma n223 (hP : PatsOK PATS) : Ext F_r223 41 0 3 :=
  (runS hP V_r223.down c_w223.down (by decide) (by decide))

noncomputable def F_r224 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 3)]
noncomputable def V_r224 : PLift (RootS F_r224 F_r224 (IV F_r224) = true) := ⟨by decide +kernel⟩
noncomputable def c_w224 : PLift (GW 3 F_r224 41 0 (IV F_r224) [] = true) := ⟨by decide +kernel⟩
private lemma n224 (hP : PatsOK PATS) : Ext F_r224 41 0 3 :=
  (runS hP V_r224.down c_w224.down (by decide) (by decide))

noncomputable def F_r225 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 4)]
noncomputable def V_r225 : PLift (RootS F_r225 F_r225 (IV F_r225) = true) := ⟨by decide +kernel⟩
noncomputable def c_w225 : PLift (GW 3 F_r225 41 0 (IV F_r225) [] = true) := ⟨by decide +kernel⟩
private lemma n225 (hP : PatsOK PATS) : Ext F_r225 41 0 3 :=
  (runS hP V_r225.down c_w225.down (by decide) (by decide))

noncomputable def F_r226 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 5)]
noncomputable def V_r226 : PLift (RootS F_r226 F_r226 (IV F_r226) = true) := ⟨by decide +kernel⟩
noncomputable def c_w226 : PLift (GW 3 F_r226 41 0 (IV F_r226) [] = true) := ⟨by decide +kernel⟩
private lemma n226 (hP : PatsOK PATS) : Ext F_r226 41 0 3 :=
  (runS hP V_r226.down c_w226.down (by decide) (by decide))

noncomputable def F_r227 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 6)]
noncomputable def V_r227 : PLift (RootS F_r227 F_r227 (IV F_r227) = true) := ⟨by decide +kernel⟩
noncomputable def c_w227 : PLift (GW 3 F_r227 41 0 (IV F_r227) [] = true) := ⟨by decide +kernel⟩
private lemma n227 (hP : PatsOK PATS) : Ext F_r227 41 0 3 :=
  (runS hP V_r227.down c_w227.down (by decide) (by decide))

noncomputable def F_r228 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r228 : PLift (RootS F_r228 F_r228 (IV F_r228) = true) := ⟨by decide +kernel⟩
noncomputable def c_w228 : PLift (GW 3 F_r228 41 0 (IV F_r228) [] = true) := ⟨by decide +kernel⟩
private lemma n228 (hP : PatsOK PATS) : Ext F_r228 41 0 3 :=
  (runS hP V_r228.down c_w228.down (by decide) (by decide))

noncomputable def F_r229 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 2), (31, 2)]
noncomputable def V_r229 : PLift (RootS F_r229 F_r229 (IV F_r229) = true) := ⟨by decide +kernel⟩
noncomputable def c_w229 : PLift (GW 3 F_r229 41 0 (IV F_r229) [] = true) := ⟨by decide +kernel⟩
private lemma n229 (hP : PatsOK PATS) : Ext F_r229 41 0 3 :=
  (runS hP V_r229.down c_w229.down (by decide) (by decide))

noncomputable def F_r230 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 2), (31, 3)]
noncomputable def V_r230 : PLift (RootS F_r230 F_r230 (IV F_r230) = true) := ⟨by decide +kernel⟩
noncomputable def c_w230 : PLift (GW 3 F_r230 41 0 (IV F_r230) [] = true) := ⟨by decide +kernel⟩
private lemma n230 (hP : PatsOK PATS) : Ext F_r230 41 0 3 :=
  (runS hP V_r230.down c_w230.down (by decide) (by decide))

noncomputable def F_r231 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 2), (31, 4)]
noncomputable def V_r231 : PLift (RootS F_r231 F_r231 (IV F_r231) = true) := ⟨by decide +kernel⟩
noncomputable def c_w231 : PLift (GW 3 F_r231 41 0 (IV F_r231) [] = true) := ⟨by decide +kernel⟩
private lemma n231 (hP : PatsOK PATS) : Ext F_r231 41 0 3 :=
  (runS hP V_r231.down c_w231.down (by decide) (by decide))

noncomputable def F_r232 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 2), (31, 5)]
noncomputable def V_r232 : PLift (RootS F_r232 F_r232 (IV F_r232) = true) := ⟨by decide +kernel⟩
noncomputable def c_w232 : PLift (GW 3 F_r232 41 0 (IV F_r232) [] = true) := ⟨by decide +kernel⟩
private lemma n232 (hP : PatsOK PATS) : Ext F_r232 41 0 3 :=
  (runS hP V_r232.down c_w232.down (by decide) (by decide))

noncomputable def F_r233 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 1)]
noncomputable def V_r233 : PLift (RootS F_r233 F_r233 (IV F_r233) = true) := ⟨by decide +kernel⟩
noncomputable def c_w233 : PLift (GW 3 F_r233 41 0 (IV F_r233) [] = true) := ⟨by decide +kernel⟩
private lemma n233 (hP : PatsOK PATS) : Ext F_r233 41 0 3 :=
  (runS hP V_r233.down c_w233.down (by decide) (by decide))

noncomputable def F_r234 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 2)]
noncomputable def V_r234 : PLift (RootS F_r234 F_r234 (IV F_r234) = true) := ⟨by decide +kernel⟩
noncomputable def c_w234 : PLift (GW 3 F_r234 41 0 (IV F_r234) [] = true) := ⟨by decide +kernel⟩
private lemma n234 (hP : PatsOK PATS) : Ext F_r234 41 0 3 :=
  (runS hP V_r234.down c_w234.down (by decide) (by decide))

noncomputable def F_r235 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 3)]
noncomputable def V_r235 : PLift (RootS F_r235 F_r235 (IV F_r235) = true) := ⟨by decide +kernel⟩
noncomputable def c_w235 : PLift (GW 3 F_r235 41 0 (IV F_r235) [] = true) := ⟨by decide +kernel⟩
private lemma n235 (hP : PatsOK PATS) : Ext F_r235 41 0 3 :=
  (runS hP V_r235.down c_w235.down (by decide) (by decide))

noncomputable def F_r236 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 4)]
noncomputable def V_r236 : PLift (RootS F_r236 F_r236 (IV F_r236) = true) := ⟨by decide +kernel⟩
noncomputable def c_w236 : PLift (GW 3 F_r236 41 0 (IV F_r236) [] = true) := ⟨by decide +kernel⟩
private lemma n236 (hP : PatsOK PATS) : Ext F_r236 41 0 3 :=
  (runS hP V_r236.down c_w236.down (by decide) (by decide))

noncomputable def F_r237 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 5)]
noncomputable def G_r237 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 1), (23, 3), (31, 5)]
noncomputable def V_r237 : PLift (RootS F_r237 G_r237 (IV G_r237) = true) := ⟨by decide +kernel⟩
noncomputable def c_w237 : PLift (GW 3 F_r237 41 0 (IV G_r237) [] = true) := ⟨by decide +kernel⟩
private lemma n237 (hP : PatsOK PATS) : Ext F_r237 41 0 3 :=
  (runS hP V_r237.down c_w237.down (by decide) (by decide))

noncomputable def F_r238 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 4), (31, 1)]
noncomputable def V_r238 : PLift (RootS F_r238 F_r238 (IV F_r238) = true) := ⟨by decide +kernel⟩
noncomputable def c_w238 : PLift (GW 3 F_r238 41 0 (IV F_r238) [] = true) := ⟨by decide +kernel⟩
private lemma n238 (hP : PatsOK PATS) : Ext F_r238 41 0 3 :=
  (runS hP V_r238.down c_w238.down (by decide) (by decide))

noncomputable def F_r239 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 4), (31, 2)]
noncomputable def V_r239 : PLift (RootS F_r239 F_r239 (IV F_r239) = true) := ⟨by decide +kernel⟩
noncomputable def c_w239 : PLift (GW 3 F_r239 41 0 (IV F_r239) [] = true) := ⟨by decide +kernel⟩
private lemma n239 (hP : PatsOK PATS) : Ext F_r239 41 0 3 :=
  (runS hP V_r239.down c_w239.down (by decide) (by decide))

noncomputable def F_r240 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 4), (31, 3)]
noncomputable def V_r240 : PLift (RootS F_r240 F_r240 (IV F_r240) = true) := ⟨by decide +kernel⟩
noncomputable def c_w240 : PLift (GW 3 F_r240 41 0 (IV F_r240) [] = true) := ⟨by decide +kernel⟩
private lemma n240 (hP : PatsOK PATS) : Ext F_r240 41 0 3 :=
  (runS hP V_r240.down c_w240.down (by decide) (by decide))

noncomputable def F_r241 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 4), (31, 4)]
noncomputable def G_r241 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 4)]
noncomputable def V_r241 : PLift (RootS F_r241 G_r241 (IV G_r241) = true) := ⟨by decide +kernel⟩
noncomputable def c_w241 : PLift (GW 3 F_r241 41 0 (IV G_r241) [] = true) := ⟨by decide +kernel⟩
private lemma n241 (hP : PatsOK PATS) : Ext F_r241 41 0 3 :=
  (runS hP V_r241.down c_w241.down (by decide) (by decide))

noncomputable def F_r242 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 5), (31, 1)]
noncomputable def V_r242 : PLift (RootS F_r242 F_r242 (IV F_r242) = true) := ⟨by decide +kernel⟩
noncomputable def c_w242 : PLift (GW 3 F_r242 41 0 (IV F_r242) [] = true) := ⟨by decide +kernel⟩
private lemma n242 (hP : PatsOK PATS) : Ext F_r242 41 0 3 :=
  (runS hP V_r242.down c_w242.down (by decide) (by decide))

noncomputable def F_r243 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 5), (31, 2)]
noncomputable def V_r243 : PLift (RootS F_r243 F_r243 (IV F_r243) = true) := ⟨by decide +kernel⟩
noncomputable def c_w243 : PLift (GW 3 F_r243 41 0 (IV F_r243) [] = true) := ⟨by decide +kernel⟩
private lemma n243 (hP : PatsOK PATS) : Ext F_r243 41 0 3 :=
  (runS hP V_r243.down c_w243.down (by decide) (by decide))

noncomputable def F_r244 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 5), (31, 3)]
noncomputable def G_r244 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 4), (31, 3)]
noncomputable def V_r244 : PLift (RootS F_r244 G_r244 (IV G_r244) = true) := ⟨by decide +kernel⟩
noncomputable def c_w244 : PLift (GW 3 F_r244 41 0 (IV G_r244) [] = true) := ⟨by decide +kernel⟩
private lemma n244 (hP : PatsOK PATS) : Ext F_r244 41 0 3 :=
  (runS hP V_r244.down c_w244.down (by decide) (by decide))

noncomputable def F_r245 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 6), (31, 1)]
noncomputable def V_r245 : PLift (RootS F_r245 F_r245 (IV F_r245) = true) := ⟨by decide +kernel⟩
noncomputable def c_w245 : PLift (GW 3 F_r245 41 0 (IV F_r245) [] = true) := ⟨by decide +kernel⟩
private lemma n245 (hP : PatsOK PATS) : Ext F_r245 41 0 3 :=
  (runS hP V_r245.down c_w245.down (by decide) (by decide))

noncomputable def F_r246 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 6), (31, 2)]
noncomputable def V_r246 : PLift (RootS F_r246 F_r246 (IV F_r246) = true) := ⟨by decide +kernel⟩
noncomputable def c_w246 : PLift (GW 3 F_r246 41 0 (IV F_r246) [] = true) := ⟨by decide +kernel⟩
private lemma n246 (hP : PatsOK PATS) : Ext F_r246 41 0 3 :=
  (runS hP V_r246.down c_w246.down (by decide) (by decide))

noncomputable def F_r247 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 7), (31, 1)]
noncomputable def V_r247 : PLift (RootS F_r247 F_r247 (IV F_r247) = true) := ⟨by decide +kernel⟩
noncomputable def c_w247 : PLift (GW 3 F_r247 41 0 (IV F_r247) [] = true) := ⟨by decide +kernel⟩
private lemma n247 (hP : PatsOK PATS) : Ext F_r247 41 0 3 :=
  (runS hP V_r247.down c_w247.down (by decide) (by decide))

noncomputable def F_r248 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r248 : PLift (RootS F_r248 F_r248 (IV F_r248) = true) := ⟨by decide +kernel⟩
noncomputable def c_w248 : PLift (GW 3 F_r248 41 0 (IV F_r248) [[898, 834, 624, 254, 7, 3]] = true) := ⟨by decide +kernel⟩
private lemma n248 (hP : PatsOK PATS) : Ext F_r248 41 0 3 :=
  (runS hP V_r248.down c_w248.down (by decide) (by decide))

noncomputable def F_r249 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 2)]
noncomputable def V_r249 : PLift (RootS F_r249 F_r249 (IV F_r249) = true) := ⟨by decide +kernel⟩
noncomputable def c_w249 : PLift (GW 3 F_r249 41 0 (IV F_r249) [] = true) := ⟨by decide +kernel⟩
private lemma n249 (hP : PatsOK PATS) : Ext F_r249 41 0 3 :=
  (runS hP V_r249.down c_w249.down (by decide) (by decide))

noncomputable def F_r250 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 3)]
noncomputable def V_r250 : PLift (RootS F_r250 F_r250 (IV F_r250) = true) := ⟨by decide +kernel⟩
noncomputable def c_w250 : PLift (GW 3 F_r250 41 0 (IV F_r250) [] = true) := ⟨by decide +kernel⟩
private lemma n250 (hP : PatsOK PATS) : Ext F_r250 41 0 3 :=
  (runS hP V_r250.down c_w250.down (by decide) (by decide))

noncomputable def F_r251 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 4)]
noncomputable def V_r251 : PLift (RootS F_r251 F_r251 (IV F_r251) = true) := ⟨by decide +kernel⟩
noncomputable def c_w251 : PLift (GW 3 F_r251 41 0 (IV F_r251) [] = true) := ⟨by decide +kernel⟩
private lemma n251 (hP : PatsOK PATS) : Ext F_r251 41 0 3 :=
  (runS hP V_r251.down c_w251.down (by decide) (by decide))

noncomputable def F_r252 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 5)]
noncomputable def V_r252 : PLift (RootS F_r252 F_r252 (IV F_r252) = true) := ⟨by decide +kernel⟩
noncomputable def c_w252 : PLift (GW 3 F_r252 41 0 (IV F_r252) [] = true) := ⟨by decide +kernel⟩
private lemma n252 (hP : PatsOK PATS) : Ext F_r252 41 0 3 :=
  (runS hP V_r252.down c_w252.down (by decide) (by decide))

noncomputable def F_r253 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 6)]
noncomputable def V_r253 : PLift (RootS F_r253 F_r253 (IV F_r253) = true) := ⟨by decide +kernel⟩
noncomputable def c_w253 : PLift (GW 3 F_r253 41 0 (IV F_r253) [] = true) := ⟨by decide +kernel⟩
private lemma n253 (hP : PatsOK PATS) : Ext F_r253 41 0 3 :=
  (runS hP V_r253.down c_w253.down (by decide) (by decide))

noncomputable def F_r254 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 2), (31, 1)]
noncomputable def V_r254 : PLift (RootS F_r254 F_r254 (IV F_r254) = true) := ⟨by decide +kernel⟩
noncomputable def c_w254 : PLift (GW 3 F_r254 41 0 (IV F_r254) [] = true) := ⟨by decide +kernel⟩
private lemma n254 (hP : PatsOK PATS) : Ext F_r254 41 0 3 :=
  (runS hP V_r254.down c_w254.down (by decide) (by decide))

noncomputable def F_r255 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 2), (31, 2)]
noncomputable def V_r255 : PLift (RootS F_r255 F_r255 (IV F_r255) = true) := ⟨by decide +kernel⟩
noncomputable def c_w255 : PLift (GW 3 F_r255 41 0 (IV F_r255) [] = true) := ⟨by decide +kernel⟩
private lemma n255 (hP : PatsOK PATS) : Ext F_r255 41 0 3 :=
  (runS hP V_r255.down c_w255.down (by decide) (by decide))

noncomputable def F_r256 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 2), (31, 3)]
noncomputable def V_r256 : PLift (RootS F_r256 F_r256 (IV F_r256) = true) := ⟨by decide +kernel⟩
noncomputable def c_w256 : PLift (GW 3 F_r256 41 0 (IV F_r256) [] = true) := ⟨by decide +kernel⟩
private lemma n256 (hP : PatsOK PATS) : Ext F_r256 41 0 3 :=
  (runS hP V_r256.down c_w256.down (by decide) (by decide))

noncomputable def F_r257 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 2), (31, 4)]
noncomputable def G_r257 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 4)]
noncomputable def V_r257 : PLift (RootS F_r257 G_r257 (IV G_r257) = true) := ⟨by decide +kernel⟩
noncomputable def c_w257 : PLift (GW 3 F_r257 41 0 (IV G_r257) [] = true) := ⟨by decide +kernel⟩
private lemma n257 (hP : PatsOK PATS) : Ext F_r257 41 0 3 :=
  (runS hP V_r257.down c_w257.down (by decide) (by decide))

noncomputable def F_r258 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 2), (31, 5)]
noncomputable def G_r258 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 5)]
noncomputable def V_r258 : PLift (RootS F_r258 G_r258 (IV G_r258) = true) := ⟨by decide +kernel⟩
noncomputable def c_w258 : PLift (GW 3 F_r258 41 0 (IV G_r258) [] = true) := ⟨by decide +kernel⟩
private lemma n258 (hP : PatsOK PATS) : Ext F_r258 41 0 3 :=
  (runS hP V_r258.down c_w258.down (by decide) (by decide))

noncomputable def F_r259 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 3), (31, 1)]
noncomputable def V_r259 : PLift (RootS F_r259 F_r259 (IV F_r259) = true) := ⟨by decide +kernel⟩
noncomputable def c_w259 : PLift (GW 3 F_r259 41 0 (IV F_r259) [] = true) := ⟨by decide +kernel⟩
private lemma n259 (hP : PatsOK PATS) : Ext F_r259 41 0 3 :=
  (runS hP V_r259.down c_w259.down (by decide) (by decide))

noncomputable def F_r260 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 3), (31, 2)]
noncomputable def V_r260 : PLift (RootS F_r260 F_r260 (IV F_r260) = true) := ⟨by decide +kernel⟩
noncomputable def c_w260 : PLift (GW 3 F_r260 41 0 (IV F_r260) [] = true) := ⟨by decide +kernel⟩
private lemma n260 (hP : PatsOK PATS) : Ext F_r260 41 0 3 :=
  (runS hP V_r260.down c_w260.down (by decide) (by decide))

noncomputable def F_r261 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 3), (31, 3)]
noncomputable def G_r261 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 3)]
noncomputable def V_r261 : PLift (RootS F_r261 G_r261 (IV G_r261) = true) := ⟨by decide +kernel⟩
noncomputable def c_w261 : PLift (GW 3 F_r261 41 0 (IV G_r261) [] = true) := ⟨by decide +kernel⟩
private lemma n261 (hP : PatsOK PATS) : Ext F_r261 41 0 3 :=
  (runS hP V_r261.down c_w261.down (by decide) (by decide))

noncomputable def F_r262 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 3), (31, 4)]
noncomputable def G_r262 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 4)]
noncomputable def V_r262 : PLift (RootS F_r262 G_r262 (IV G_r262) = true) := ⟨by decide +kernel⟩
noncomputable def c_w262 : PLift (GW 3 F_r262 41 0 (IV G_r262) [] = true) := ⟨by decide +kernel⟩
private lemma n262 (hP : PatsOK PATS) : Ext F_r262 41 0 3 :=
  (runS hP V_r262.down c_w262.down (by decide) (by decide))

noncomputable def F_r263 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 4), (31, 1)]
noncomputable def V_r263 : PLift (RootS F_r263 F_r263 (IV F_r263) = true) := ⟨by decide +kernel⟩
noncomputable def c_w263 : PLift (GW 3 F_r263 41 0 (IV F_r263) [] = true) := ⟨by decide +kernel⟩
private lemma n263 (hP : PatsOK PATS) : Ext F_r263 41 0 3 :=
  (runS hP V_r263.down c_w263.down (by decide) (by decide))

noncomputable def F_r264 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 4), (31, 2)]
noncomputable def G_r264 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 3), (31, 2)]
noncomputable def V_r264 : PLift (RootS F_r264 G_r264 (IV G_r264) = true) := ⟨by decide +kernel⟩
noncomputable def c_w264 : PLift (GW 3 F_r264 41 0 (IV G_r264) [] = true) := ⟨by decide +kernel⟩
private lemma n264 (hP : PatsOK PATS) : Ext F_r264 41 0 3 :=
  (runS hP V_r264.down c_w264.down (by decide) (by decide))

noncomputable def F_r265 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 4), (31, 3)]
noncomputable def G_r265 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 3)]
noncomputable def V_r265 : PLift (RootS F_r265 G_r265 (IV G_r265) = true) := ⟨by decide +kernel⟩
noncomputable def c_w265 : PLift (GW 3 F_r265 41 0 (IV G_r265) [] = true) := ⟨by decide +kernel⟩
private lemma n265 (hP : PatsOK PATS) : Ext F_r265 41 0 3 :=
  (runS hP V_r265.down c_w265.down (by decide) (by decide))

noncomputable def F_r266 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 5), (31, 1)]
noncomputable def V_r266 : PLift (RootS F_r266 F_r266 (IV F_r266) = true) := ⟨by decide +kernel⟩
noncomputable def c_w266 : PLift (GW 3 F_r266 41 0 (IV F_r266) [] = true) := ⟨by decide +kernel⟩
private lemma n266 (hP : PatsOK PATS) : Ext F_r266 41 0 3 :=
  (runS hP V_r266.down c_w266.down (by decide) (by decide))

noncomputable def F_r267 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 5), (31, 2)]
noncomputable def G_r267 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 3), (31, 2)]
noncomputable def V_r267 : PLift (RootS F_r267 G_r267 (IV G_r267) = true) := ⟨by decide +kernel⟩
noncomputable def c_w267 : PLift (GW 3 F_r267 41 0 (IV G_r267) [] = true) := ⟨by decide +kernel⟩
private lemma n267 (hP : PatsOK PATS) : Ext F_r267 41 0 3 :=
  (runS hP V_r267.down c_w267.down (by decide) (by decide))

noncomputable def F_r268 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 6), (31, 1)]
noncomputable def V_r268 : PLift (RootS F_r268 F_r268 (IV F_r268) = true) := ⟨by decide +kernel⟩
noncomputable def c_w268 : PLift (GW 3 F_r268 41 0 (IV F_r268) [] = true) := ⟨by decide +kernel⟩
private lemma n268 (hP : PatsOK PATS) : Ext F_r268 41 0 3 :=
  (runS hP V_r268.down c_w268.down (by decide) (by decide))

noncomputable def F_r269 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 1)]
noncomputable def V_r269 : PLift (RootS F_r269 F_r269 (IV F_r269) = true) := ⟨by decide +kernel⟩
noncomputable def c_w269 : PLift (GW 3 F_r269 41 0 (IV F_r269) [] = true) := ⟨by decide +kernel⟩
private lemma n269 (hP : PatsOK PATS) : Ext F_r269 41 0 3 :=
  (runS hP V_r269.down c_w269.down (by decide) (by decide))

noncomputable def F_r270 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 2)]
noncomputable def V_r270 : PLift (RootS F_r270 F_r270 (IV F_r270) = true) := ⟨by decide +kernel⟩
noncomputable def c_w270 : PLift (GW 3 F_r270 41 0 (IV F_r270) [] = true) := ⟨by decide +kernel⟩
private lemma n270 (hP : PatsOK PATS) : Ext F_r270 41 0 3 :=
  (runS hP V_r270.down c_w270.down (by decide) (by decide))

noncomputable def F_r271 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 3)]
noncomputable def V_r271 : PLift (RootS F_r271 F_r271 (IV F_r271) = true) := ⟨by decide +kernel⟩
noncomputable def c_w271 : PLift (GW 3 F_r271 41 0 (IV F_r271) [] = true) := ⟨by decide +kernel⟩
private lemma n271 (hP : PatsOK PATS) : Ext F_r271 41 0 3 :=
  (runS hP V_r271.down c_w271.down (by decide) (by decide))

noncomputable def F_r272 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 4)]
noncomputable def V_r272 : PLift (RootS F_r272 F_r272 (IV F_r272) = true) := ⟨by decide +kernel⟩
noncomputable def c_w272 : PLift (GW 3 F_r272 41 0 (IV F_r272) [] = true) := ⟨by decide +kernel⟩
private lemma n272 (hP : PatsOK PATS) : Ext F_r272 41 0 3 :=
  (runS hP V_r272.down c_w272.down (by decide) (by decide))

noncomputable def F_r273 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 5)]
noncomputable def G_r273 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 1), (31, 5)]
noncomputable def V_r273 : PLift (RootS F_r273 G_r273 (IV G_r273) = true) := ⟨by decide +kernel⟩
noncomputable def c_w273 : PLift (GW 3 F_r273 41 0 (IV G_r273) [] = true) := ⟨by decide +kernel⟩
private lemma n273 (hP : PatsOK PATS) : Ext F_r273 41 0 3 :=
  (runS hP V_r273.down c_w273.down (by decide) (by decide))

noncomputable def F_r274 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 2), (31, 1)]
noncomputable def V_r274 : PLift (RootS F_r274 F_r274 (IV F_r274) = true) := ⟨by decide +kernel⟩
noncomputable def c_w274 : PLift (GW 3 F_r274 41 0 (IV F_r274) [] = true) := ⟨by decide +kernel⟩
private lemma n274 (hP : PatsOK PATS) : Ext F_r274 41 0 3 :=
  (runS hP V_r274.down c_w274.down (by decide) (by decide))

noncomputable def F_r275 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r275 : PLift (RootS F_r275 F_r275 (IV F_r275) = true) := ⟨by decide +kernel⟩
noncomputable def c_w275 : PLift (GW 3 F_r275 41 0 (IV F_r275) [] = true) := ⟨by decide +kernel⟩
private lemma n275 (hP : PatsOK PATS) : Ext F_r275 41 0 3 :=
  (runS hP V_r275.down c_w275.down (by decide) (by decide))

noncomputable def F_r276 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 2), (31, 3)]
noncomputable def G_r276 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 3)]
noncomputable def V_r276 : PLift (RootS F_r276 G_r276 (IV G_r276) = true) := ⟨by decide +kernel⟩
noncomputable def c_w276 : PLift (GW 3 F_r276 41 0 (IV G_r276) [] = true) := ⟨by decide +kernel⟩
private lemma n276 (hP : PatsOK PATS) : Ext F_r276 41 0 3 :=
  (runS hP V_r276.down c_w276.down (by decide) (by decide))

noncomputable def F_r277 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 2), (31, 4)]
noncomputable def G_r277 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 4)]
noncomputable def V_r277 : PLift (RootS F_r277 G_r277 (IV G_r277) = true) := ⟨by decide +kernel⟩
noncomputable def c_w277 : PLift (GW 3 F_r277 41 0 (IV G_r277) [] = true) := ⟨by decide +kernel⟩
private lemma n277 (hP : PatsOK PATS) : Ext F_r277 41 0 3 :=
  (runS hP V_r277.down c_w277.down (by decide) (by decide))

noncomputable def F_r278 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 3), (31, 1)]
noncomputable def V_r278 : PLift (RootS F_r278 F_r278 (IV F_r278) = true) := ⟨by decide +kernel⟩
noncomputable def c_w278 : PLift (GW 3 F_r278 41 0 (IV F_r278) [] = true) := ⟨by decide +kernel⟩
private lemma n278 (hP : PatsOK PATS) : Ext F_r278 41 0 3 :=
  (runS hP V_r278.down c_w278.down (by decide) (by decide))

noncomputable def F_r279 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 3), (31, 2)]
noncomputable def G_r279 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r279 : PLift (RootS F_r279 G_r279 (IV G_r279) = true) := ⟨by decide +kernel⟩
noncomputable def c_w279 : PLift (GW 3 F_r279 41 0 (IV G_r279) [] = true) := ⟨by decide +kernel⟩
private lemma n279 (hP : PatsOK PATS) : Ext F_r279 41 0 3 :=
  (runS hP V_r279.down c_w279.down (by decide) (by decide))

noncomputable def F_r280 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 3), (31, 3)]
noncomputable def G_r280 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 3)]
noncomputable def V_r280 : PLift (RootS F_r280 G_r280 (IV G_r280) = true) := ⟨by decide +kernel⟩
noncomputable def c_w280 : PLift (GW 3 F_r280 41 0 (IV G_r280) [] = true) := ⟨by decide +kernel⟩
private lemma n280 (hP : PatsOK PATS) : Ext F_r280 41 0 3 :=
  (runS hP V_r280.down c_w280.down (by decide) (by decide))

noncomputable def F_r281 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 4), (31, 1)]
noncomputable def V_r281 : PLift (RootS F_r281 F_r281 (IV F_r281) = true) := ⟨by decide +kernel⟩
noncomputable def c_w281 : PLift (GW 3 F_r281 41 0 (IV F_r281) [] = true) := ⟨by decide +kernel⟩
private lemma n281 (hP : PatsOK PATS) : Ext F_r281 41 0 3 :=
  (runS hP V_r281.down c_w281.down (by decide) (by decide))

noncomputable def F_r282 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 4), (31, 2)]
noncomputable def G_r282 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r282 : PLift (RootS F_r282 G_r282 (IV G_r282) = true) := ⟨by decide +kernel⟩
noncomputable def c_w282 : PLift (GW 3 F_r282 41 0 (IV G_r282) [] = true) := ⟨by decide +kernel⟩
private lemma n282 (hP : PatsOK PATS) : Ext F_r282 41 0 3 :=
  (runS hP V_r282.down c_w282.down (by decide) (by decide))

noncomputable def F_r283 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 5), (31, 1)]
noncomputable def G_r283 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 4), (31, 1)]
noncomputable def V_r283 : PLift (RootS F_r283 G_r283 (IV G_r283) = true) := ⟨by decide +kernel⟩
noncomputable def c_w283 : PLift (GW 3 F_r283 41 0 (IV G_r283) [] = true) := ⟨by decide +kernel⟩
private lemma n283 (hP : PatsOK PATS) : Ext F_r283 41 0 3 :=
  (runS hP V_r283.down c_w283.down (by decide) (by decide))

noncomputable def F_r284 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 1), (31, 1)]
noncomputable def V_r284 : PLift (RootS F_r284 F_r284 (IV F_r284) = true) := ⟨by decide +kernel⟩
noncomputable def c_w284 : PLift (GW 3 F_r284 41 0 (IV F_r284) [] = true) := ⟨by decide +kernel⟩
private lemma n284 (hP : PatsOK PATS) : Ext F_r284 41 0 3 :=
  (runS hP V_r284.down c_w284.down (by decide) (by decide))

noncomputable def F_r285 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 1), (31, 2)]
noncomputable def V_r285 : PLift (RootS F_r285 F_r285 (IV F_r285) = true) := ⟨by decide +kernel⟩
noncomputable def c_w285 : PLift (GW 3 F_r285 41 0 (IV F_r285) [] = true) := ⟨by decide +kernel⟩
private lemma n285 (hP : PatsOK PATS) : Ext F_r285 41 0 3 :=
  (runS hP V_r285.down c_w285.down (by decide) (by decide))

noncomputable def F_r286 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 1), (31, 3)]
noncomputable def V_r286 : PLift (RootS F_r286 F_r286 (IV F_r286) = true) := ⟨by decide +kernel⟩
noncomputable def c_w286 : PLift (GW 3 F_r286 41 0 (IV F_r286) [] = true) := ⟨by decide +kernel⟩
private lemma n286 (hP : PatsOK PATS) : Ext F_r286 41 0 3 :=
  (runS hP V_r286.down c_w286.down (by decide) (by decide))

noncomputable def F_r287 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 1), (31, 4)]
noncomputable def G_r287 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 4)]
noncomputable def V_r287 : PLift (RootS F_r287 G_r287 (IV G_r287) = true) := ⟨by decide +kernel⟩
noncomputable def c_w287 : PLift (GW 3 F_r287 41 0 (IV G_r287) [] = true) := ⟨by decide +kernel⟩
private lemma n287 (hP : PatsOK PATS) : Ext F_r287 41 0 3 :=
  (runS hP V_r287.down c_w287.down (by decide) (by decide))

noncomputable def F_r288 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 2), (31, 1)]
noncomputable def V_r288 : PLift (RootS F_r288 F_r288 (IV F_r288) = true) := ⟨by decide +kernel⟩
noncomputable def c_w288 : PLift (GW 3 F_r288 41 0 (IV F_r288) [] = true) := ⟨by decide +kernel⟩
private lemma n288 (hP : PatsOK PATS) : Ext F_r288 41 0 3 :=
  (runS hP V_r288.down c_w288.down (by decide) (by decide))

noncomputable def F_r289 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 2), (31, 2)]
noncomputable def G_r289 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r289 : PLift (RootS F_r289 G_r289 (IV G_r289) = true) := ⟨by decide +kernel⟩
noncomputable def c_w289 : PLift (GW 3 F_r289 41 0 (IV G_r289) [] = true) := ⟨by decide +kernel⟩
private lemma n289 (hP : PatsOK PATS) : Ext F_r289 41 0 3 :=
  (runS hP V_r289.down c_w289.down (by decide) (by decide))

noncomputable def F_r290 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 2), (31, 3)]
noncomputable def G_r290 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 3)]
noncomputable def V_r290 : PLift (RootS F_r290 G_r290 (IV G_r290) = true) := ⟨by decide +kernel⟩
noncomputable def c_w290 : PLift (GW 3 F_r290 41 0 (IV G_r290) [] = true) := ⟨by decide +kernel⟩
private lemma n290 (hP : PatsOK PATS) : Ext F_r290 41 0 3 :=
  (runS hP V_r290.down c_w290.down (by decide) (by decide))

noncomputable def F_r291 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 3), (31, 1)]
noncomputable def V_r291 : PLift (RootS F_r291 F_r291 (IV F_r291) = true) := ⟨by decide +kernel⟩
noncomputable def c_w291 : PLift (GW 3 F_r291 41 0 (IV F_r291) [] = true) := ⟨by decide +kernel⟩
private lemma n291 (hP : PatsOK PATS) : Ext F_r291 41 0 3 :=
  (runS hP V_r291.down c_w291.down (by decide) (by decide))

noncomputable def F_r292 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 3), (31, 2)]
noncomputable def G_r292 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r292 : PLift (RootS F_r292 G_r292 (IV G_r292) = true) := ⟨by decide +kernel⟩
noncomputable def c_w292 : PLift (GW 3 F_r292 41 0 (IV G_r292) [] = true) := ⟨by decide +kernel⟩
private lemma n292 (hP : PatsOK PATS) : Ext F_r292 41 0 3 :=
  (runS hP V_r292.down c_w292.down (by decide) (by decide))

noncomputable def F_r293 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 4), (31, 1)]
noncomputable def G_r293 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 3), (31, 1)]
noncomputable def V_r293 : PLift (RootS F_r293 G_r293 (IV G_r293) = true) := ⟨by decide +kernel⟩
noncomputable def c_w293 : PLift (GW 3 F_r293 41 0 (IV G_r293) [] = true) := ⟨by decide +kernel⟩
private lemma n293 (hP : PatsOK PATS) : Ext F_r293 41 0 3 :=
  (runS hP V_r293.down c_w293.down (by decide) (by decide))

noncomputable def F_r294 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 5), (23, 1), (31, 1)]
noncomputable def V_r294 : PLift (RootS F_r294 F_r294 (IV F_r294) = true) := ⟨by decide +kernel⟩
noncomputable def c_w294 : PLift (GW 3 F_r294 41 0 (IV F_r294) [] = true) := ⟨by decide +kernel⟩
private lemma n294 (hP : PatsOK PATS) : Ext F_r294 41 0 3 :=
  (runS hP V_r294.down c_w294.down (by decide) (by decide))

noncomputable def F_r295 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 5), (23, 1), (31, 2)]
noncomputable def V_r295 : PLift (RootS F_r295 F_r295 (IV F_r295) = true) := ⟨by decide +kernel⟩
noncomputable def c_w295 : PLift (GW 3 F_r295 41 0 (IV F_r295) [] = true) := ⟨by decide +kernel⟩
private lemma n295 (hP : PatsOK PATS) : Ext F_r295 41 0 3 :=
  (runS hP V_r295.down c_w295.down (by decide) (by decide))

noncomputable def F_r296 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 5), (23, 1), (31, 3)]
noncomputable def G_r296 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 1), (31, 3)]
noncomputable def V_r296 : PLift (RootS F_r296 G_r296 (IV G_r296) = true) := ⟨by decide +kernel⟩
noncomputable def c_w296 : PLift (GW 3 F_r296 41 0 (IV G_r296) [] = true) := ⟨by decide +kernel⟩
private lemma n296 (hP : PatsOK PATS) : Ext F_r296 41 0 3 :=
  (runS hP V_r296.down c_w296.down (by decide) (by decide))

noncomputable def F_r297 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 5), (23, 2), (31, 1)]
noncomputable def V_r297 : PLift (RootS F_r297 F_r297 (IV F_r297) = true) := ⟨by decide +kernel⟩
noncomputable def c_w297 : PLift (GW 3 F_r297 41 0 (IV F_r297) [] = true) := ⟨by decide +kernel⟩
private lemma n297 (hP : PatsOK PATS) : Ext F_r297 41 0 3 :=
  (runS hP V_r297.down c_w297.down (by decide) (by decide))

noncomputable def F_r298 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 5), (23, 2), (31, 2)]
noncomputable def G_r298 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r298 : PLift (RootS F_r298 G_r298 (IV G_r298) = true) := ⟨by decide +kernel⟩
noncomputable def c_w298 : PLift (GW 3 F_r298 41 0 (IV G_r298) [] = true) := ⟨by decide +kernel⟩
private lemma n298 (hP : PatsOK PATS) : Ext F_r298 41 0 3 :=
  (runS hP V_r298.down c_w298.down (by decide) (by decide))

noncomputable def F_r299 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 5), (23, 3), (31, 1)]
noncomputable def G_r299 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 3), (31, 1)]
noncomputable def V_r299 : PLift (RootS F_r299 G_r299 (IV G_r299) = true) := ⟨by decide +kernel⟩
noncomputable def c_w299 : PLift (GW 3 F_r299 41 0 (IV G_r299) [] = true) := ⟨by decide +kernel⟩
private lemma n299 (hP : PatsOK PATS) : Ext F_r299 41 0 3 :=
  (runS hP V_r299.down c_w299.down (by decide) (by decide))

noncomputable def F_r300 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 6), (23, 1), (31, 1)]
noncomputable def V_r300 : PLift (RootS F_r300 F_r300 (IV F_r300) = true) := ⟨by decide +kernel⟩
noncomputable def c_w300 : PLift (GW 3 F_r300 41 0 (IV F_r300) [] = true) := ⟨by decide +kernel⟩
private lemma n300 (hP : PatsOK PATS) : Ext F_r300 41 0 3 :=
  (runS hP V_r300.down c_w300.down (by decide) (by decide))

noncomputable def F_r301 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 6), (23, 1), (31, 2)]
noncomputable def V_r301 : PLift (RootS F_r301 F_r301 (IV F_r301) = true) := ⟨by decide +kernel⟩
noncomputable def c_w301 : PLift (GW 3 F_r301 41 0 (IV F_r301) [] = true) := ⟨by decide +kernel⟩
private lemma n301 (hP : PatsOK PATS) : Ext F_r301 41 0 3 :=
  (runS hP V_r301.down c_w301.down (by decide) (by decide))

noncomputable def F_r302 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 6), (23, 2), (31, 1)]
noncomputable def V_r302 : PLift (RootS F_r302 F_r302 (IV F_r302) = true) := ⟨by decide +kernel⟩
noncomputable def c_w302 : PLift (GW 3 F_r302 41 0 (IV F_r302) [] = true) := ⟨by decide +kernel⟩
private lemma n302 (hP : PatsOK PATS) : Ext F_r302 41 0 3 :=
  (runS hP V_r302.down c_w302.down (by decide) (by decide))

noncomputable def F_r303 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 7), (23, 1), (31, 1)]
noncomputable def V_r303 : PLift (RootS F_r303 F_r303 (IV F_r303) = true) := ⟨by decide +kernel⟩
noncomputable def c_w303 : PLift (GW 3 F_r303 41 0 (IV F_r303) [] = true) := ⟨by decide +kernel⟩
private lemma n303 (hP : PatsOK PATS) : Ext F_r303 41 0 3 :=
  (runS hP V_r303.down c_w303.down (by decide) (by decide))

noncomputable def F_r304 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 7), (23, 2), (31, 1)]
noncomputable def G_r304 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 6), (23, 2), (31, 1)]
noncomputable def V_r304 : PLift (RootS F_r304 G_r304 (IV G_r304) = true) := ⟨by decide +kernel⟩
noncomputable def c_w304 : PLift (GW 3 F_r304 41 0 (IV G_r304) [] = true) := ⟨by decide +kernel⟩
private lemma n304 (hP : PatsOK PATS) : Ext F_r304 41 0 3 :=
  (runS hP V_r304.down c_w304.down (by decide) (by decide))

noncomputable def F_r305 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 8), (23, 1), (31, 1)]
noncomputable def V_r305 : PLift (RootS F_r305 F_r305 (IV F_r305) = true) := ⟨by decide +kernel⟩
noncomputable def c_w305 : PLift (GW 3 F_r305 41 0 (IV F_r305) [] = true) := ⟨by decide +kernel⟩
private lemma n305 (hP : PatsOK PATS) : Ext F_r305 41 0 3 :=
  (runS hP V_r305.down c_w305.down (by decide) (by decide))

noncomputable def F_r306 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r306 : PLift (RootS F_r306 F_r306 (IV F_r306) = true) := ⟨by decide +kernel⟩
noncomputable def c_w306 : PLift (GW 3 F_r306 41 0 (IV F_r306) [] = true) := ⟨by decide +kernel⟩
private lemma n306 (hP : PatsOK PATS) : Ext F_r306 41 0 3 :=
  (runS hP V_r306.down c_w306.down (by decide) (by decide))

noncomputable def F_r307 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r307 : PLift (RootS F_r307 F_r307 (IV F_r307) = true) := ⟨by decide +kernel⟩
noncomputable def c_w307 : PLift (GW 3 F_r307 41 0 (IV F_r307) [] = true) := ⟨by decide +kernel⟩
private lemma n307 (hP : PatsOK PATS) : Ext F_r307 41 0 3 :=
  (runS hP V_r307.down c_w307.down (by decide) (by decide))

noncomputable def F_r308 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 3)]
noncomputable def V_r308 : PLift (RootS F_r308 F_r308 (IV F_r308) = true) := ⟨by decide +kernel⟩
noncomputable def c_w308 : PLift (GW 3 F_r308 41 0 (IV F_r308) [] = true) := ⟨by decide +kernel⟩
private lemma n308 (hP : PatsOK PATS) : Ext F_r308 41 0 3 :=
  (runS hP V_r308.down c_w308.down (by decide) (by decide))

noncomputable def F_r309 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 4)]
noncomputable def V_r309 : PLift (RootS F_r309 F_r309 (IV F_r309) = true) := ⟨by decide +kernel⟩
noncomputable def c_w309 : PLift (GW 3 F_r309 41 0 (IV F_r309) [] = true) := ⟨by decide +kernel⟩
private lemma n309 (hP : PatsOK PATS) : Ext F_r309 41 0 3 :=
  (runS hP V_r309.down c_w309.down (by decide) (by decide))

noncomputable def F_r310 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 5)]
noncomputable def V_r310 : PLift (RootS F_r310 F_r310 (IV F_r310) = true) := ⟨by decide +kernel⟩
noncomputable def c_w310 : PLift (GW 3 F_r310 41 0 (IV F_r310) [] = true) := ⟨by decide +kernel⟩
private lemma n310 (hP : PatsOK PATS) : Ext F_r310 41 0 3 :=
  (runS hP V_r310.down c_w310.down (by decide) (by decide))

noncomputable def F_r311 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 6)]
noncomputable def V_r311 : PLift (RootS F_r311 F_r311 (IV F_r311) = true) := ⟨by decide +kernel⟩
noncomputable def c_w311 : PLift (GW 3 F_r311 41 0 (IV F_r311) [] = true) := ⟨by decide +kernel⟩
private lemma n311 (hP : PatsOK PATS) : Ext F_r311 41 0 3 :=
  (runS hP V_r311.down c_w311.down (by decide) (by decide))

noncomputable def F_r312 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r312 : PLift (RootS F_r312 F_r312 (IV F_r312) = true) := ⟨by decide +kernel⟩
noncomputable def c_w312 : PLift (GW 3 F_r312 41 0 (IV F_r312) [] = true) := ⟨by decide +kernel⟩
private lemma n312 (hP : PatsOK PATS) : Ext F_r312 41 0 3 :=
  (runS hP V_r312.down c_w312.down (by decide) (by decide))

noncomputable def F_r313 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 2), (31, 2)]
noncomputable def V_r313 : PLift (RootS F_r313 F_r313 (IV F_r313) = true) := ⟨by decide +kernel⟩
noncomputable def c_w313 : PLift (GW 3 F_r313 41 0 (IV F_r313) [] = true) := ⟨by decide +kernel⟩
private lemma n313 (hP : PatsOK PATS) : Ext F_r313 41 0 3 :=
  (runS hP V_r313.down c_w313.down (by decide) (by decide))

noncomputable def F_r314 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 2), (31, 3)]
noncomputable def V_r314 : PLift (RootS F_r314 F_r314 (IV F_r314) = true) := ⟨by decide +kernel⟩
noncomputable def c_w314 : PLift (GW 3 F_r314 41 0 (IV F_r314) [] = true) := ⟨by decide +kernel⟩
private lemma n314 (hP : PatsOK PATS) : Ext F_r314 41 0 3 :=
  (runS hP V_r314.down c_w314.down (by decide) (by decide))

noncomputable def F_r315 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 2), (31, 4)]
noncomputable def V_r315 : PLift (RootS F_r315 F_r315 (IV F_r315) = true) := ⟨by decide +kernel⟩
noncomputable def c_w315 : PLift (GW 3 F_r315 41 0 (IV F_r315) [] = true) := ⟨by decide +kernel⟩
private lemma n315 (hP : PatsOK PATS) : Ext F_r315 41 0 3 :=
  (runS hP V_r315.down c_w315.down (by decide) (by decide))

noncomputable def F_r316 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 2), (31, 5)]
noncomputable def V_r316 : PLift (RootS F_r316 F_r316 (IV F_r316) = true) := ⟨by decide +kernel⟩
noncomputable def c_w316 : PLift (GW 3 F_r316 41 0 (IV F_r316) [] = true) := ⟨by decide +kernel⟩
private lemma n316 (hP : PatsOK PATS) : Ext F_r316 41 0 3 :=
  (runS hP V_r316.down c_w316.down (by decide) (by decide))

noncomputable def F_r317 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 3), (31, 1)]
noncomputable def V_r317 : PLift (RootS F_r317 F_r317 (IV F_r317) = true) := ⟨by decide +kernel⟩
noncomputable def c_w317 : PLift (GW 3 F_r317 41 0 (IV F_r317) [] = true) := ⟨by decide +kernel⟩
private lemma n317 (hP : PatsOK PATS) : Ext F_r317 41 0 3 :=
  (runS hP V_r317.down c_w317.down (by decide) (by decide))

noncomputable def F_r318 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 3), (31, 2)]
noncomputable def V_r318 : PLift (RootS F_r318 F_r318 (IV F_r318) = true) := ⟨by decide +kernel⟩
noncomputable def c_w318 : PLift (GW 3 F_r318 41 0 (IV F_r318) [] = true) := ⟨by decide +kernel⟩
private lemma n318 (hP : PatsOK PATS) : Ext F_r318 41 0 3 :=
  (runS hP V_r318.down c_w318.down (by decide) (by decide))

noncomputable def F_r319 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 3), (31, 3)]
noncomputable def V_r319 : PLift (RootS F_r319 F_r319 (IV F_r319) = true) := ⟨by decide +kernel⟩
noncomputable def c_w319 : PLift (GW 3 F_r319 41 0 (IV F_r319) [] = true) := ⟨by decide +kernel⟩
private lemma n319 (hP : PatsOK PATS) : Ext F_r319 41 0 3 :=
  (runS hP V_r319.down c_w319.down (by decide) (by decide))

noncomputable def F_r320 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 3), (31, 4)]
noncomputable def G_r320 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 4)]
noncomputable def V_r320 : PLift (RootS F_r320 G_r320 (IV G_r320) = true) := ⟨by decide +kernel⟩
noncomputable def c_w320 : PLift (GW 3 F_r320 41 0 (IV G_r320) [] = true) := ⟨by decide +kernel⟩
private lemma n320 (hP : PatsOK PATS) : Ext F_r320 41 0 3 :=
  (runS hP V_r320.down c_w320.down (by decide) (by decide))

noncomputable def F_r321 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 4), (31, 1)]
noncomputable def V_r321 : PLift (RootS F_r321 F_r321 (IV F_r321) = true) := ⟨by decide +kernel⟩
noncomputable def c_w321 : PLift (GW 3 F_r321 41 0 (IV F_r321) [] = true) := ⟨by decide +kernel⟩
private lemma n321 (hP : PatsOK PATS) : Ext F_r321 41 0 3 :=
  (runS hP V_r321.down c_w321.down (by decide) (by decide))

noncomputable def F_r322 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 4), (31, 2)]
noncomputable def V_r322 : PLift (RootS F_r322 F_r322 (IV F_r322) = true) := ⟨by decide +kernel⟩
noncomputable def c_w322 : PLift (GW 3 F_r322 41 0 (IV F_r322) [] = true) := ⟨by decide +kernel⟩
private lemma n322 (hP : PatsOK PATS) : Ext F_r322 41 0 3 :=
  (runS hP V_r322.down c_w322.down (by decide) (by decide))

noncomputable def F_r323 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 4), (31, 3)]
noncomputable def G_r323 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 4), (31, 3)]
noncomputable def V_r323 : PLift (RootS F_r323 G_r323 (IV G_r323) = true) := ⟨by decide +kernel⟩
noncomputable def c_w323 : PLift (GW 3 F_r323 41 0 (IV G_r323) [] = true) := ⟨by decide +kernel⟩
private lemma n323 (hP : PatsOK PATS) : Ext F_r323 41 0 3 :=
  (runS hP V_r323.down c_w323.down (by decide) (by decide))

noncomputable def F_r324 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 5), (31, 1)]
noncomputable def V_r324 : PLift (RootS F_r324 F_r324 (IV F_r324) = true) := ⟨by decide +kernel⟩
noncomputable def c_w324 : PLift (GW 3 F_r324 41 0 (IV F_r324) [] = true) := ⟨by decide +kernel⟩
private lemma n324 (hP : PatsOK PATS) : Ext F_r324 41 0 3 :=
  (runS hP V_r324.down c_w324.down (by decide) (by decide))

noncomputable def F_r325 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 5), (31, 2)]
noncomputable def V_r325 : PLift (RootS F_r325 F_r325 (IV F_r325) = true) := ⟨by decide +kernel⟩
noncomputable def c_w325 : PLift (GW 3 F_r325 41 0 (IV F_r325) [] = true) := ⟨by decide +kernel⟩
private lemma n325 (hP : PatsOK PATS) : Ext F_r325 41 0 3 :=
  (runS hP V_r325.down c_w325.down (by decide) (by decide))

noncomputable def F_r326 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 6), (31, 1)]
noncomputable def V_r326 : PLift (RootS F_r326 F_r326 (IV F_r326) = true) := ⟨by decide +kernel⟩
noncomputable def c_w326 : PLift (GW 3 F_r326 41 0 (IV F_r326) [] = true) := ⟨by decide +kernel⟩
private lemma n326 (hP : PatsOK PATS) : Ext F_r326 41 0 3 :=
  (runS hP V_r326.down c_w326.down (by decide) (by decide))

noncomputable def F_r327 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r327 : PLift (RootS F_r327 F_r327 (IV F_r327) = true) := ⟨by decide +kernel⟩
noncomputable def c_w327 : PLift (GW 3 F_r327 41 0 (IV F_r327) [] = true) := ⟨by decide +kernel⟩
private lemma n327 (hP : PatsOK PATS) : Ext F_r327 41 0 3 :=
  (runS hP V_r327.down c_w327.down (by decide) (by decide))

noncomputable def F_r328 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 1), (31, 2)]
noncomputable def V_r328 : PLift (RootS F_r328 F_r328 (IV F_r328) = true) := ⟨by decide +kernel⟩
noncomputable def c_w328 : PLift (GW 3 F_r328 41 0 (IV F_r328) [] = true) := ⟨by decide +kernel⟩
private lemma n328 (hP : PatsOK PATS) : Ext F_r328 41 0 3 :=
  (runS hP V_r328.down c_w328.down (by decide) (by decide))

noncomputable def F_r329 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 1), (31, 3)]
noncomputable def V_r329 : PLift (RootS F_r329 F_r329 (IV F_r329) = true) := ⟨by decide +kernel⟩
noncomputable def c_w329 : PLift (GW 3 F_r329 41 0 (IV F_r329) [] = true) := ⟨by decide +kernel⟩
private lemma n329 (hP : PatsOK PATS) : Ext F_r329 41 0 3 :=
  (runS hP V_r329.down c_w329.down (by decide) (by decide))

noncomputable def F_r330 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 1), (31, 4)]
noncomputable def V_r330 : PLift (RootS F_r330 F_r330 (IV F_r330) = true) := ⟨by decide +kernel⟩
noncomputable def c_w330 : PLift (GW 3 F_r330 41 0 (IV F_r330) [] = true) := ⟨by decide +kernel⟩
private lemma n330 (hP : PatsOK PATS) : Ext F_r330 41 0 3 :=
  (runS hP V_r330.down c_w330.down (by decide) (by decide))

noncomputable def F_r331 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 1), (31, 5)]
noncomputable def V_r331 : PLift (RootS F_r331 F_r331 (IV F_r331) = true) := ⟨by decide +kernel⟩
noncomputable def c_w331 : PLift (GW 3 F_r331 41 0 (IV F_r331) [] = true) := ⟨by decide +kernel⟩
private lemma n331 (hP : PatsOK PATS) : Ext F_r331 41 0 3 :=
  (runS hP V_r331.down c_w331.down (by decide) (by decide))

noncomputable def F_r332 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 2), (31, 1)]
noncomputable def V_r332 : PLift (RootS F_r332 F_r332 (IV F_r332) = true) := ⟨by decide +kernel⟩
noncomputable def c_w332 : PLift (GW 3 F_r332 41 0 (IV F_r332) [] = true) := ⟨by decide +kernel⟩
private lemma n332 (hP : PatsOK PATS) : Ext F_r332 41 0 3 :=
  (runS hP V_r332.down c_w332.down (by decide) (by decide))

noncomputable def F_r333 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 2), (31, 2)]
noncomputable def V_r333 : PLift (RootS F_r333 F_r333 (IV F_r333) = true) := ⟨by decide +kernel⟩
noncomputable def c_w333 : PLift (GW 3 F_r333 41 0 (IV F_r333) [] = true) := ⟨by decide +kernel⟩
private lemma n333 (hP : PatsOK PATS) : Ext F_r333 41 0 3 :=
  (runS hP V_r333.down c_w333.down (by decide) (by decide))

noncomputable def F_r334 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 2), (31, 3)]
noncomputable def V_r334 : PLift (RootS F_r334 F_r334 (IV F_r334) = true) := ⟨by decide +kernel⟩
noncomputable def c_w334 : PLift (GW 3 F_r334 41 0 (IV F_r334) [] = true) := ⟨by decide +kernel⟩
private lemma n334 (hP : PatsOK PATS) : Ext F_r334 41 0 3 :=
  (runS hP V_r334.down c_w334.down (by decide) (by decide))

noncomputable def F_r335 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 2), (31, 4)]
noncomputable def G_r335 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 4)]
noncomputable def V_r335 : PLift (RootS F_r335 G_r335 (IV G_r335) = true) := ⟨by decide +kernel⟩
noncomputable def c_w335 : PLift (GW 3 F_r335 41 0 (IV G_r335) [] = true) := ⟨by decide +kernel⟩
private lemma n335 (hP : PatsOK PATS) : Ext F_r335 41 0 3 :=
  (runS hP V_r335.down c_w335.down (by decide) (by decide))

noncomputable def F_r336 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 3), (31, 1)]
noncomputable def V_r336 : PLift (RootS F_r336 F_r336 (IV F_r336) = true) := ⟨by decide +kernel⟩
noncomputable def c_w336 : PLift (GW 3 F_r336 41 0 (IV F_r336) [] = true) := ⟨by decide +kernel⟩
private lemma n336 (hP : PatsOK PATS) : Ext F_r336 41 0 3 :=
  (runS hP V_r336.down c_w336.down (by decide) (by decide))

noncomputable def F_r337 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 3), (31, 2)]
noncomputable def V_r337 : PLift (RootS F_r337 F_r337 (IV F_r337) = true) := ⟨by decide +kernel⟩
noncomputable def c_w337 : PLift (GW 3 F_r337 41 0 (IV F_r337) [] = true) := ⟨by decide +kernel⟩
private lemma n337 (hP : PatsOK PATS) : Ext F_r337 41 0 3 :=
  (runS hP V_r337.down c_w337.down (by decide) (by decide))

noncomputable def F_r338 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 3), (31, 3)]
noncomputable def G_r338 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 3)]
noncomputable def V_r338 : PLift (RootS F_r338 G_r338 (IV G_r338) = true) := ⟨by decide +kernel⟩
noncomputable def c_w338 : PLift (GW 3 F_r338 41 0 (IV G_r338) [] = true) := ⟨by decide +kernel⟩
private lemma n338 (hP : PatsOK PATS) : Ext F_r338 41 0 3 :=
  (runS hP V_r338.down c_w338.down (by decide) (by decide))

noncomputable def F_r339 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 4), (31, 1)]
noncomputable def V_r339 : PLift (RootS F_r339 F_r339 (IV F_r339) = true) := ⟨by decide +kernel⟩
noncomputable def c_w339 : PLift (GW 3 F_r339 41 0 (IV F_r339) [] = true) := ⟨by decide +kernel⟩
private lemma n339 (hP : PatsOK PATS) : Ext F_r339 41 0 3 :=
  (runS hP V_r339.down c_w339.down (by decide) (by decide))

noncomputable def F_r340 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 4), (31, 2)]
noncomputable def G_r340 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 3), (31, 2)]
noncomputable def V_r340 : PLift (RootS F_r340 G_r340 (IV G_r340) = true) := ⟨by decide +kernel⟩
noncomputable def c_w340 : PLift (GW 3 F_r340 41 0 (IV G_r340) [] = true) := ⟨by decide +kernel⟩
private lemma n340 (hP : PatsOK PATS) : Ext F_r340 41 0 3 :=
  (runS hP V_r340.down c_w340.down (by decide) (by decide))

noncomputable def F_r341 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 5), (31, 1)]
noncomputable def V_r341 : PLift (RootS F_r341 F_r341 (IV F_r341) = true) := ⟨by decide +kernel⟩
noncomputable def c_w341 : PLift (GW 3 F_r341 41 0 (IV F_r341) [] = true) := ⟨by decide +kernel⟩
private lemma n341 (hP : PatsOK PATS) : Ext F_r341 41 0 3 :=
  (runS hP V_r341.down c_w341.down (by decide) (by decide))

noncomputable def F_r342 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 6), (31, 1)]
noncomputable def G_r342 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 5), (31, 1)]
noncomputable def V_r342 : PLift (RootS F_r342 G_r342 (IV G_r342) = true) := ⟨by decide +kernel⟩
noncomputable def c_w342 : PLift (GW 3 F_r342 41 0 (IV G_r342) [] = true) := ⟨by decide +kernel⟩
private lemma n342 (hP : PatsOK PATS) : Ext F_r342 41 0 3 :=
  (runS hP V_r342.down c_w342.down (by decide) (by decide))

noncomputable def F_r343 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 1), (31, 1)]
noncomputable def V_r343 : PLift (RootS F_r343 F_r343 (IV F_r343) = true) := ⟨by decide +kernel⟩
noncomputable def c_w343 : PLift (GW 3 F_r343 41 0 (IV F_r343) [] = true) := ⟨by decide +kernel⟩
private lemma n343 (hP : PatsOK PATS) : Ext F_r343 41 0 3 :=
  (runS hP V_r343.down c_w343.down (by decide) (by decide))

noncomputable def F_r344 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 1), (31, 2)]
noncomputable def V_r344 : PLift (RootS F_r344 F_r344 (IV F_r344) = true) := ⟨by decide +kernel⟩
noncomputable def c_w344 : PLift (GW 3 F_r344 41 0 (IV F_r344) [] = true) := ⟨by decide +kernel⟩
private lemma n344 (hP : PatsOK PATS) : Ext F_r344 41 0 3 :=
  (runS hP V_r344.down c_w344.down (by decide) (by decide))

noncomputable def F_r345 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 1), (31, 3)]
noncomputable def V_r345 : PLift (RootS F_r345 F_r345 (IV F_r345) = true) := ⟨by decide +kernel⟩
noncomputable def c_w345 : PLift (GW 3 F_r345 41 0 (IV F_r345) [] = true) := ⟨by decide +kernel⟩
private lemma n345 (hP : PatsOK PATS) : Ext F_r345 41 0 3 :=
  (runS hP V_r345.down c_w345.down (by decide) (by decide))

noncomputable def F_r346 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 1), (31, 4)]
noncomputable def G_r346 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 4)]
noncomputable def V_r346 : PLift (RootS F_r346 G_r346 (IV G_r346) = true) := ⟨by decide +kernel⟩
noncomputable def c_w346 : PLift (GW 3 F_r346 41 0 (IV G_r346) [] = true) := ⟨by decide +kernel⟩
private lemma n346 (hP : PatsOK PATS) : Ext F_r346 41 0 3 :=
  (runS hP V_r346.down c_w346.down (by decide) (by decide))

noncomputable def F_r347 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 2), (31, 1)]
noncomputable def V_r347 : PLift (RootS F_r347 F_r347 (IV F_r347) = true) := ⟨by decide +kernel⟩
noncomputable def c_w347 : PLift (GW 3 F_r347 41 0 (IV F_r347) [] = true) := ⟨by decide +kernel⟩
private lemma n347 (hP : PatsOK PATS) : Ext F_r347 41 0 3 :=
  (runS hP V_r347.down c_w347.down (by decide) (by decide))

noncomputable def F_r348 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r348 : PLift (RootS F_r348 F_r348 (IV F_r348) = true) := ⟨by decide +kernel⟩
noncomputable def c_w348 : PLift (GW 3 F_r348 41 0 (IV F_r348) [] = true) := ⟨by decide +kernel⟩
private lemma n348 (hP : PatsOK PATS) : Ext F_r348 41 0 3 :=
  (runS hP V_r348.down c_w348.down (by decide) (by decide))

noncomputable def F_r349 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 2), (31, 3)]
noncomputable def G_r349 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 3)]
noncomputable def V_r349 : PLift (RootS F_r349 G_r349 (IV G_r349) = true) := ⟨by decide +kernel⟩
noncomputable def c_w349 : PLift (GW 3 F_r349 41 0 (IV G_r349) [] = true) := ⟨by decide +kernel⟩
private lemma n349 (hP : PatsOK PATS) : Ext F_r349 41 0 3 :=
  (runS hP V_r349.down c_w349.down (by decide) (by decide))

noncomputable def F_r350 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 3), (31, 1)]
noncomputable def V_r350 : PLift (RootS F_r350 F_r350 (IV F_r350) = true) := ⟨by decide +kernel⟩
noncomputable def c_w350 : PLift (GW 3 F_r350 41 0 (IV F_r350) [] = true) := ⟨by decide +kernel⟩
private lemma n350 (hP : PatsOK PATS) : Ext F_r350 41 0 3 :=
  (runS hP V_r350.down c_w350.down (by decide) (by decide))

noncomputable def F_r351 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 3), (31, 2)]
noncomputable def G_r351 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r351 : PLift (RootS F_r351 G_r351 (IV G_r351) = true) := ⟨by decide +kernel⟩
noncomputable def c_w351 : PLift (GW 3 F_r351 41 0 (IV G_r351) [] = true) := ⟨by decide +kernel⟩
private lemma n351 (hP : PatsOK PATS) : Ext F_r351 41 0 3 :=
  (runS hP V_r351.down c_w351.down (by decide) (by decide))

noncomputable def F_r352 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 4), (31, 1)]
noncomputable def G_r352 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 4), (31, 1)]
noncomputable def V_r352 : PLift (RootS F_r352 G_r352 (IV G_r352) = true) := ⟨by decide +kernel⟩
noncomputable def c_w352 : PLift (GW 3 F_r352 41 0 (IV G_r352) [] = true) := ⟨by decide +kernel⟩
private lemma n352 (hP : PatsOK PATS) : Ext F_r352 41 0 3 :=
  (runS hP V_r352.down c_w352.down (by decide) (by decide))

noncomputable def F_r353 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 4), (31, 2)]
noncomputable def G_r353 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r353 : PLift (RootS F_r353 G_r353 (IV G_r353) = true) := ⟨by decide +kernel⟩
noncomputable def c_w353 : PLift (GW 3 F_r353 41 0 (IV G_r353) [] = true) := ⟨by decide +kernel⟩
private lemma n353 (hP : PatsOK PATS) : Ext F_r353 41 0 3 :=
  (runS hP V_r353.down c_w353.down (by decide) (by decide))

noncomputable def F_r354 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 5), (31, 1)]
noncomputable def G_r354 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 4), (31, 1)]
noncomputable def V_r354 : PLift (RootS F_r354 G_r354 (IV G_r354) = true) := ⟨by decide +kernel⟩
noncomputable def c_w354 : PLift (GW 3 F_r354 41 0 (IV G_r354) [] = true) := ⟨by decide +kernel⟩
private lemma n354 (hP : PatsOK PATS) : Ext F_r354 41 0 3 :=
  (runS hP V_r354.down c_w354.down (by decide) (by decide))

noncomputable def F_r355 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 1), (31, 1)]
noncomputable def V_r355 : PLift (RootS F_r355 F_r355 (IV F_r355) = true) := ⟨by decide +kernel⟩
noncomputable def c_w355 : PLift (GW 3 F_r355 41 0 (IV F_r355) [] = true) := ⟨by decide +kernel⟩
private lemma n355 (hP : PatsOK PATS) : Ext F_r355 41 0 3 :=
  (runS hP V_r355.down c_w355.down (by decide) (by decide))

noncomputable def F_r356 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 1), (31, 2)]
noncomputable def V_r356 : PLift (RootS F_r356 F_r356 (IV F_r356) = true) := ⟨by decide +kernel⟩
noncomputable def c_w356 : PLift (GW 3 F_r356 41 0 (IV F_r356) [] = true) := ⟨by decide +kernel⟩
private lemma n356 (hP : PatsOK PATS) : Ext F_r356 41 0 3 :=
  (runS hP V_r356.down c_w356.down (by decide) (by decide))

noncomputable def F_r357 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 1), (31, 3)]
noncomputable def G_r357 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 1), (31, 3)]
noncomputable def V_r357 : PLift (RootS F_r357 G_r357 (IV G_r357) = true) := ⟨by decide +kernel⟩
noncomputable def c_w357 : PLift (GW 3 F_r357 41 0 (IV G_r357) [] = true) := ⟨by decide +kernel⟩
private lemma n357 (hP : PatsOK PATS) : Ext F_r357 41 0 3 :=
  (runS hP V_r357.down c_w357.down (by decide) (by decide))

noncomputable def F_r358 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 2), (31, 1)]
noncomputable def V_r358 : PLift (RootS F_r358 F_r358 (IV F_r358) = true) := ⟨by decide +kernel⟩
noncomputable def c_w358 : PLift (GW 3 F_r358 41 0 (IV F_r358) [] = true) := ⟨by decide +kernel⟩
private lemma n358 (hP : PatsOK PATS) : Ext F_r358 41 0 3 :=
  (runS hP V_r358.down c_w358.down (by decide) (by decide))

noncomputable def F_r359 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 2), (31, 2)]
noncomputable def G_r359 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r359 : PLift (RootS F_r359 G_r359 (IV G_r359) = true) := ⟨by decide +kernel⟩
noncomputable def c_w359 : PLift (GW 3 F_r359 41 0 (IV G_r359) [] = true) := ⟨by decide +kernel⟩
private lemma n359 (hP : PatsOK PATS) : Ext F_r359 41 0 3 :=
  (runS hP V_r359.down c_w359.down (by decide) (by decide))

noncomputable def F_r360 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 2), (31, 3)]
noncomputable def G_r360 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 3)]
noncomputable def V_r360 : PLift (RootS F_r360 G_r360 (IV G_r360) = true) := ⟨by decide +kernel⟩
noncomputable def c_w360 : PLift (GW 3 F_r360 41 0 (IV G_r360) [] = true) := ⟨by decide +kernel⟩
private lemma n360 (hP : PatsOK PATS) : Ext F_r360 41 0 3 :=
  (runS hP V_r360.down c_w360.down (by decide) (by decide))

noncomputable def F_r361 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 3), (31, 1)]
noncomputable def G_r361 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 3), (31, 1)]
noncomputable def V_r361 : PLift (RootS F_r361 G_r361 (IV G_r361) = true) := ⟨by decide +kernel⟩
noncomputable def c_w361 : PLift (GW 3 F_r361 41 0 (IV G_r361) [] = true) := ⟨by decide +kernel⟩
private lemma n361 (hP : PatsOK PATS) : Ext F_r361 41 0 3 :=
  (runS hP V_r361.down c_w361.down (by decide) (by decide))

noncomputable def F_r362 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 3), (31, 2)]
noncomputable def G_r362 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r362 : PLift (RootS F_r362 G_r362 (IV G_r362) = true) := ⟨by decide +kernel⟩
noncomputable def c_w362 : PLift (GW 3 F_r362 41 0 (IV G_r362) [] = true) := ⟨by decide +kernel⟩
private lemma n362 (hP : PatsOK PATS) : Ext F_r362 41 0 3 :=
  (runS hP V_r362.down c_w362.down (by decide) (by decide))

noncomputable def F_r363 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 4), (23, 4), (31, 1)]
noncomputable def G_r363 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 3), (31, 1)]
noncomputable def V_r363 : PLift (RootS F_r363 G_r363 (IV G_r363) = true) := ⟨by decide +kernel⟩
noncomputable def c_w363 : PLift (GW 3 F_r363 41 0 (IV G_r363) [] = true) := ⟨by decide +kernel⟩
private lemma n363 (hP : PatsOK PATS) : Ext F_r363 41 0 3 :=
  (runS hP V_r363.down c_w363.down (by decide) (by decide))

noncomputable def F_r364 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 1), (31, 1)]
noncomputable def V_r364 : PLift (RootS F_r364 F_r364 (IV F_r364) = true) := ⟨by decide +kernel⟩
noncomputable def c_w364 : PLift (GW 3 F_r364 41 0 (IV F_r364) [] = true) := ⟨by decide +kernel⟩
private lemma n364 (hP : PatsOK PATS) : Ext F_r364 41 0 3 :=
  (runS hP V_r364.down c_w364.down (by decide) (by decide))

noncomputable def F_r365 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 1), (31, 2)]
noncomputable def V_r365 : PLift (RootS F_r365 F_r365 (IV F_r365) = true) := ⟨by decide +kernel⟩
noncomputable def c_w365 : PLift (GW 3 F_r365 41 0 (IV F_r365) [] = true) := ⟨by decide +kernel⟩
private lemma n365 (hP : PatsOK PATS) : Ext F_r365 41 0 3 :=
  (runS hP V_r365.down c_w365.down (by decide) (by decide))

noncomputable def F_r366 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 1), (31, 3)]
noncomputable def G_r366 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 1), (31, 3)]
noncomputable def V_r366 : PLift (RootS F_r366 G_r366 (IV G_r366) = true) := ⟨by decide +kernel⟩
noncomputable def c_w366 : PLift (GW 3 F_r366 41 0 (IV G_r366) [] = true) := ⟨by decide +kernel⟩
private lemma n366 (hP : PatsOK PATS) : Ext F_r366 41 0 3 :=
  (runS hP V_r366.down c_w366.down (by decide) (by decide))

noncomputable def F_r367 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 2), (31, 1)]
noncomputable def V_r367 : PLift (RootS F_r367 F_r367 (IV F_r367) = true) := ⟨by decide +kernel⟩
noncomputable def c_w367 : PLift (GW 3 F_r367 41 0 (IV F_r367) [] = true) := ⟨by decide +kernel⟩
private lemma n367 (hP : PatsOK PATS) : Ext F_r367 41 0 3 :=
  (runS hP V_r367.down c_w367.down (by decide) (by decide))

noncomputable def F_r368 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 2), (31, 2)]
noncomputable def G_r368 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r368 : PLift (RootS F_r368 G_r368 (IV G_r368) = true) := ⟨by decide +kernel⟩
noncomputable def c_w368 : PLift (GW 3 F_r368 41 0 (IV G_r368) [] = true) := ⟨by decide +kernel⟩
private lemma n368 (hP : PatsOK PATS) : Ext F_r368 41 0 3 :=
  (runS hP V_r368.down c_w368.down (by decide) (by decide))

noncomputable def F_r369 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 3), (31, 1)]
noncomputable def G_r369 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 3), (31, 1)]
noncomputable def V_r369 : PLift (RootS F_r369 G_r369 (IV G_r369) = true) := ⟨by decide +kernel⟩
noncomputable def c_w369 : PLift (GW 3 F_r369 41 0 (IV G_r369) [] = true) := ⟨by decide +kernel⟩
private lemma n369 (hP : PatsOK PATS) : Ext F_r369 41 0 3 :=
  (runS hP V_r369.down c_w369.down (by decide) (by decide))

noncomputable def F_r370 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 6), (23, 1), (31, 1)]
noncomputable def V_r370 : PLift (RootS F_r370 F_r370 (IV F_r370) = true) := ⟨by decide +kernel⟩
noncomputable def c_w370 : PLift (GW 3 F_r370 41 0 (IV F_r370) [] = true) := ⟨by decide +kernel⟩
private lemma n370 (hP : PatsOK PATS) : Ext F_r370 41 0 3 :=
  (runS hP V_r370.down c_w370.down (by decide) (by decide))

noncomputable def F_r371 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 6), (23, 1), (31, 2)]
noncomputable def G_r371 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 1), (31, 2)]
noncomputable def V_r371 : PLift (RootS F_r371 G_r371 (IV G_r371) = true) := ⟨by decide +kernel⟩
noncomputable def c_w371 : PLift (GW 3 F_r371 41 0 (IV G_r371) [] = true) := ⟨by decide +kernel⟩
private lemma n371 (hP : PatsOK PATS) : Ext F_r371 41 0 3 :=
  (runS hP V_r371.down c_w371.down (by decide) (by decide))

noncomputable def F_r372 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 6), (23, 2), (31, 1)]
noncomputable def G_r372 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 2), (31, 1)]
noncomputable def V_r372 : PLift (RootS F_r372 G_r372 (IV G_r372) = true) := ⟨by decide +kernel⟩
noncomputable def c_w372 : PLift (GW 3 F_r372 41 0 (IV G_r372) [] = true) := ⟨by decide +kernel⟩
private lemma n372 (hP : PatsOK PATS) : Ext F_r372 41 0 3 :=
  (runS hP V_r372.down c_w372.down (by decide) (by decide))

noncomputable def F_r373 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 7), (23, 1), (31, 1)]
noncomputable def V_r373 : PLift (RootS F_r373 F_r373 (IV F_r373) = true) := ⟨by decide +kernel⟩
noncomputable def c_w373 : PLift (GW 3 F_r373 41 0 (IV F_r373) [] = true) := ⟨by decide +kernel⟩
private lemma n373 (hP : PatsOK PATS) : Ext F_r373 41 0 3 :=
  (runS hP V_r373.down c_w373.down (by decide) (by decide))

noncomputable def F_r374 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r374 : PLift (RootS F_r374 F_r374 (IV F_r374) = true) := ⟨by decide +kernel⟩
noncomputable def c_w374 : PLift (GW 3 F_r374 41 0 (IV F_r374) [] = true) := ⟨by decide +kernel⟩
private lemma n374 (hP : PatsOK PATS) : Ext F_r374 41 0 3 :=
  (runS hP V_r374.down c_w374.down (by decide) (by decide))

noncomputable def F_r375 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r375 : PLift (RootS F_r375 F_r375 (IV F_r375) = true) := ⟨by decide +kernel⟩
noncomputable def c_w375 : PLift (GW 3 F_r375 41 0 (IV F_r375) [] = true) := ⟨by decide +kernel⟩
private lemma n375 (hP : PatsOK PATS) : Ext F_r375 41 0 3 :=
  (runS hP V_r375.down c_w375.down (by decide) (by decide))

noncomputable def F_r376 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 1), (31, 3)]
noncomputable def V_r376 : PLift (RootS F_r376 F_r376 (IV F_r376) = true) := ⟨by decide +kernel⟩
noncomputable def c_w376 : PLift (GW 3 F_r376 41 0 (IV F_r376) [] = true) := ⟨by decide +kernel⟩
private lemma n376 (hP : PatsOK PATS) : Ext F_r376 41 0 3 :=
  (runS hP V_r376.down c_w376.down (by decide) (by decide))

noncomputable def F_r377 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 1), (31, 4)]
noncomputable def V_r377 : PLift (RootS F_r377 F_r377 (IV F_r377) = true) := ⟨by decide +kernel⟩
noncomputable def c_w377 : PLift (GW 3 F_r377 41 0 (IV F_r377) [] = true) := ⟨by decide +kernel⟩
private lemma n377 (hP : PatsOK PATS) : Ext F_r377 41 0 3 :=
  (runS hP V_r377.down c_w377.down (by decide) (by decide))

noncomputable def F_r378 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 1), (31, 5)]
noncomputable def V_r378 : PLift (RootS F_r378 F_r378 (IV F_r378) = true) := ⟨by decide +kernel⟩
noncomputable def c_w378 : PLift (GW 3 F_r378 41 0 (IV F_r378) [] = true) := ⟨by decide +kernel⟩
private lemma n378 (hP : PatsOK PATS) : Ext F_r378 41 0 3 :=
  (runS hP V_r378.down c_w378.down (by decide) (by decide))

noncomputable def F_r379 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r379 : PLift (RootS F_r379 F_r379 (IV F_r379) = true) := ⟨by decide +kernel⟩
noncomputable def c_w379 : PLift (GW 3 F_r379 41 0 (IV F_r379) [] = true) := ⟨by decide +kernel⟩
private lemma n379 (hP : PatsOK PATS) : Ext F_r379 41 0 3 :=
  (runS hP V_r379.down c_w379.down (by decide) (by decide))

noncomputable def F_r380 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 2)]
noncomputable def V_r380 : PLift (RootS F_r380 F_r380 (IV F_r380) = true) := ⟨by decide +kernel⟩
noncomputable def c_w380 : PLift (GW 3 F_r380 41 0 (IV F_r380) [] = true) := ⟨by decide +kernel⟩
private lemma n380 (hP : PatsOK PATS) : Ext F_r380 41 0 3 :=
  (runS hP V_r380.down c_w380.down (by decide) (by decide))

noncomputable def F_r381 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 3)]
noncomputable def V_r381 : PLift (RootS F_r381 F_r381 (IV F_r381) = true) := ⟨by decide +kernel⟩
noncomputable def c_w381 : PLift (GW 3 F_r381 41 0 (IV F_r381) [] = true) := ⟨by decide +kernel⟩
private lemma n381 (hP : PatsOK PATS) : Ext F_r381 41 0 3 :=
  (runS hP V_r381.down c_w381.down (by decide) (by decide))

noncomputable def F_r382 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 4)]
noncomputable def V_r382 : PLift (RootS F_r382 F_r382 (IV F_r382) = true) := ⟨by decide +kernel⟩
noncomputable def c_w382 : PLift (GW 3 F_r382 41 0 (IV F_r382) [] = true) := ⟨by decide +kernel⟩
private lemma n382 (hP : PatsOK PATS) : Ext F_r382 41 0 3 :=
  (runS hP V_r382.down c_w382.down (by decide) (by decide))

noncomputable def F_r383 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 5)]
noncomputable def G_r383 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 2), (31, 5)]
noncomputable def V_r383 : PLift (RootS F_r383 G_r383 (IV G_r383) = true) := ⟨by decide +kernel⟩
noncomputable def c_w383 : PLift (GW 3 F_r383 41 0 (IV G_r383) [] = true) := ⟨by decide +kernel⟩
private lemma n383 (hP : PatsOK PATS) : Ext F_r383 41 0 3 :=
  (runS hP V_r383.down c_w383.down (by decide) (by decide))

noncomputable def F_r384 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 3), (31, 1)]
noncomputable def V_r384 : PLift (RootS F_r384 F_r384 (IV F_r384) = true) := ⟨by decide +kernel⟩
noncomputable def c_w384 : PLift (GW 3 F_r384 41 0 (IV F_r384) [] = true) := ⟨by decide +kernel⟩
private lemma n384 (hP : PatsOK PATS) : Ext F_r384 41 0 3 :=
  (runS hP V_r384.down c_w384.down (by decide) (by decide))

noncomputable def F_r385 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 3), (31, 2)]
noncomputable def V_r385 : PLift (RootS F_r385 F_r385 (IV F_r385) = true) := ⟨by decide +kernel⟩
noncomputable def c_w385 : PLift (GW 3 F_r385 41 0 (IV F_r385) [] = true) := ⟨by decide +kernel⟩
private lemma n385 (hP : PatsOK PATS) : Ext F_r385 41 0 3 :=
  (runS hP V_r385.down c_w385.down (by decide) (by decide))

noncomputable def F_r386 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 3), (31, 3)]
noncomputable def G_r386 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 3), (31, 3)]
noncomputable def V_r386 : PLift (RootS F_r386 G_r386 (IV G_r386) = true) := ⟨by decide +kernel⟩
noncomputable def c_w386 : PLift (GW 3 F_r386 41 0 (IV G_r386) [] = true) := ⟨by decide +kernel⟩
private lemma n386 (hP : PatsOK PATS) : Ext F_r386 41 0 3 :=
  (runS hP V_r386.down c_w386.down (by decide) (by decide))

noncomputable def F_r387 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 3), (31, 4)]
noncomputable def G_r387 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 4)]
noncomputable def V_r387 : PLift (RootS F_r387 G_r387 (IV G_r387) = true) := ⟨by decide +kernel⟩
noncomputable def c_w387 : PLift (GW 3 F_r387 41 0 (IV G_r387) [] = true) := ⟨by decide +kernel⟩
private lemma n387 (hP : PatsOK PATS) : Ext F_r387 41 0 3 :=
  (runS hP V_r387.down c_w387.down (by decide) (by decide))

noncomputable def F_r388 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 4), (31, 1)]
noncomputable def V_r388 : PLift (RootS F_r388 F_r388 (IV F_r388) = true) := ⟨by decide +kernel⟩
noncomputable def c_w388 : PLift (GW 3 F_r388 41 0 (IV F_r388) [] = true) := ⟨by decide +kernel⟩
private lemma n388 (hP : PatsOK PATS) : Ext F_r388 41 0 3 :=
  (runS hP V_r388.down c_w388.down (by decide) (by decide))

noncomputable def F_r389 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 4), (31, 2)]
noncomputable def V_r389 : PLift (RootS F_r389 F_r389 (IV F_r389) = true) := ⟨by decide +kernel⟩
noncomputable def c_w389 : PLift (GW 3 F_r389 41 0 (IV F_r389) [] = true) := ⟨by decide +kernel⟩
private lemma n389 (hP : PatsOK PATS) : Ext F_r389 41 0 3 :=
  (runS hP V_r389.down c_w389.down (by decide) (by decide))

noncomputable def F_r390 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 4), (31, 3)]
noncomputable def G_r390 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 1), (23, 4), (31, 3)]
noncomputable def V_r390 : PLift (RootS F_r390 G_r390 (IV G_r390) = true) := ⟨by decide +kernel⟩
noncomputable def c_w390 : PLift (GW 3 F_r390 41 0 (IV G_r390) [] = true) := ⟨by decide +kernel⟩
private lemma n390 (hP : PatsOK PATS) : Ext F_r390 41 0 3 :=
  (runS hP V_r390.down c_w390.down (by decide) (by decide))

noncomputable def F_r391 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 5), (31, 1)]
noncomputable def V_r391 : PLift (RootS F_r391 F_r391 (IV F_r391) = true) := ⟨by decide +kernel⟩
noncomputable def c_w391 : PLift (GW 3 F_r391 41 0 (IV F_r391) [] = true) := ⟨by decide +kernel⟩
private lemma n391 (hP : PatsOK PATS) : Ext F_r391 41 0 3 :=
  (runS hP V_r391.down c_w391.down (by decide) (by decide))

noncomputable def F_r392 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 5), (31, 2)]
noncomputable def G_r392 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 5), (31, 2)]
noncomputable def V_r392 : PLift (RootS F_r392 G_r392 (IV G_r392) = true) := ⟨by decide +kernel⟩
noncomputable def c_w392 : PLift (GW 3 F_r392 41 0 (IV G_r392) [] = true) := ⟨by decide +kernel⟩
private lemma n392 (hP : PatsOK PATS) : Ext F_r392 41 0 3 :=
  (runS hP V_r392.down c_w392.down (by decide) (by decide))

noncomputable def F_r393 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 6), (31, 1)]
noncomputable def V_r393 : PLift (RootS F_r393 F_r393 (IV F_r393) = true) := ⟨by decide +kernel⟩
noncomputable def c_w393 : PLift (GW 3 F_r393 41 0 (IV F_r393) [] = true) := ⟨by decide +kernel⟩
private lemma n393 (hP : PatsOK PATS) : Ext F_r393 41 0 3 :=
  (runS hP V_r393.down c_w393.down (by decide) (by decide))

noncomputable def F_r394 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r394 : PLift (RootS F_r394 F_r394 (IV F_r394) = true) := ⟨by decide +kernel⟩
noncomputable def c_w394 : PLift (GW 3 F_r394 41 0 (IV F_r394) [] = true) := ⟨by decide +kernel⟩
private lemma n394 (hP : PatsOK PATS) : Ext F_r394 41 0 3 :=
  (runS hP V_r394.down c_w394.down (by decide) (by decide))

noncomputable def F_r395 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 2)]
noncomputable def V_r395 : PLift (RootS F_r395 F_r395 (IV F_r395) = true) := ⟨by decide +kernel⟩
noncomputable def c_w395 : PLift (GW 3 F_r395 41 0 (IV F_r395) [] = true) := ⟨by decide +kernel⟩
private lemma n395 (hP : PatsOK PATS) : Ext F_r395 41 0 3 :=
  (runS hP V_r395.down c_w395.down (by decide) (by decide))

noncomputable def F_r396 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 3)]
noncomputable def V_r396 : PLift (RootS F_r396 F_r396 (IV F_r396) = true) := ⟨by decide +kernel⟩
noncomputable def c_w396 : PLift (GW 3 F_r396 41 0 (IV F_r396) [] = true) := ⟨by decide +kernel⟩
private lemma n396 (hP : PatsOK PATS) : Ext F_r396 41 0 3 :=
  (runS hP V_r396.down c_w396.down (by decide) (by decide))

noncomputable def F_r397 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 4)]
noncomputable def V_r397 : PLift (RootS F_r397 F_r397 (IV F_r397) = true) := ⟨by decide +kernel⟩
noncomputable def c_w397 : PLift (GW 3 F_r397 41 0 (IV F_r397) [] = true) := ⟨by decide +kernel⟩
private lemma n397 (hP : PatsOK PATS) : Ext F_r397 41 0 3 :=
  (runS hP V_r397.down c_w397.down (by decide) (by decide))

noncomputable def F_r398 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 5)]
noncomputable def G_r398 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 1), (31, 5)]
noncomputable def V_r398 : PLift (RootS F_r398 G_r398 (IV G_r398) = true) := ⟨by decide +kernel⟩
noncomputable def c_w398 : PLift (GW 3 F_r398 41 0 (IV G_r398) [] = true) := ⟨by decide +kernel⟩
private lemma n398 (hP : PatsOK PATS) : Ext F_r398 41 0 3 :=
  (runS hP V_r398.down c_w398.down (by decide) (by decide))

noncomputable def F_r399 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 2), (31, 1)]
noncomputable def V_r399 : PLift (RootS F_r399 F_r399 (IV F_r399) = true) := ⟨by decide +kernel⟩
noncomputable def c_w399 : PLift (GW 3 F_r399 41 0 (IV F_r399) [] = true) := ⟨by decide +kernel⟩
private lemma n399 (hP : PatsOK PATS) : Ext F_r399 41 0 3 :=
  (runS hP V_r399.down c_w399.down (by decide) (by decide))

noncomputable def F_r400 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 2), (31, 2)]
noncomputable def V_r400 : PLift (RootS F_r400 F_r400 (IV F_r400) = true) := ⟨by decide +kernel⟩
noncomputable def c_w400 : PLift (GW 3 F_r400 41 0 (IV F_r400) [] = true) := ⟨by decide +kernel⟩
private lemma n400 (hP : PatsOK PATS) : Ext F_r400 41 0 3 :=
  (runS hP V_r400.down c_w400.down (by decide) (by decide))

noncomputable def F_r401 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 2), (31, 3)]
noncomputable def G_r401 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 2), (31, 3)]
noncomputable def V_r401 : PLift (RootS F_r401 G_r401 (IV G_r401) = true) := ⟨by decide +kernel⟩
noncomputable def c_w401 : PLift (GW 3 F_r401 41 0 (IV G_r401) [] = true) := ⟨by decide +kernel⟩
private lemma n401 (hP : PatsOK PATS) : Ext F_r401 41 0 3 :=
  (runS hP V_r401.down c_w401.down (by decide) (by decide))

noncomputable def F_r402 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 2), (31, 4)]
noncomputable def G_r402 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 4)]
noncomputable def V_r402 : PLift (RootS F_r402 G_r402 (IV G_r402) = true) := ⟨by decide +kernel⟩
noncomputable def c_w402 : PLift (GW 3 F_r402 41 0 (IV G_r402) [] = true) := ⟨by decide +kernel⟩
private lemma n402 (hP : PatsOK PATS) : Ext F_r402 41 0 3 :=
  (runS hP V_r402.down c_w402.down (by decide) (by decide))

noncomputable def F_r403 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 3), (31, 1)]
noncomputable def V_r403 : PLift (RootS F_r403 F_r403 (IV F_r403) = true) := ⟨by decide +kernel⟩
noncomputable def c_w403 : PLift (GW 3 F_r403 41 0 (IV F_r403) [] = true) := ⟨by decide +kernel⟩
private lemma n403 (hP : PatsOK PATS) : Ext F_r403 41 0 3 :=
  (runS hP V_r403.down c_w403.down (by decide) (by decide))

noncomputable def F_r404 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 3), (31, 2)]
noncomputable def G_r404 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 3), (31, 2)]
noncomputable def V_r404 : PLift (RootS F_r404 G_r404 (IV G_r404) = true) := ⟨by decide +kernel⟩
noncomputable def c_w404 : PLift (GW 3 F_r404 41 0 (IV G_r404) [] = true) := ⟨by decide +kernel⟩
private lemma n404 (hP : PatsOK PATS) : Ext F_r404 41 0 3 :=
  (runS hP V_r404.down c_w404.down (by decide) (by decide))

noncomputable def F_r405 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 3), (31, 3)]
noncomputable def G_r405 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 3)]
noncomputable def V_r405 : PLift (RootS F_r405 G_r405 (IV G_r405) = true) := ⟨by decide +kernel⟩
noncomputable def c_w405 : PLift (GW 3 F_r405 41 0 (IV G_r405) [] = true) := ⟨by decide +kernel⟩
private lemma n405 (hP : PatsOK PATS) : Ext F_r405 41 0 3 :=
  (runS hP V_r405.down c_w405.down (by decide) (by decide))

noncomputable def F_r406 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 4), (31, 1)]
noncomputable def V_r406 : PLift (RootS F_r406 F_r406 (IV F_r406) = true) := ⟨by decide +kernel⟩
noncomputable def c_w406 : PLift (GW 3 F_r406 41 0 (IV F_r406) [] = true) := ⟨by decide +kernel⟩
private lemma n406 (hP : PatsOK PATS) : Ext F_r406 41 0 3 :=
  (runS hP V_r406.down c_w406.down (by decide) (by decide))

noncomputable def F_r407 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 4), (31, 2)]
noncomputable def G_r407 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 2), (23, 3), (31, 2)]
noncomputable def V_r407 : PLift (RootS F_r407 G_r407 (IV G_r407) = true) := ⟨by decide +kernel⟩
noncomputable def c_w407 : PLift (GW 3 F_r407 41 0 (IV G_r407) [] = true) := ⟨by decide +kernel⟩
private lemma n407 (hP : PatsOK PATS) : Ext F_r407 41 0 3 :=
  (runS hP V_r407.down c_w407.down (by decide) (by decide))

noncomputable def F_r408 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 5), (31, 1)]
noncomputable def G_r408 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 5), (31, 1)]
noncomputable def V_r408 : PLift (RootS F_r408 G_r408 (IV G_r408) = true) := ⟨by decide +kernel⟩
noncomputable def c_w408 : PLift (GW 3 F_r408 41 0 (IV G_r408) [] = true) := ⟨by decide +kernel⟩
private lemma n408 (hP : PatsOK PATS) : Ext F_r408 41 0 3 :=
  (runS hP V_r408.down c_w408.down (by decide) (by decide))

noncomputable def F_r409 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 1), (31, 1)]
noncomputable def V_r409 : PLift (RootS F_r409 F_r409 (IV F_r409) = true) := ⟨by decide +kernel⟩
noncomputable def c_w409 : PLift (GW 3 F_r409 41 0 (IV F_r409) [] = true) := ⟨by decide +kernel⟩
private lemma n409 (hP : PatsOK PATS) : Ext F_r409 41 0 3 :=
  (runS hP V_r409.down c_w409.down (by decide) (by decide))

noncomputable def F_r410 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 1), (31, 2)]
noncomputable def V_r410 : PLift (RootS F_r410 F_r410 (IV F_r410) = true) := ⟨by decide +kernel⟩
noncomputable def c_w410 : PLift (GW 3 F_r410 41 0 (IV F_r410) [] = true) := ⟨by decide +kernel⟩
private lemma n410 (hP : PatsOK PATS) : Ext F_r410 41 0 3 :=
  (runS hP V_r410.down c_w410.down (by decide) (by decide))

noncomputable def F_r411 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 1), (31, 3)]
noncomputable def G_r411 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 1), (31, 3)]
noncomputable def V_r411 : PLift (RootS F_r411 G_r411 (IV G_r411) = true) := ⟨by decide +kernel⟩
noncomputable def c_w411 : PLift (GW 3 F_r411 41 0 (IV G_r411) [] = true) := ⟨by decide +kernel⟩
private lemma n411 (hP : PatsOK PATS) : Ext F_r411 41 0 3 :=
  (runS hP V_r411.down c_w411.down (by decide) (by decide))

noncomputable def F_r412 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 1), (31, 4)]
noncomputable def G_r412 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 4)]
noncomputable def V_r412 : PLift (RootS F_r412 G_r412 (IV G_r412) = true) := ⟨by decide +kernel⟩
noncomputable def c_w412 : PLift (GW 3 F_r412 41 0 (IV G_r412) [] = true) := ⟨by decide +kernel⟩
private lemma n412 (hP : PatsOK PATS) : Ext F_r412 41 0 3 :=
  (runS hP V_r412.down c_w412.down (by decide) (by decide))

noncomputable def F_r413 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 2), (31, 1)]
noncomputable def V_r413 : PLift (RootS F_r413 F_r413 (IV F_r413) = true) := ⟨by decide +kernel⟩
noncomputable def c_w413 : PLift (GW 3 F_r413 41 0 (IV F_r413) [] = true) := ⟨by decide +kernel⟩
private lemma n413 (hP : PatsOK PATS) : Ext F_r413 41 0 3 :=
  (runS hP V_r413.down c_w413.down (by decide) (by decide))

noncomputable def F_r414 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 2), (31, 2)]
noncomputable def G_r414 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r414 : PLift (RootS F_r414 G_r414 (IV G_r414) = true) := ⟨by decide +kernel⟩
noncomputable def c_w414 : PLift (GW 3 F_r414 41 0 (IV G_r414) [] = true) := ⟨by decide +kernel⟩
private lemma n414 (hP : PatsOK PATS) : Ext F_r414 41 0 3 :=
  (runS hP V_r414.down c_w414.down (by decide) (by decide))

noncomputable def F_r415 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 2), (31, 3)]
noncomputable def G_r415 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 3)]
noncomputable def V_r415 : PLift (RootS F_r415 G_r415 (IV G_r415) = true) := ⟨by decide +kernel⟩
noncomputable def c_w415 : PLift (GW 3 F_r415 41 0 (IV G_r415) [] = true) := ⟨by decide +kernel⟩
private lemma n415 (hP : PatsOK PATS) : Ext F_r415 41 0 3 :=
  (runS hP V_r415.down c_w415.down (by decide) (by decide))

noncomputable def F_r416 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 3), (31, 1)]
noncomputable def G_r416 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 3), (31, 1)]
noncomputable def V_r416 : PLift (RootS F_r416 G_r416 (IV G_r416) = true) := ⟨by decide +kernel⟩
noncomputable def c_w416 : PLift (GW 3 F_r416 41 0 (IV G_r416) [] = true) := ⟨by decide +kernel⟩
private lemma n416 (hP : PatsOK PATS) : Ext F_r416 41 0 3 :=
  (runS hP V_r416.down c_w416.down (by decide) (by decide))

noncomputable def F_r417 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 3), (31, 2)]
noncomputable def G_r417 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r417 : PLift (RootS F_r417 G_r417 (IV G_r417) = true) := ⟨by decide +kernel⟩
noncomputable def c_w417 : PLift (GW 3 F_r417 41 0 (IV G_r417) [] = true) := ⟨by decide +kernel⟩
private lemma n417 (hP : PatsOK PATS) : Ext F_r417 41 0 3 :=
  (runS hP V_r417.down c_w417.down (by decide) (by decide))

noncomputable def F_r418 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 3), (23, 4), (31, 1)]
noncomputable def G_r418 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 4), (31, 1)]
noncomputable def V_r418 : PLift (RootS F_r418 G_r418 (IV G_r418) = true) := ⟨by decide +kernel⟩
noncomputable def c_w418 : PLift (GW 3 F_r418 41 0 (IV G_r418) [] = true) := ⟨by decide +kernel⟩
private lemma n418 (hP : PatsOK PATS) : Ext F_r418 41 0 3 :=
  (runS hP V_r418.down c_w418.down (by decide) (by decide))

noncomputable def F_r419 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 1), (31, 1)]
noncomputable def V_r419 : PLift (RootS F_r419 F_r419 (IV F_r419) = true) := ⟨by decide +kernel⟩
noncomputable def c_w419 : PLift (GW 3 F_r419 41 0 (IV F_r419) [] = true) := ⟨by decide +kernel⟩
private lemma n419 (hP : PatsOK PATS) : Ext F_r419 41 0 3 :=
  (runS hP V_r419.down c_w419.down (by decide) (by decide))

noncomputable def F_r420 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 1), (31, 2)]
noncomputable def V_r420 : PLift (RootS F_r420 F_r420 (IV F_r420) = true) := ⟨by decide +kernel⟩
noncomputable def c_w420 : PLift (GW 3 F_r420 41 0 (IV F_r420) [] = true) := ⟨by decide +kernel⟩
private lemma n420 (hP : PatsOK PATS) : Ext F_r420 41 0 3 :=
  (runS hP V_r420.down c_w420.down (by decide) (by decide))

noncomputable def F_r421 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 1), (31, 3)]
noncomputable def G_r421 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 1), (31, 3)]
noncomputable def V_r421 : PLift (RootS F_r421 G_r421 (IV G_r421) = true) := ⟨by decide +kernel⟩
noncomputable def c_w421 : PLift (GW 3 F_r421 41 0 (IV G_r421) [] = true) := ⟨by decide +kernel⟩
private lemma n421 (hP : PatsOK PATS) : Ext F_r421 41 0 3 :=
  (runS hP V_r421.down c_w421.down (by decide) (by decide))

noncomputable def F_r422 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 2), (31, 1)]
noncomputable def V_r422 : PLift (RootS F_r422 F_r422 (IV F_r422) = true) := ⟨by decide +kernel⟩
noncomputable def c_w422 : PLift (GW 3 F_r422 41 0 (IV F_r422) [] = true) := ⟨by decide +kernel⟩
private lemma n422 (hP : PatsOK PATS) : Ext F_r422 41 0 3 :=
  (runS hP V_r422.down c_w422.down (by decide) (by decide))

noncomputable def F_r423 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 2), (31, 2)]
noncomputable def G_r423 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r423 : PLift (RootS F_r423 G_r423 (IV G_r423) = true) := ⟨by decide +kernel⟩
noncomputable def F_r424 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 2), (31, 2), (41, 1)]
noncomputable def G_r424 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 2), (41, 1)]
noncomputable def V_r424 : PLift (RootS F_r424 G_r424 (IV G_r424) = true) := ⟨by decide +kernel⟩
noncomputable def c_w423 : PLift (GW 2 F_r424 43 67 (IV G_r424) [] = true) := ⟨by decide +kernel⟩
noncomputable def c_w424 : PLift (GW 2 F_r424 67 0 (IV G_r424) [] = true) := ⟨by decide +kernel⟩
private lemma n423 (hP : PatsOK PATS) : Ext F_r424 43 0 2 :=
  (ext_split (runS hP V_r424.down c_w423.down (by decide) (by decide)) (runS hP V_r424.down c_w424.down (by decide) (by decide)))

noncomputable def c_w425 : PLift (GW 3 F_r423 43 0 (IV G_r423) [] = true) := ⟨by decide +kernel⟩
private lemma n424 (hP : PatsOK PATS) : Ext F_r423 41 0 3 :=
  (ext_split (ext_peel (fs := F_r423) (p := 41) (E := 1) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (fs := F_r423) (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n423 hP]) (by decide)) (runS hP V_r423.down c_w425.down (by decide) (by decide)))

noncomputable def F_r425 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 3), (31, 1)]
noncomputable def G_r425 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 3), (31, 1)]
noncomputable def V_r425 : PLift (RootS F_r425 G_r425 (IV G_r425) = true) := ⟨by decide +kernel⟩
noncomputable def c_w426 : PLift (GW 3 F_r425 41 0 (IV G_r425) [] = true) := ⟨by decide +kernel⟩
private lemma n425 (hP : PatsOK PATS) : Ext F_r425 41 0 3 :=
  (runS hP V_r425.down c_w426.down (by decide) (by decide))

noncomputable def F_r426 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 5), (23, 1), (31, 1)]
noncomputable def V_r426 : PLift (RootS F_r426 F_r426 (IV F_r426) = true) := ⟨by decide +kernel⟩
noncomputable def c_w427 : PLift (GW 3 F_r426 41 0 (IV F_r426) [] = true) := ⟨by decide +kernel⟩
private lemma n426 (hP : PatsOK PATS) : Ext F_r426 41 0 3 :=
  (runS hP V_r426.down c_w427.down (by decide) (by decide))

noncomputable def F_r427 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 5), (23, 1), (31, 2)]
noncomputable def G_r427 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 1), (31, 2)]
noncomputable def V_r427 : PLift (RootS F_r427 G_r427 (IV G_r427) = true) := ⟨by decide +kernel⟩
noncomputable def c_w428 : PLift (GW 3 F_r427 41 0 (IV G_r427) [] = true) := ⟨by decide +kernel⟩
private lemma n427 (hP : PatsOK PATS) : Ext F_r427 41 0 3 :=
  (runS hP V_r427.down c_w428.down (by decide) (by decide))

noncomputable def F_r428 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 5), (23, 2), (31, 1)]
noncomputable def G_r428 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 2), (31, 1)]
noncomputable def V_r428 : PLift (RootS F_r428 G_r428 (IV G_r428) = true) := ⟨by decide +kernel⟩
noncomputable def c_w429 : PLift (GW 3 F_r428 41 0 (IV G_r428) [] = true) := ⟨by decide +kernel⟩
private lemma n428 (hP : PatsOK PATS) : Ext F_r428 41 0 3 :=
  (runS hP V_r428.down c_w429.down (by decide) (by decide))

noncomputable def F_r429 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 6), (23, 1), (31, 1)]
noncomputable def V_r429 : PLift (RootS F_r429 F_r429 (IV F_r429) = true) := ⟨by decide +kernel⟩
noncomputable def c_w430 : PLift (GW 3 F_r429 41 0 (IV F_r429) [] = true) := ⟨by decide +kernel⟩
private lemma n429 (hP : PatsOK PATS) : Ext F_r429 41 0 3 :=
  (runS hP V_r429.down c_w430.down (by decide) (by decide))

noncomputable def F_r430 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 7), (23, 1), (31, 1)]
noncomputable def G_r430 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 6), (23, 1), (31, 1)]
noncomputable def V_r430 : PLift (RootS F_r430 G_r430 (IV G_r430) = true) := ⟨by decide +kernel⟩
noncomputable def c_w431 : PLift (GW 3 F_r430 41 0 (IV G_r430) [] = true) := ⟨by decide +kernel⟩
private lemma n430 (hP : PatsOK PATS) : Ext F_r430 41 0 3 :=
  (runS hP V_r430.down c_w431.down (by decide) (by decide))

noncomputable def F_r431 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r431 : PLift (RootS F_r431 F_r431 (IV F_r431) = true) := ⟨by decide +kernel⟩
noncomputable def c_w432 : PLift (GW 3 F_r431 41 0 (IV F_r431) [] = true) := ⟨by decide +kernel⟩
private lemma n431 (hP : PatsOK PATS) : Ext F_r431 41 0 3 :=
  (runS hP V_r431.down c_w432.down (by decide) (by decide))

noncomputable def F_r432 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r432 : PLift (RootS F_r432 F_r432 (IV F_r432) = true) := ⟨by decide +kernel⟩
noncomputable def c_w433 : PLift (GW 3 F_r432 41 0 (IV F_r432) [] = true) := ⟨by decide +kernel⟩
private lemma n432 (hP : PatsOK PATS) : Ext F_r432 41 0 3 :=
  (runS hP V_r432.down c_w433.down (by decide) (by decide))

noncomputable def F_r433 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 1), (31, 3)]
noncomputable def V_r433 : PLift (RootS F_r433 F_r433 (IV F_r433) = true) := ⟨by decide +kernel⟩
noncomputable def c_w434 : PLift (GW 3 F_r433 41 0 (IV F_r433) [] = true) := ⟨by decide +kernel⟩
private lemma n433 (hP : PatsOK PATS) : Ext F_r433 41 0 3 :=
  (runS hP V_r433.down c_w434.down (by decide) (by decide))

noncomputable def F_r434 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 1), (31, 4)]
noncomputable def V_r434 : PLift (RootS F_r434 F_r434 (IV F_r434) = true) := ⟨by decide +kernel⟩
noncomputable def c_w435 : PLift (GW 3 F_r434 41 0 (IV F_r434) [] = true) := ⟨by decide +kernel⟩
private lemma n434 (hP : PatsOK PATS) : Ext F_r434 41 0 3 :=
  (runS hP V_r434.down c_w435.down (by decide) (by decide))

noncomputable def F_r435 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 1), (31, 5)]
noncomputable def V_r435 : PLift (RootS F_r435 F_r435 (IV F_r435) = true) := ⟨by decide +kernel⟩
noncomputable def c_w436 : PLift (GW 3 F_r435 41 0 (IV F_r435) [] = true) := ⟨by decide +kernel⟩
private lemma n435 (hP : PatsOK PATS) : Ext F_r435 41 0 3 :=
  (runS hP V_r435.down c_w436.down (by decide) (by decide))

noncomputable def F_r436 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r436 : PLift (RootS F_r436 F_r436 (IV F_r436) = true) := ⟨by decide +kernel⟩
noncomputable def c_w437 : PLift (GW 3 F_r436 41 0 (IV F_r436) [] = true) := ⟨by decide +kernel⟩
private lemma n436 (hP : PatsOK PATS) : Ext F_r436 41 0 3 :=
  (runS hP V_r436.down c_w437.down (by decide) (by decide))

noncomputable def F_r437 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 2), (31, 2)]
noncomputable def V_r437 : PLift (RootS F_r437 F_r437 (IV F_r437) = true) := ⟨by decide +kernel⟩
noncomputable def c_w438 : PLift (GW 3 F_r437 41 0 (IV F_r437) [] = true) := ⟨by decide +kernel⟩
private lemma n437 (hP : PatsOK PATS) : Ext F_r437 41 0 3 :=
  (runS hP V_r437.down c_w438.down (by decide) (by decide))

noncomputable def F_r438 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 2), (31, 3)]
noncomputable def V_r438 : PLift (RootS F_r438 F_r438 (IV F_r438) = true) := ⟨by decide +kernel⟩
noncomputable def c_w439 : PLift (GW 3 F_r438 41 0 (IV F_r438) [] = true) := ⟨by decide +kernel⟩
private lemma n438 (hP : PatsOK PATS) : Ext F_r438 41 0 3 :=
  (runS hP V_r438.down c_w439.down (by decide) (by decide))

noncomputable def F_r439 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 2), (31, 4)]
noncomputable def G_r439 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 4)]
noncomputable def V_r439 : PLift (RootS F_r439 G_r439 (IV G_r439) = true) := ⟨by decide +kernel⟩
noncomputable def c_w440 : PLift (GW 3 F_r439 41 0 (IV G_r439) [] = true) := ⟨by decide +kernel⟩
private lemma n439 (hP : PatsOK PATS) : Ext F_r439 41 0 3 :=
  (runS hP V_r439.down c_w440.down (by decide) (by decide))

noncomputable def F_r440 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 3), (31, 1)]
noncomputable def V_r440 : PLift (RootS F_r440 F_r440 (IV F_r440) = true) := ⟨by decide +kernel⟩
noncomputable def c_w441 : PLift (GW 3 F_r440 41 0 (IV F_r440) [] = true) := ⟨by decide +kernel⟩
private lemma n440 (hP : PatsOK PATS) : Ext F_r440 41 0 3 :=
  (runS hP V_r440.down c_w441.down (by decide) (by decide))

noncomputable def F_r441 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 3), (31, 2)]
noncomputable def V_r441 : PLift (RootS F_r441 F_r441 (IV F_r441) = true) := ⟨by decide +kernel⟩
noncomputable def c_w442 : PLift (GW 3 F_r441 41 0 (IV F_r441) [] = true) := ⟨by decide +kernel⟩
private lemma n441 (hP : PatsOK PATS) : Ext F_r441 41 0 3 :=
  (runS hP V_r441.down c_w442.down (by decide) (by decide))

noncomputable def F_r442 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 3), (31, 3)]
noncomputable def G_r442 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 3), (31, 3)]
noncomputable def V_r442 : PLift (RootS F_r442 G_r442 (IV G_r442) = true) := ⟨by decide +kernel⟩
noncomputable def c_w443 : PLift (GW 3 F_r442 41 0 (IV G_r442) [] = true) := ⟨by decide +kernel⟩
private lemma n442 (hP : PatsOK PATS) : Ext F_r442 41 0 3 :=
  (runS hP V_r442.down c_w443.down (by decide) (by decide))

noncomputable def F_r443 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 4), (31, 1)]
noncomputable def V_r443 : PLift (RootS F_r443 F_r443 (IV F_r443) = true) := ⟨by decide +kernel⟩
noncomputable def c_w444 : PLift (GW 3 F_r443 41 0 (IV F_r443) [] = true) := ⟨by decide +kernel⟩
private lemma n443 (hP : PatsOK PATS) : Ext F_r443 41 0 3 :=
  (runS hP V_r443.down c_w444.down (by decide) (by decide))

noncomputable def F_r444 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 4), (31, 2)]
noncomputable def G_r444 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 4), (31, 2)]
noncomputable def V_r444 : PLift (RootS F_r444 G_r444 (IV G_r444) = true) := ⟨by decide +kernel⟩
noncomputable def c_w445 : PLift (GW 3 F_r444 41 0 (IV G_r444) [] = true) := ⟨by decide +kernel⟩
private lemma n444 (hP : PatsOK PATS) : Ext F_r444 41 0 3 :=
  (runS hP V_r444.down c_w445.down (by decide) (by decide))

noncomputable def F_r445 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 1), (23, 5), (31, 1)]
noncomputable def V_r445 : PLift (RootS F_r445 F_r445 (IV F_r445) = true) := ⟨by decide +kernel⟩
noncomputable def c_w446 : PLift (GW 3 F_r445 41 0 (IV F_r445) [] = true) := ⟨by decide +kernel⟩
private lemma n445 (hP : PatsOK PATS) : Ext F_r445 41 0 3 :=
  (runS hP V_r445.down c_w446.down (by decide) (by decide))

noncomputable def F_r446 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r446 : PLift (RootS F_r446 F_r446 (IV F_r446) = true) := ⟨by decide +kernel⟩
noncomputable def c_w447 : PLift (GW 3 F_r446 41 0 (IV F_r446) [] = true) := ⟨by decide +kernel⟩
private lemma n446 (hP : PatsOK PATS) : Ext F_r446 41 0 3 :=
  (runS hP V_r446.down c_w447.down (by decide) (by decide))

noncomputable def F_r447 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 1), (31, 2)]
noncomputable def V_r447 : PLift (RootS F_r447 F_r447 (IV F_r447) = true) := ⟨by decide +kernel⟩
noncomputable def c_w448 : PLift (GW 3 F_r447 41 0 (IV F_r447) [] = true) := ⟨by decide +kernel⟩
private lemma n447 (hP : PatsOK PATS) : Ext F_r447 41 0 3 :=
  (runS hP V_r447.down c_w448.down (by decide) (by decide))

noncomputable def F_r448 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 1), (31, 3)]
noncomputable def V_r448 : PLift (RootS F_r448 F_r448 (IV F_r448) = true) := ⟨by decide +kernel⟩
noncomputable def c_w449 : PLift (GW 3 F_r448 41 0 (IV F_r448) [] = true) := ⟨by decide +kernel⟩
private lemma n448 (hP : PatsOK PATS) : Ext F_r448 41 0 3 :=
  (runS hP V_r448.down c_w449.down (by decide) (by decide))

noncomputable def F_r449 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 1), (31, 4)]
noncomputable def G_r449 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 4)]
noncomputable def V_r449 : PLift (RootS F_r449 G_r449 (IV G_r449) = true) := ⟨by decide +kernel⟩
noncomputable def c_w450 : PLift (GW 3 F_r449 41 0 (IV G_r449) [] = true) := ⟨by decide +kernel⟩
private lemma n449 (hP : PatsOK PATS) : Ext F_r449 41 0 3 :=
  (runS hP V_r449.down c_w450.down (by decide) (by decide))

noncomputable def F_r450 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 2), (31, 1)]
noncomputable def V_r450 : PLift (RootS F_r450 F_r450 (IV F_r450) = true) := ⟨by decide +kernel⟩
noncomputable def c_w451 : PLift (GW 3 F_r450 41 0 (IV F_r450) [] = true) := ⟨by decide +kernel⟩
private lemma n450 (hP : PatsOK PATS) : Ext F_r450 41 0 3 :=
  (runS hP V_r450.down c_w451.down (by decide) (by decide))

noncomputable def F_r451 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 2), (31, 2)]
noncomputable def V_r451 : PLift (RootS F_r451 F_r451 (IV F_r451) = true) := ⟨by decide +kernel⟩
noncomputable def c_w452 : PLift (GW 3 F_r451 41 0 (IV F_r451) [] = true) := ⟨by decide +kernel⟩
private lemma n451 (hP : PatsOK PATS) : Ext F_r451 41 0 3 :=
  (runS hP V_r451.down c_w452.down (by decide) (by decide))

noncomputable def F_r452 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 2), (31, 3)]
noncomputable def G_r452 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 2), (31, 3)]
noncomputable def V_r452 : PLift (RootS F_r452 G_r452 (IV G_r452) = true) := ⟨by decide +kernel⟩
noncomputable def c_w453 : PLift (GW 3 F_r452 41 0 (IV G_r452) [] = true) := ⟨by decide +kernel⟩
private lemma n452 (hP : PatsOK PATS) : Ext F_r452 41 0 3 :=
  (runS hP V_r452.down c_w453.down (by decide) (by decide))

noncomputable def F_r453 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 3), (31, 1)]
noncomputable def V_r453 : PLift (RootS F_r453 F_r453 (IV F_r453) = true) := ⟨by decide +kernel⟩
noncomputable def c_w454 : PLift (GW 3 F_r453 41 0 (IV F_r453) [] = true) := ⟨by decide +kernel⟩
private lemma n453 (hP : PatsOK PATS) : Ext F_r453 41 0 3 :=
  (runS hP V_r453.down c_w454.down (by decide) (by decide))

noncomputable def F_r454 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 3), (31, 2)]
noncomputable def G_r454 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 3), (31, 2)]
noncomputable def V_r454 : PLift (RootS F_r454 G_r454 (IV G_r454) = true) := ⟨by decide +kernel⟩
noncomputable def c_w455 : PLift (GW 3 F_r454 41 0 (IV G_r454) [] = true) := ⟨by decide +kernel⟩
private lemma n454 (hP : PatsOK PATS) : Ext F_r454 41 0 3 :=
  (runS hP V_r454.down c_w455.down (by decide) (by decide))

noncomputable def F_r455 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 4), (31, 1)]
noncomputable def G_r455 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 4), (31, 1)]
noncomputable def V_r455 : PLift (RootS F_r455 G_r455 (IV G_r455) = true) := ⟨by decide +kernel⟩
noncomputable def c_w456 : PLift (GW 3 F_r455 41 0 (IV G_r455) [] = true) := ⟨by decide +kernel⟩
private lemma n455 (hP : PatsOK PATS) : Ext F_r455 41 0 3 :=
  (runS hP V_r455.down c_w456.down (by decide) (by decide))

noncomputable def F_r456 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 5), (31, 1)]
noncomputable def G_r456 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 5), (31, 1)]
noncomputable def V_r456 : PLift (RootS F_r456 G_r456 (IV G_r456) = true) := ⟨by decide +kernel⟩
noncomputable def c_w457 : PLift (GW 3 F_r456 41 0 (IV G_r456) [] = true) := ⟨by decide +kernel⟩
private lemma n456 (hP : PatsOK PATS) : Ext F_r456 41 0 3 :=
  (runS hP V_r456.down c_w457.down (by decide) (by decide))

noncomputable def F_r457 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 3), (23, 1), (31, 1)]
noncomputable def V_r457 : PLift (RootS F_r457 F_r457 (IV F_r457) = true) := ⟨by decide +kernel⟩
noncomputable def c_w458 : PLift (GW 3 F_r457 41 0 (IV F_r457) [] = true) := ⟨by decide +kernel⟩
private lemma n457 (hP : PatsOK PATS) : Ext F_r457 41 0 3 :=
  (runS hP V_r457.down c_w458.down (by decide) (by decide))

noncomputable def F_r458 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 3), (23, 1), (31, 2)]
noncomputable def V_r458 : PLift (RootS F_r458 F_r458 (IV F_r458) = true) := ⟨by decide +kernel⟩
noncomputable def c_w459 : PLift (GW 3 F_r458 41 0 (IV F_r458) [] = true) := ⟨by decide +kernel⟩
private lemma n458 (hP : PatsOK PATS) : Ext F_r458 41 0 3 :=
  (runS hP V_r458.down c_w459.down (by decide) (by decide))

noncomputable def F_r459 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 3), (23, 1), (31, 3)]
noncomputable def G_r459 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 1), (31, 3)]
noncomputable def V_r459 : PLift (RootS F_r459 G_r459 (IV G_r459) = true) := ⟨by decide +kernel⟩
noncomputable def c_w460 : PLift (GW 3 F_r459 41 0 (IV G_r459) [] = true) := ⟨by decide +kernel⟩
private lemma n459 (hP : PatsOK PATS) : Ext F_r459 41 0 3 :=
  (runS hP V_r459.down c_w460.down (by decide) (by decide))

noncomputable def F_r460 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 3), (23, 2), (31, 1)]
noncomputable def V_r460 : PLift (RootS F_r460 F_r460 (IV F_r460) = true) := ⟨by decide +kernel⟩
noncomputable def c_w461 : PLift (GW 3 F_r460 41 0 (IV F_r460) [] = true) := ⟨by decide +kernel⟩
private lemma n460 (hP : PatsOK PATS) : Ext F_r460 41 0 3 :=
  (runS hP V_r460.down c_w461.down (by decide) (by decide))

noncomputable def F_r461 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 3), (23, 2), (31, 2)]
noncomputable def G_r461 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r461 : PLift (RootS F_r461 G_r461 (IV G_r461) = true) := ⟨by decide +kernel⟩
noncomputable def c_w462 : PLift (GW 3 F_r461 41 0 (IV G_r461) [] = true) := ⟨by decide +kernel⟩
private lemma n461 (hP : PatsOK PATS) : Ext F_r461 41 0 3 :=
  (runS hP V_r461.down c_w462.down (by decide) (by decide))

noncomputable def F_r462 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 3), (23, 3), (31, 1)]
noncomputable def G_r462 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 3), (31, 1)]
noncomputable def V_r462 : PLift (RootS F_r462 G_r462 (IV G_r462) = true) := ⟨by decide +kernel⟩
noncomputable def c_w463 : PLift (GW 3 F_r462 41 0 (IV G_r462) [] = true) := ⟨by decide +kernel⟩
private lemma n462 (hP : PatsOK PATS) : Ext F_r462 41 0 3 :=
  (runS hP V_r462.down c_w463.down (by decide) (by decide))

noncomputable def F_r463 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 3), (23, 3), (31, 2)]
noncomputable def G_r463 : List (ℕ × ℕ) := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 2)]
noncomputable def V_r463 : PLift (RootS F_r463 G_r463 (IV G_r463) = true) := ⟨by decide +kernel⟩
noncomputable def c_w464 : PLift (GW 3 F_r463 41 0 (IV G_r463) [] = true) := ⟨by decide +kernel⟩
private lemma n463 (hP : PatsOK PATS) : Ext F_r463 41 0 3 :=
  (runS hP V_r463.down c_w464.down (by decide) (by decide))

noncomputable def F_r464 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 3), (23, 4), (31, 1)]
noncomputable def G_r464 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 4), (31, 1)]
noncomputable def V_r464 : PLift (RootS F_r464 G_r464 (IV G_r464) = true) := ⟨by decide +kernel⟩
noncomputable def c_w465 : PLift (GW 3 F_r464 41 0 (IV G_r464) [] = true) := ⟨by decide +kernel⟩
private lemma n464 (hP : PatsOK PATS) : Ext F_r464 41 0 3 :=
  (runS hP V_r464.down c_w465.down (by decide) (by decide))

noncomputable def F_r465 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 4), (23, 1), (31, 1)]
noncomputable def V_r465 : PLift (RootS F_r465 F_r465 (IV F_r465) = true) := ⟨by decide +kernel⟩
noncomputable def c_w466 : PLift (GW 3 F_r465 41 0 (IV F_r465) [] = true) := ⟨by decide +kernel⟩
private lemma n465 (hP : PatsOK PATS) : Ext F_r465 41 0 3 :=
  (runS hP V_r465.down c_w466.down (by decide) (by decide))

noncomputable def F_r466 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 4), (23, 1), (31, 2)]
noncomputable def G_r466 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 1), (31, 2)]
noncomputable def V_r466 : PLift (RootS F_r466 G_r466 (IV G_r466) = true) := ⟨by decide +kernel⟩
noncomputable def c_w467 : PLift (GW 3 F_r466 41 0 (IV G_r466) [] = true) := ⟨by decide +kernel⟩
private lemma n466 (hP : PatsOK PATS) : Ext F_r466 41 0 3 :=
  (runS hP V_r466.down c_w467.down (by decide) (by decide))

noncomputable def F_r467 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 4), (23, 1), (31, 3)]
noncomputable def G_r467 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 1), (31, 3)]
noncomputable def V_r467 : PLift (RootS F_r467 G_r467 (IV G_r467) = true) := ⟨by decide +kernel⟩
noncomputable def c_w468 : PLift (GW 3 F_r467 41 0 (IV G_r467) [] = true) := ⟨by decide +kernel⟩
private lemma n467 (hP : PatsOK PATS) : Ext F_r467 41 0 3 :=
  (runS hP V_r467.down c_w468.down (by decide) (by decide))

noncomputable def F_r468 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 4), (23, 2), (31, 1)]
noncomputable def G_r468 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 2), (31, 1)]
noncomputable def V_r468 : PLift (RootS F_r468 G_r468 (IV G_r468) = true) := ⟨by decide +kernel⟩
noncomputable def c_w469 : PLift (GW 3 F_r468 41 0 (IV G_r468) [] = true) := ⟨by decide +kernel⟩
private lemma n468 (hP : PatsOK PATS) : Ext F_r468 41 0 3 :=
  (runS hP V_r468.down c_w469.down (by decide) (by decide))

noncomputable def F_r469 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 4), (23, 2), (31, 2)]
noncomputable def G_r469 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r469 : PLift (RootS F_r469 G_r469 (IV G_r469) = true) := ⟨by decide +kernel⟩
noncomputable def c_w470 : PLift (GW 3 F_r469 41 0 (IV G_r469) [] = true) := ⟨by decide +kernel⟩
private lemma n469 (hP : PatsOK PATS) : Ext F_r469 41 0 3 :=
  (runS hP V_r469.down c_w470.down (by decide) (by decide))

noncomputable def F_r470 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 4), (23, 3), (31, 1)]
noncomputable def G_r470 : List (ℕ × ℕ) := [(3, 1), (5, 4), (17, 4), (23, 3), (31, 1)]
noncomputable def V_r470 : PLift (RootS F_r470 G_r470 (IV G_r470) = true) := ⟨by decide +kernel⟩
noncomputable def c_w471 : PLift (GW 3 F_r470 41 0 (IV G_r470) [] = true) := ⟨by decide +kernel⟩
private lemma n470 (hP : PatsOK PATS) : Ext F_r470 41 0 3 :=
  (runS hP V_r470.down c_w471.down (by decide) (by decide))

noncomputable def F_r471 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 5), (23, 1), (31, 1)]
noncomputable def V_r471 : PLift (RootS F_r471 F_r471 (IV F_r471) = true) := ⟨by decide +kernel⟩
noncomputable def c_w472 : PLift (GW 3 F_r471 41 0 (IV F_r471) [] = true) := ⟨by decide +kernel⟩
private lemma n471 (hP : PatsOK PATS) : Ext F_r471 41 0 3 :=
  (runS hP V_r471.down c_w472.down (by decide) (by decide))

noncomputable def F_r472 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 5), (23, 1), (31, 2)]
noncomputable def G_r472 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 1), (31, 2)]
noncomputable def V_r472 : PLift (RootS F_r472 G_r472 (IV G_r472) = true) := ⟨by decide +kernel⟩
noncomputable def c_w473 : PLift (GW 3 F_r472 41 0 (IV G_r472) [] = true) := ⟨by decide +kernel⟩
private lemma n472 (hP : PatsOK PATS) : Ext F_r472 41 0 3 :=
  (runS hP V_r472.down c_w473.down (by decide) (by decide))

noncomputable def F_r473 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 5), (23, 2), (31, 1)]
noncomputable def G_r473 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 5), (23, 2), (31, 1)]
noncomputable def V_r473 : PLift (RootS F_r473 G_r473 (IV G_r473) = true) := ⟨by decide +kernel⟩
noncomputable def c_w474 : PLift (GW 3 F_r473 41 0 (IV G_r473) [] = true) := ⟨by decide +kernel⟩
private lemma n473 (hP : PatsOK PATS) : Ext F_r473 41 0 3 :=
  (runS hP V_r473.down c_w474.down (by decide) (by decide))

noncomputable def F_r474 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 6), (23, 1), (31, 1)]
noncomputable def G_r474 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 6), (23, 1), (31, 1)]
noncomputable def V_r474 : PLift (RootS F_r474 G_r474 (IV G_r474) = true) := ⟨by decide +kernel⟩
noncomputable def c_w475 : PLift (GW 3 F_r474 41 0 (IV G_r474) [] = true) := ⟨by decide +kernel⟩
private lemma n474 (hP : PatsOK PATS) : Ext F_r474 41 0 3 :=
  (runS hP V_r474.down c_w475.down (by decide) (by decide))

noncomputable def F_r475 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r475 : PLift (RootS F_r475 F_r475 (IV F_r475) = true) := ⟨by decide +kernel⟩
noncomputable def c_w476 : PLift (GW 3 F_r475 41 0 (IV F_r475) [] = true) := ⟨by decide +kernel⟩
private lemma n475 (hP : PatsOK PATS) : Ext F_r475 41 0 3 :=
  (runS hP V_r475.down c_w476.down (by decide) (by decide))

noncomputable def F_r476 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r476 : PLift (RootS F_r476 F_r476 (IV F_r476) = true) := ⟨by decide +kernel⟩
noncomputable def c_w477 : PLift (GW 3 F_r476 41 0 (IV F_r476) [] = true) := ⟨by decide +kernel⟩
private lemma n476 (hP : PatsOK PATS) : Ext F_r476 41 0 3 :=
  (runS hP V_r476.down c_w477.down (by decide) (by decide))

noncomputable def F_r477 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 1), (31, 3)]
noncomputable def V_r477 : PLift (RootS F_r477 F_r477 (IV F_r477) = true) := ⟨by decide +kernel⟩
noncomputable def c_w478 : PLift (GW 3 F_r477 41 0 (IV F_r477) [] = true) := ⟨by decide +kernel⟩
private lemma n477 (hP : PatsOK PATS) : Ext F_r477 41 0 3 :=
  (runS hP V_r477.down c_w478.down (by decide) (by decide))

noncomputable def F_r478 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 1), (31, 4)]
noncomputable def V_r478 : PLift (RootS F_r478 F_r478 (IV F_r478) = true) := ⟨by decide +kernel⟩
noncomputable def c_w479 : PLift (GW 3 F_r478 41 0 (IV F_r478) [] = true) := ⟨by decide +kernel⟩
private lemma n478 (hP : PatsOK PATS) : Ext F_r478 41 0 3 :=
  (runS hP V_r478.down c_w479.down (by decide) (by decide))

noncomputable def F_r479 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 1), (31, 5)]
noncomputable def V_r479 : PLift (RootS F_r479 F_r479 (IV F_r479) = true) := ⟨by decide +kernel⟩
noncomputable def c_w480 : PLift (GW 3 F_r479 41 0 (IV F_r479) [] = true) := ⟨by decide +kernel⟩
private lemma n479 (hP : PatsOK PATS) : Ext F_r479 41 0 3 :=
  (runS hP V_r479.down c_w480.down (by decide) (by decide))

noncomputable def F_r480 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r480 : PLift (RootS F_r480 F_r480 (IV F_r480) = true) := ⟨by decide +kernel⟩
noncomputable def c_w481 : PLift (GW 3 F_r480 41 0 (IV F_r480) [] = true) := ⟨by decide +kernel⟩
private lemma n480 (hP : PatsOK PATS) : Ext F_r480 41 0 3 :=
  (runS hP V_r480.down c_w481.down (by decide) (by decide))

noncomputable def F_r481 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 2), (31, 2)]
noncomputable def V_r481 : PLift (RootS F_r481 F_r481 (IV F_r481) = true) := ⟨by decide +kernel⟩
noncomputable def c_w482 : PLift (GW 3 F_r481 41 0 (IV F_r481) [] = true) := ⟨by decide +kernel⟩
private lemma n481 (hP : PatsOK PATS) : Ext F_r481 41 0 3 :=
  (runS hP V_r481.down c_w482.down (by decide) (by decide))

noncomputable def F_r482 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 2), (31, 3)]
noncomputable def V_r482 : PLift (RootS F_r482 F_r482 (IV F_r482) = true) := ⟨by decide +kernel⟩
noncomputable def c_w483 : PLift (GW 3 F_r482 41 0 (IV F_r482) [] = true) := ⟨by decide +kernel⟩
private lemma n482 (hP : PatsOK PATS) : Ext F_r482 41 0 3 :=
  (runS hP V_r482.down c_w483.down (by decide) (by decide))

noncomputable def F_r483 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 2), (31, 4)]
noncomputable def G_r483 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 4)]
noncomputable def V_r483 : PLift (RootS F_r483 G_r483 (IV G_r483) = true) := ⟨by decide +kernel⟩
noncomputable def c_w484 : PLift (GW 3 F_r483 41 0 (IV G_r483) [] = true) := ⟨by decide +kernel⟩
private lemma n483 (hP : PatsOK PATS) : Ext F_r483 41 0 3 :=
  (runS hP V_r483.down c_w484.down (by decide) (by decide))

noncomputable def F_r484 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 3), (31, 1)]
noncomputable def V_r484 : PLift (RootS F_r484 F_r484 (IV F_r484) = true) := ⟨by decide +kernel⟩
noncomputable def c_w485 : PLift (GW 3 F_r484 41 0 (IV F_r484) [] = true) := ⟨by decide +kernel⟩
private lemma n484 (hP : PatsOK PATS) : Ext F_r484 41 0 3 :=
  (runS hP V_r484.down c_w485.down (by decide) (by decide))

noncomputable def F_r485 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 3), (31, 2)]
noncomputable def V_r485 : PLift (RootS F_r485 F_r485 (IV F_r485) = true) := ⟨by decide +kernel⟩
noncomputable def c_w486 : PLift (GW 3 F_r485 41 0 (IV F_r485) [] = true) := ⟨by decide +kernel⟩
private lemma n485 (hP : PatsOK PATS) : Ext F_r485 41 0 3 :=
  (runS hP V_r485.down c_w486.down (by decide) (by decide))

noncomputable def F_r486 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 3), (31, 3)]
noncomputable def G_r486 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 1), (23, 3), (31, 3)]
noncomputable def V_r486 : PLift (RootS F_r486 G_r486 (IV G_r486) = true) := ⟨by decide +kernel⟩
noncomputable def c_w487 : PLift (GW 3 F_r486 41 0 (IV G_r486) [] = true) := ⟨by decide +kernel⟩
private lemma n486 (hP : PatsOK PATS) : Ext F_r486 41 0 3 :=
  (runS hP V_r486.down c_w487.down (by decide) (by decide))

noncomputable def F_r487 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 4), (31, 1)]
noncomputable def V_r487 : PLift (RootS F_r487 F_r487 (IV F_r487) = true) := ⟨by decide +kernel⟩
noncomputable def c_w488 : PLift (GW 3 F_r487 41 0 (IV F_r487) [] = true) := ⟨by decide +kernel⟩
private lemma n487 (hP : PatsOK PATS) : Ext F_r487 41 0 3 :=
  (runS hP V_r487.down c_w488.down (by decide) (by decide))

noncomputable def F_r488 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 4), (31, 2)]
noncomputable def G_r488 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 1), (23, 4), (31, 2)]
noncomputable def V_r488 : PLift (RootS F_r488 G_r488 (IV G_r488) = true) := ⟨by decide +kernel⟩
noncomputable def c_w489 : PLift (GW 3 F_r488 41 0 (IV G_r488) [] = true) := ⟨by decide +kernel⟩
private lemma n488 (hP : PatsOK PATS) : Ext F_r488 41 0 3 :=
  (runS hP V_r488.down c_w489.down (by decide) (by decide))

noncomputable def F_r489 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 5), (31, 1)]
noncomputable def V_r489 : PLift (RootS F_r489 F_r489 (IV F_r489) = true) := ⟨by decide +kernel⟩
noncomputable def c_w490 : PLift (GW 3 F_r489 41 0 (IV F_r489) [] = true) := ⟨by decide +kernel⟩
private lemma n489 (hP : PatsOK PATS) : Ext F_r489 41 0 3 :=
  (runS hP V_r489.down c_w490.down (by decide) (by decide))

noncomputable def F_r490 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r490 : PLift (RootS F_r490 F_r490 (IV F_r490) = true) := ⟨by decide +kernel⟩
noncomputable def c_w491 : PLift (GW 3 F_r490 41 0 (IV F_r490) [] = true) := ⟨by decide +kernel⟩
private lemma n490 (hP : PatsOK PATS) : Ext F_r490 41 0 3 :=
  (runS hP V_r490.down c_w491.down (by decide) (by decide))

noncomputable def F_r491 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 1), (31, 2)]
noncomputable def V_r491 : PLift (RootS F_r491 F_r491 (IV F_r491) = true) := ⟨by decide +kernel⟩
noncomputable def c_w492 : PLift (GW 3 F_r491 41 0 (IV F_r491) [] = true) := ⟨by decide +kernel⟩
private lemma n491 (hP : PatsOK PATS) : Ext F_r491 41 0 3 :=
  (runS hP V_r491.down c_w492.down (by decide) (by decide))

noncomputable def F_r492 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 1), (31, 3)]
noncomputable def V_r492 : PLift (RootS F_r492 F_r492 (IV F_r492) = true) := ⟨by decide +kernel⟩
noncomputable def c_w493 : PLift (GW 3 F_r492 41 0 (IV F_r492) [] = true) := ⟨by decide +kernel⟩
private lemma n492 (hP : PatsOK PATS) : Ext F_r492 41 0 3 :=
  (runS hP V_r492.down c_w493.down (by decide) (by decide))

noncomputable def F_r493 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 1), (31, 4)]
noncomputable def G_r493 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 4)]
noncomputable def V_r493 : PLift (RootS F_r493 G_r493 (IV G_r493) = true) := ⟨by decide +kernel⟩
noncomputable def c_w494 : PLift (GW 3 F_r493 41 0 (IV G_r493) [] = true) := ⟨by decide +kernel⟩
private lemma n493 (hP : PatsOK PATS) : Ext F_r493 41 0 3 :=
  (runS hP V_r493.down c_w494.down (by decide) (by decide))

noncomputable def F_r494 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 2), (31, 1)]
noncomputable def V_r494 : PLift (RootS F_r494 F_r494 (IV F_r494) = true) := ⟨by decide +kernel⟩
noncomputable def c_w495 : PLift (GW 3 F_r494 41 0 (IV F_r494) [] = true) := ⟨by decide +kernel⟩
private lemma n494 (hP : PatsOK PATS) : Ext F_r494 41 0 3 :=
  (runS hP V_r494.down c_w495.down (by decide) (by decide))

noncomputable def F_r495 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 2), (31, 2)]
noncomputable def G_r495 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 2), (31, 2)]
noncomputable def V_r495 : PLift (RootS F_r495 G_r495 (IV G_r495) = true) := ⟨by decide +kernel⟩
noncomputable def c_w496 : PLift (GW 3 F_r495 41 0 (IV G_r495) [] = true) := ⟨by decide +kernel⟩
private lemma n495 (hP : PatsOK PATS) : Ext F_r495 41 0 3 :=
  (runS hP V_r495.down c_w496.down (by decide) (by decide))

noncomputable def F_r496 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 2), (31, 3)]
noncomputable def G_r496 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 2), (31, 3)]
noncomputable def V_r496 : PLift (RootS F_r496 G_r496 (IV G_r496) = true) := ⟨by decide +kernel⟩
noncomputable def c_w497 : PLift (GW 3 F_r496 41 0 (IV G_r496) [] = true) := ⟨by decide +kernel⟩
private lemma n496 (hP : PatsOK PATS) : Ext F_r496 41 0 3 :=
  (runS hP V_r496.down c_w497.down (by decide) (by decide))

noncomputable def F_r497 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 3), (31, 1)]
noncomputable def V_r497 : PLift (RootS F_r497 F_r497 (IV F_r497) = true) := ⟨by decide +kernel⟩
noncomputable def c_w498 : PLift (GW 3 F_r497 41 0 (IV F_r497) [] = true) := ⟨by decide +kernel⟩
private lemma n497 (hP : PatsOK PATS) : Ext F_r497 41 0 3 :=
  (runS hP V_r497.down c_w498.down (by decide) (by decide))

noncomputable def F_r498 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 3), (31, 2)]
noncomputable def G_r498 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 2), (23, 3), (31, 2)]
noncomputable def V_r498 : PLift (RootS F_r498 G_r498 (IV G_r498) = true) := ⟨by decide +kernel⟩
noncomputable def c_w499 : PLift (GW 3 F_r498 41 0 (IV G_r498) [] = true) := ⟨by decide +kernel⟩
private lemma n498 (hP : PatsOK PATS) : Ext F_r498 41 0 3 :=
  (runS hP V_r498.down c_w499.down (by decide) (by decide))

noncomputable def F_r499 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 4), (31, 1)]
noncomputable def G_r499 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 2), (23, 4), (31, 1)]
noncomputable def V_r499 : PLift (RootS F_r499 G_r499 (IV G_r499) = true) := ⟨by decide +kernel⟩
noncomputable def c_w500 : PLift (GW 3 F_r499 41 0 (IV G_r499) [] = true) := ⟨by decide +kernel⟩
private lemma n499 (hP : PatsOK PATS) : Ext F_r499 41 0 3 :=
  (runS hP V_r499.down c_w500.down (by decide) (by decide))

noncomputable def F_r500 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 1), (31, 1)]
noncomputable def V_r500 : PLift (RootS F_r500 F_r500 (IV F_r500) = true) := ⟨by decide +kernel⟩
noncomputable def c_w501 : PLift (GW 3 F_r500 41 0 (IV F_r500) [] = true) := ⟨by decide +kernel⟩
private lemma n500 (hP : PatsOK PATS) : Ext F_r500 41 0 3 :=
  (runS hP V_r500.down c_w501.down (by decide) (by decide))

noncomputable def F_r501 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 1), (31, 2)]
noncomputable def V_r501 : PLift (RootS F_r501 F_r501 (IV F_r501) = true) := ⟨by decide +kernel⟩
noncomputable def c_w502 : PLift (GW 3 F_r501 41 0 (IV F_r501) [] = true) := ⟨by decide +kernel⟩
private lemma n501 (hP : PatsOK PATS) : Ext F_r501 41 0 3 :=
  (runS hP V_r501.down c_w502.down (by decide) (by decide))

noncomputable def F_r502 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 1), (31, 3)]
noncomputable def G_r502 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 1), (31, 3)]
noncomputable def V_r502 : PLift (RootS F_r502 G_r502 (IV G_r502) = true) := ⟨by decide +kernel⟩
noncomputable def c_w503 : PLift (GW 3 F_r502 41 0 (IV G_r502) [] = true) := ⟨by decide +kernel⟩
private lemma n502 (hP : PatsOK PATS) : Ext F_r502 41 0 3 :=
  (runS hP V_r502.down c_w503.down (by decide) (by decide))

noncomputable def F_r503 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 2), (31, 1)]
noncomputable def V_r503 : PLift (RootS F_r503 F_r503 (IV F_r503) = true) := ⟨by decide +kernel⟩
noncomputable def c_w504 : PLift (GW 3 F_r503 41 0 (IV F_r503) [] = true) := ⟨by decide +kernel⟩
private lemma n503 (hP : PatsOK PATS) : Ext F_r503 41 0 3 :=
  (runS hP V_r503.down c_w504.down (by decide) (by decide))

noncomputable def F_r504 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 2), (31, 2)]
noncomputable def G_r504 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 2), (31, 2)]
noncomputable def V_r504 : PLift (RootS F_r504 G_r504 (IV G_r504) = true) := ⟨by decide +kernel⟩
noncomputable def c_w505 : PLift (GW 3 F_r504 41 0 (IV G_r504) [] = true) := ⟨by decide +kernel⟩
private lemma n504 (hP : PatsOK PATS) : Ext F_r504 41 0 3 :=
  (runS hP V_r504.down c_w505.down (by decide) (by decide))

noncomputable def F_r505 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 3), (31, 1)]
noncomputable def G_r505 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 3), (31, 1)]
noncomputable def V_r505 : PLift (RootS F_r505 G_r505 (IV G_r505) = true) := ⟨by decide +kernel⟩
noncomputable def c_w506 : PLift (GW 3 F_r505 41 0 (IV G_r505) [] = true) := ⟨by decide +kernel⟩
private lemma n505 (hP : PatsOK PATS) : Ext F_r505 41 0 3 :=
  (runS hP V_r505.down c_w506.down (by decide) (by decide))

noncomputable def F_r506 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 4), (23, 1), (31, 1)]
noncomputable def V_r506 : PLift (RootS F_r506 F_r506 (IV F_r506) = true) := ⟨by decide +kernel⟩
noncomputable def c_w507 : PLift (GW 3 F_r506 41 0 (IV F_r506) [] = true) := ⟨by decide +kernel⟩
private lemma n506 (hP : PatsOK PATS) : Ext F_r506 41 0 3 :=
  (runS hP V_r506.down c_w507.down (by decide) (by decide))

noncomputable def F_r507 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 4), (23, 1), (31, 2)]
noncomputable def G_r507 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 1), (31, 2)]
noncomputable def V_r507 : PLift (RootS F_r507 G_r507 (IV G_r507) = true) := ⟨by decide +kernel⟩
noncomputable def c_w508 : PLift (GW 3 F_r507 41 0 (IV G_r507) [] = true) := ⟨by decide +kernel⟩
private lemma n507 (hP : PatsOK PATS) : Ext F_r507 41 0 3 :=
  (runS hP V_r507.down c_w508.down (by decide) (by decide))

noncomputable def F_r508 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 4), (23, 2), (31, 1)]
noncomputable def G_r508 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 2), (31, 1)]
noncomputable def V_r508 : PLift (RootS F_r508 G_r508 (IV G_r508) = true) := ⟨by decide +kernel⟩
noncomputable def c_w509 : PLift (GW 3 F_r508 41 0 (IV G_r508) [] = true) := ⟨by decide +kernel⟩
private lemma n508 (hP : PatsOK PATS) : Ext F_r508 41 0 3 :=
  (runS hP V_r508.down c_w509.down (by decide) (by decide))

noncomputable def F_r509 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 5), (23, 1), (31, 1)]
noncomputable def V_r509 : PLift (RootS F_r509 F_r509 (IV F_r509) = true) := ⟨by decide +kernel⟩
noncomputable def c_w510 : PLift (GW 3 F_r509 41 0 (IV F_r509) [] = true) := ⟨by decide +kernel⟩
private lemma n509 (hP : PatsOK PATS) : Ext F_r509 41 0 3 :=
  (runS hP V_r509.down c_w510.down (by decide) (by decide))

noncomputable def F_r510 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r510 : PLift (RootS F_r510 F_r510 (IV F_r510) = true) := ⟨by decide +kernel⟩
noncomputable def c_w511 : PLift (GW 3 F_r510 41 0 (IV F_r510) [] = true) := ⟨by decide +kernel⟩
private lemma n510 (hP : PatsOK PATS) : Ext F_r510 41 0 3 :=
  (runS hP V_r510.down c_w511.down (by decide) (by decide))

noncomputable def F_r511 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r511 : PLift (RootS F_r511 F_r511 (IV F_r511) = true) := ⟨by decide +kernel⟩
noncomputable def c_w512 : PLift (GW 3 F_r511 41 0 (IV F_r511) [] = true) := ⟨by decide +kernel⟩
private lemma n511 (hP : PatsOK PATS) : Ext F_r511 41 0 3 :=
  (runS hP V_r511.down c_w512.down (by decide) (by decide))

noncomputable def F_r512 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 1), (31, 3)]
noncomputable def V_r512 : PLift (RootS F_r512 F_r512 (IV F_r512) = true) := ⟨by decide +kernel⟩
noncomputable def c_w513 : PLift (GW 3 F_r512 41 0 (IV F_r512) [] = true) := ⟨by decide +kernel⟩
private lemma n512 (hP : PatsOK PATS) : Ext F_r512 41 0 3 :=
  (runS hP V_r512.down c_w513.down (by decide) (by decide))

noncomputable def F_r513 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 1), (31, 4)]
noncomputable def V_r513 : PLift (RootS F_r513 F_r513 (IV F_r513) = true) := ⟨by decide +kernel⟩
noncomputable def c_w514 : PLift (GW 3 F_r513 41 0 (IV F_r513) [] = true) := ⟨by decide +kernel⟩
private lemma n513 (hP : PatsOK PATS) : Ext F_r513 41 0 3 :=
  (runS hP V_r513.down c_w514.down (by decide) (by decide))

noncomputable def F_r514 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r514 : PLift (RootS F_r514 F_r514 (IV F_r514) = true) := ⟨by decide +kernel⟩
noncomputable def c_w515 : PLift (GW 3 F_r514 41 0 (IV F_r514) [] = true) := ⟨by decide +kernel⟩
private lemma n514 (hP : PatsOK PATS) : Ext F_r514 41 0 3 :=
  (runS hP V_r514.down c_w515.down (by decide) (by decide))

noncomputable def F_r515 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 2), (31, 2)]
noncomputable def V_r515 : PLift (RootS F_r515 F_r515 (IV F_r515) = true) := ⟨by decide +kernel⟩
noncomputable def c_w516 : PLift (GW 3 F_r515 41 0 (IV F_r515) [] = true) := ⟨by decide +kernel⟩
private lemma n515 (hP : PatsOK PATS) : Ext F_r515 41 0 3 :=
  (runS hP V_r515.down c_w516.down (by decide) (by decide))

noncomputable def F_r516 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 2), (31, 3)]
noncomputable def G_r516 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 2), (31, 3)]
noncomputable def V_r516 : PLift (RootS F_r516 G_r516 (IV G_r516) = true) := ⟨by decide +kernel⟩
noncomputable def c_w517 : PLift (GW 3 F_r516 41 0 (IV G_r516) [] = true) := ⟨by decide +kernel⟩
private lemma n516 (hP : PatsOK PATS) : Ext F_r516 41 0 3 :=
  (runS hP V_r516.down c_w517.down (by decide) (by decide))

noncomputable def F_r517 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 3), (31, 1)]
noncomputable def V_r517 : PLift (RootS F_r517 F_r517 (IV F_r517) = true) := ⟨by decide +kernel⟩
noncomputable def c_w518 : PLift (GW 3 F_r517 41 0 (IV F_r517) [] = true) := ⟨by decide +kernel⟩
private lemma n517 (hP : PatsOK PATS) : Ext F_r517 41 0 3 :=
  (runS hP V_r517.down c_w518.down (by decide) (by decide))

noncomputable def F_r518 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 3), (31, 2)]
noncomputable def G_r518 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 3), (31, 2)]
noncomputable def V_r518 : PLift (RootS F_r518 G_r518 (IV G_r518) = true) := ⟨by decide +kernel⟩
noncomputable def c_w519 : PLift (GW 3 F_r518 41 0 (IV G_r518) [] = true) := ⟨by decide +kernel⟩
private lemma n518 (hP : PatsOK PATS) : Ext F_r518 41 0 3 :=
  (runS hP V_r518.down c_w519.down (by decide) (by decide))

noncomputable def F_r519 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 4), (31, 1)]
noncomputable def V_r519 : PLift (RootS F_r519 F_r519 (IV F_r519) = true) := ⟨by decide +kernel⟩
noncomputable def c_w520 : PLift (GW 3 F_r519 41 0 (IV F_r519) [] = true) := ⟨by decide +kernel⟩
private lemma n519 (hP : PatsOK PATS) : Ext F_r519 41 0 3 :=
  (runS hP V_r519.down c_w520.down (by decide) (by decide))

noncomputable def F_r520 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r520 : PLift (RootS F_r520 F_r520 (IV F_r520) = true) := ⟨by decide +kernel⟩
noncomputable def c_w521 : PLift (GW 3 F_r520 41 0 (IV F_r520) [] = true) := ⟨by decide +kernel⟩
private lemma n520 (hP : PatsOK PATS) : Ext F_r520 41 0 3 :=
  (runS hP V_r520.down c_w521.down (by decide) (by decide))

noncomputable def F_r521 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 2), (23, 1), (31, 2)]
noncomputable def V_r521 : PLift (RootS F_r521 F_r521 (IV F_r521) = true) := ⟨by decide +kernel⟩
noncomputable def c_w522 : PLift (GW 3 F_r521 41 0 (IV F_r521) [] = true) := ⟨by decide +kernel⟩
private lemma n521 (hP : PatsOK PATS) : Ext F_r521 41 0 3 :=
  (runS hP V_r521.down c_w522.down (by decide) (by decide))

noncomputable def F_r522 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 2), (23, 1), (31, 3)]
noncomputable def G_r522 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 1), (31, 3)]
noncomputable def V_r522 : PLift (RootS F_r522 G_r522 (IV G_r522) = true) := ⟨by decide +kernel⟩
noncomputable def c_w523 : PLift (GW 3 F_r522 41 0 (IV G_r522) [] = true) := ⟨by decide +kernel⟩
private lemma n522 (hP : PatsOK PATS) : Ext F_r522 41 0 3 :=
  (runS hP V_r522.down c_w523.down (by decide) (by decide))

noncomputable def F_r523 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 2), (23, 2), (31, 1)]
noncomputable def V_r523 : PLift (RootS F_r523 F_r523 (IV F_r523) = true) := ⟨by decide +kernel⟩
noncomputable def c_w524 : PLift (GW 3 F_r523 41 0 (IV F_r523) [] = true) := ⟨by decide +kernel⟩
private lemma n523 (hP : PatsOK PATS) : Ext F_r523 41 0 3 :=
  (runS hP V_r523.down c_w524.down (by decide) (by decide))

noncomputable def F_r524 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 2), (23, 2), (31, 2)]
noncomputable def G_r524 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 2), (31, 2)]
noncomputable def V_r524 : PLift (RootS F_r524 G_r524 (IV G_r524) = true) := ⟨by decide +kernel⟩
noncomputable def c_w525 : PLift (GW 3 F_r524 41 0 (IV G_r524) [] = true) := ⟨by decide +kernel⟩
private lemma n524 (hP : PatsOK PATS) : Ext F_r524 41 0 3 :=
  (runS hP V_r524.down c_w525.down (by decide) (by decide))

noncomputable def F_r525 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 2), (23, 3), (31, 1)]
noncomputable def G_r525 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 3), (31, 1)]
noncomputable def V_r525 : PLift (RootS F_r525 G_r525 (IV G_r525) = true) := ⟨by decide +kernel⟩
noncomputable def c_w526 : PLift (GW 3 F_r525 41 0 (IV G_r525) [] = true) := ⟨by decide +kernel⟩
private lemma n525 (hP : PatsOK PATS) : Ext F_r525 41 0 3 :=
  (runS hP V_r525.down c_w526.down (by decide) (by decide))

noncomputable def F_r526 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 3), (23, 1), (31, 1)]
noncomputable def V_r526 : PLift (RootS F_r526 F_r526 (IV F_r526) = true) := ⟨by decide +kernel⟩
noncomputable def c_w527 : PLift (GW 3 F_r526 41 0 (IV F_r526) [] = true) := ⟨by decide +kernel⟩
private lemma n526 (hP : PatsOK PATS) : Ext F_r526 41 0 3 :=
  (runS hP V_r526.down c_w527.down (by decide) (by decide))

noncomputable def F_r527 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 3), (23, 1), (31, 2)]
noncomputable def G_r527 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 1), (31, 2)]
noncomputable def V_r527 : PLift (RootS F_r527 G_r527 (IV G_r527) = true) := ⟨by decide +kernel⟩
noncomputable def c_w528 : PLift (GW 3 F_r527 41 0 (IV G_r527) [] = true) := ⟨by decide +kernel⟩
private lemma n527 (hP : PatsOK PATS) : Ext F_r527 41 0 3 :=
  (runS hP V_r527.down c_w528.down (by decide) (by decide))

noncomputable def F_r528 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 3), (23, 2), (31, 1)]
noncomputable def G_r528 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 2), (31, 1)]
noncomputable def V_r528 : PLift (RootS F_r528 G_r528 (IV G_r528) = true) := ⟨by decide +kernel⟩
noncomputable def c_w529 : PLift (GW 3 F_r528 41 0 (IV G_r528) [] = true) := ⟨by decide +kernel⟩
private lemma n528 (hP : PatsOK PATS) : Ext F_r528 41 0 3 :=
  (runS hP V_r528.down c_w529.down (by decide) (by decide))

noncomputable def F_r529 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 3), (23, 3), (31, 1)]
noncomputable def G_r529 : List (ℕ × ℕ) := [(3, 1), (5, 5), (17, 3), (23, 3), (31, 1)]
noncomputable def V_r529 : PLift (RootS F_r529 G_r529 (IV G_r529) = true) := ⟨by decide +kernel⟩
noncomputable def c_w530 : PLift (GW 3 F_r529 41 0 (IV G_r529) [] = true) := ⟨by decide +kernel⟩
private lemma n529 (hP : PatsOK PATS) : Ext F_r529 41 0 3 :=
  (runS hP V_r529.down c_w530.down (by decide) (by decide))

noncomputable def F_r530 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 4), (23, 1), (31, 1)]
noncomputable def V_r530 : PLift (RootS F_r530 F_r530 (IV F_r530) = true) := ⟨by decide +kernel⟩
noncomputable def c_w531 : PLift (GW 3 F_r530 41 0 (IV F_r530) [] = true) := ⟨by decide +kernel⟩
private lemma n530 (hP : PatsOK PATS) : Ext F_r530 41 0 3 :=
  (runS hP V_r530.down c_w531.down (by decide) (by decide))

noncomputable def F_r531 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 4), (23, 1), (31, 2)]
noncomputable def G_r531 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 1), (31, 2)]
noncomputable def V_r531 : PLift (RootS F_r531 G_r531 (IV G_r531) = true) := ⟨by decide +kernel⟩
noncomputable def c_w532 : PLift (GW 3 F_r531 41 0 (IV G_r531) [] = true) := ⟨by decide +kernel⟩
private lemma n531 (hP : PatsOK PATS) : Ext F_r531 41 0 3 :=
  (runS hP V_r531.down c_w532.down (by decide) (by decide))

noncomputable def F_r532 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 4), (23, 2), (31, 1)]
noncomputable def G_r532 : List (ℕ × ℕ) := [(3, 1), (5, 6), (17, 4), (23, 2), (31, 1)]
noncomputable def V_r532 : PLift (RootS F_r532 G_r532 (IV G_r532) = true) := ⟨by decide +kernel⟩
noncomputable def c_w533 : PLift (GW 3 F_r532 41 0 (IV G_r532) [] = true) := ⟨by decide +kernel⟩
private lemma n532 (hP : PatsOK PATS) : Ext F_r532 41 0 3 :=
  (runS hP V_r532.down c_w533.down (by decide) (by decide))

noncomputable def F_r533 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 5), (23, 1), (31, 1)]
noncomputable def G_r533 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 5), (23, 1), (31, 1)]
noncomputable def V_r533 : PLift (RootS F_r533 G_r533 (IV G_r533) = true) := ⟨by decide +kernel⟩
noncomputable def c_w534 : PLift (GW 3 F_r533 41 0 (IV G_r533) [] = true) := ⟨by decide +kernel⟩
private lemma n533 (hP : PatsOK PATS) : Ext F_r533 41 0 3 :=
  (runS hP V_r533.down c_w534.down (by decide) (by decide))

noncomputable def F_r534 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r534 : PLift (RootS F_r534 F_r534 (IV F_r534) = true) := ⟨by decide +kernel⟩
noncomputable def c_w535 : PLift (GW 3 F_r534 41 0 (IV F_r534) [] = true) := ⟨by decide +kernel⟩
private lemma n534 (hP : PatsOK PATS) : Ext F_r534 41 0 3 :=
  (runS hP V_r534.down c_w535.down (by decide) (by decide))

noncomputable def F_r535 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r535 : PLift (RootS F_r535 F_r535 (IV F_r535) = true) := ⟨by decide +kernel⟩
noncomputable def c_w536 : PLift (GW 3 F_r535 41 0 (IV F_r535) [] = true) := ⟨by decide +kernel⟩
private lemma n535 (hP : PatsOK PATS) : Ext F_r535 41 0 3 :=
  (runS hP V_r535.down c_w536.down (by decide) (by decide))

noncomputable def F_r536 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 1), (31, 3)]
noncomputable def V_r536 : PLift (RootS F_r536 F_r536 (IV F_r536) = true) := ⟨by decide +kernel⟩
noncomputable def c_w537 : PLift (GW 3 F_r536 41 0 (IV F_r536) [] = true) := ⟨by decide +kernel⟩
private lemma n536 (hP : PatsOK PATS) : Ext F_r536 41 0 3 :=
  (runS hP V_r536.down c_w537.down (by decide) (by decide))

noncomputable def F_r537 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 1), (31, 4)]
noncomputable def G_r537 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 1), (31, 4)]
noncomputable def V_r537 : PLift (RootS F_r537 G_r537 (IV G_r537) = true) := ⟨by decide +kernel⟩
noncomputable def c_w538 : PLift (GW 3 F_r537 41 0 (IV G_r537) [] = true) := ⟨by decide +kernel⟩
private lemma n537 (hP : PatsOK PATS) : Ext F_r537 41 0 3 :=
  (runS hP V_r537.down c_w538.down (by decide) (by decide))

noncomputable def F_r538 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r538 : PLift (RootS F_r538 F_r538 (IV F_r538) = true) := ⟨by decide +kernel⟩
noncomputable def c_w539 : PLift (GW 3 F_r538 41 0 (IV F_r538) [] = true) := ⟨by decide +kernel⟩
private lemma n538 (hP : PatsOK PATS) : Ext F_r538 41 0 3 :=
  (runS hP V_r538.down c_w539.down (by decide) (by decide))

noncomputable def F_r539 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 2), (31, 2)]
noncomputable def V_r539 : PLift (RootS F_r539 F_r539 (IV F_r539) = true) := ⟨by decide +kernel⟩
noncomputable def c_w540 : PLift (GW 3 F_r539 41 0 (IV F_r539) [] = true) := ⟨by decide +kernel⟩
private lemma n539 (hP : PatsOK PATS) : Ext F_r539 41 0 3 :=
  (runS hP V_r539.down c_w540.down (by decide) (by decide))

noncomputable def F_r540 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 2), (31, 3)]
noncomputable def G_r540 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 2), (31, 3)]
noncomputable def V_r540 : PLift (RootS F_r540 G_r540 (IV G_r540) = true) := ⟨by decide +kernel⟩
noncomputable def c_w541 : PLift (GW 3 F_r540 41 0 (IV G_r540) [] = true) := ⟨by decide +kernel⟩
private lemma n540 (hP : PatsOK PATS) : Ext F_r540 41 0 3 :=
  (runS hP V_r540.down c_w541.down (by decide) (by decide))

noncomputable def F_r541 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 3), (31, 1)]
noncomputable def V_r541 : PLift (RootS F_r541 F_r541 (IV F_r541) = true) := ⟨by decide +kernel⟩
noncomputable def c_w542 : PLift (GW 3 F_r541 41 0 (IV F_r541) [] = true) := ⟨by decide +kernel⟩
private lemma n541 (hP : PatsOK PATS) : Ext F_r541 41 0 3 :=
  (runS hP V_r541.down c_w542.down (by decide) (by decide))

noncomputable def F_r542 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 3), (31, 2)]
noncomputable def G_r542 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 1), (23, 3), (31, 2)]
noncomputable def V_r542 : PLift (RootS F_r542 G_r542 (IV G_r542) = true) := ⟨by decide +kernel⟩
noncomputable def c_w543 : PLift (GW 3 F_r542 41 0 (IV G_r542) [] = true) := ⟨by decide +kernel⟩
private lemma n542 (hP : PatsOK PATS) : Ext F_r542 41 0 3 :=
  (runS hP V_r542.down c_w543.down (by decide) (by decide))

noncomputable def F_r543 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 1), (23, 4), (31, 1)]
noncomputable def G_r543 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 1), (23, 4), (31, 1)]
noncomputable def V_r543 : PLift (RootS F_r543 G_r543 (IV G_r543) = true) := ⟨by decide +kernel⟩
noncomputable def c_w544 : PLift (GW 3 F_r543 41 0 (IV G_r543) [] = true) := ⟨by decide +kernel⟩
private lemma n543 (hP : PatsOK PATS) : Ext F_r543 41 0 3 :=
  (runS hP V_r543.down c_w544.down (by decide) (by decide))

noncomputable def F_r544 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r544 : PLift (RootS F_r544 F_r544 (IV F_r544) = true) := ⟨by decide +kernel⟩
noncomputable def c_w545 : PLift (GW 3 F_r544 41 0 (IV F_r544) [] = true) := ⟨by decide +kernel⟩
private lemma n544 (hP : PatsOK PATS) : Ext F_r544 41 0 3 :=
  (runS hP V_r544.down c_w545.down (by decide) (by decide))

noncomputable def F_r545 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 2), (23, 1), (31, 2)]
noncomputable def V_r545 : PLift (RootS F_r545 F_r545 (IV F_r545) = true) := ⟨by decide +kernel⟩
noncomputable def c_w546 : PLift (GW 3 F_r545 41 0 (IV F_r545) [] = true) := ⟨by decide +kernel⟩
private lemma n545 (hP : PatsOK PATS) : Ext F_r545 41 0 3 :=
  (runS hP V_r545.down c_w546.down (by decide) (by decide))

noncomputable def F_r546 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 2), (23, 1), (31, 3)]
noncomputable def G_r546 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 1), (31, 3)]
noncomputable def V_r546 : PLift (RootS F_r546 G_r546 (IV G_r546) = true) := ⟨by decide +kernel⟩
noncomputable def c_w547 : PLift (GW 3 F_r546 41 0 (IV G_r546) [] = true) := ⟨by decide +kernel⟩
private lemma n546 (hP : PatsOK PATS) : Ext F_r546 41 0 3 :=
  (runS hP V_r546.down c_w547.down (by decide) (by decide))

noncomputable def F_r547 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 2), (23, 2), (31, 1)]
noncomputable def V_r547 : PLift (RootS F_r547 F_r547 (IV F_r547) = true) := ⟨by decide +kernel⟩
noncomputable def c_w548 : PLift (GW 3 F_r547 41 0 (IV F_r547) [] = true) := ⟨by decide +kernel⟩
private lemma n547 (hP : PatsOK PATS) : Ext F_r547 41 0 3 :=
  (runS hP V_r547.down c_w548.down (by decide) (by decide))

noncomputable def F_r548 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 2), (23, 2), (31, 2)]
noncomputable def G_r548 : List (ℕ × ℕ) := [(3, 1), (5, 7), (17, 2), (23, 2), (31, 2)]
noncomputable def V_r548 : PLift (RootS F_r548 G_r548 (IV G_r548) = true) := ⟨by decide +kernel⟩
noncomputable def c_w549 : PLift (GW 3 F_r548 41 0 (IV G_r548) [] = true) := ⟨by decide +kernel⟩
private lemma n548 (hP : PatsOK PATS) : Ext F_r548 41 0 3 :=
  (runS hP V_r548.down c_w549.down (by decide) (by decide))

noncomputable def F_r549 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 2), (23, 3), (31, 1)]
noncomputable def G_r549 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 2), (23, 3), (31, 1)]
noncomputable def V_r549 : PLift (RootS F_r549 G_r549 (IV G_r549) = true) := ⟨by decide +kernel⟩
noncomputable def c_w550 : PLift (GW 3 F_r549 41 0 (IV G_r549) [] = true) := ⟨by decide +kernel⟩
private lemma n549 (hP : PatsOK PATS) : Ext F_r549 41 0 3 :=
  (runS hP V_r549.down c_w550.down (by decide) (by decide))

noncomputable def F_r550 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 3), (23, 1), (31, 1)]
noncomputable def V_r550 : PLift (RootS F_r550 F_r550 (IV F_r550) = true) := ⟨by decide +kernel⟩
noncomputable def c_w551 : PLift (GW 3 F_r550 41 0 (IV F_r550) [] = true) := ⟨by decide +kernel⟩
private lemma n550 (hP : PatsOK PATS) : Ext F_r550 41 0 3 :=
  (runS hP V_r550.down c_w551.down (by decide) (by decide))

noncomputable def F_r551 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 3), (23, 1), (31, 2)]
noncomputable def G_r551 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 1), (31, 2)]
noncomputable def V_r551 : PLift (RootS F_r551 G_r551 (IV G_r551) = true) := ⟨by decide +kernel⟩
noncomputable def c_w552 : PLift (GW 3 F_r551 41 0 (IV G_r551) [] = true) := ⟨by decide +kernel⟩
private lemma n551 (hP : PatsOK PATS) : Ext F_r551 41 0 3 :=
  (runS hP V_r551.down c_w552.down (by decide) (by decide))

noncomputable def F_r552 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 3), (23, 2), (31, 1)]
noncomputable def G_r552 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 2), (31, 1)]
noncomputable def V_r552 : PLift (RootS F_r552 G_r552 (IV G_r552) = true) := ⟨by decide +kernel⟩
noncomputable def c_w553 : PLift (GW 3 F_r552 41 0 (IV G_r552) [] = true) := ⟨by decide +kernel⟩
private lemma n552 (hP : PatsOK PATS) : Ext F_r552 41 0 3 :=
  (runS hP V_r552.down c_w553.down (by decide) (by decide))

noncomputable def F_r553 : List (ℕ × ℕ) := [(3, 1), (5, 10), (17, 4), (23, 1), (31, 1)]
noncomputable def G_r553 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 4), (23, 1), (31, 1)]
noncomputable def V_r553 : PLift (RootS F_r553 G_r553 (IV G_r553) = true) := ⟨by decide +kernel⟩
noncomputable def c_w554 : PLift (GW 3 F_r553 41 0 (IV G_r553) [] = true) := ⟨by decide +kernel⟩
private lemma n553 (hP : PatsOK PATS) : Ext F_r553 41 0 3 :=
  (runS hP V_r553.down c_w554.down (by decide) (by decide))

noncomputable def F_r554 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r554 : PLift (RootS F_r554 F_r554 (IV F_r554) = true) := ⟨by decide +kernel⟩
noncomputable def c_w555 : PLift (GW 3 F_r554 41 0 (IV F_r554) [] = true) := ⟨by decide +kernel⟩
private lemma n554 (hP : PatsOK PATS) : Ext F_r554 41 0 3 :=
  (runS hP V_r554.down c_w555.down (by decide) (by decide))

noncomputable def F_r555 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r555 : PLift (RootS F_r555 F_r555 (IV F_r555) = true) := ⟨by decide +kernel⟩
noncomputable def c_w556 : PLift (GW 3 F_r555 41 0 (IV F_r555) [] = true) := ⟨by decide +kernel⟩
private lemma n555 (hP : PatsOK PATS) : Ext F_r555 41 0 3 :=
  (runS hP V_r555.down c_w556.down (by decide) (by decide))

noncomputable def F_r556 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 1), (23, 1), (31, 3)]
noncomputable def V_r556 : PLift (RootS F_r556 F_r556 (IV F_r556) = true) := ⟨by decide +kernel⟩
noncomputable def c_w557 : PLift (GW 3 F_r556 41 0 (IV F_r556) [] = true) := ⟨by decide +kernel⟩
private lemma n556 (hP : PatsOK PATS) : Ext F_r556 41 0 3 :=
  (runS hP V_r556.down c_w557.down (by decide) (by decide))

noncomputable def F_r557 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r557 : PLift (RootS F_r557 F_r557 (IV F_r557) = true) := ⟨by decide +kernel⟩
noncomputable def c_w558 : PLift (GW 3 F_r557 41 0 (IV F_r557) [] = true) := ⟨by decide +kernel⟩
private lemma n557 (hP : PatsOK PATS) : Ext F_r557 41 0 3 :=
  (runS hP V_r557.down c_w558.down (by decide) (by decide))

noncomputable def F_r558 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 1), (23, 2), (31, 2)]
noncomputable def V_r558 : PLift (RootS F_r558 F_r558 (IV F_r558) = true) := ⟨by decide +kernel⟩
noncomputable def c_w559 : PLift (GW 3 F_r558 41 0 (IV F_r558) [] = true) := ⟨by decide +kernel⟩
private lemma n558 (hP : PatsOK PATS) : Ext F_r558 41 0 3 :=
  (runS hP V_r558.down c_w559.down (by decide) (by decide))

noncomputable def F_r559 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 1), (23, 3), (31, 1)]
noncomputable def V_r559 : PLift (RootS F_r559 F_r559 (IV F_r559) = true) := ⟨by decide +kernel⟩
noncomputable def c_w560 : PLift (GW 3 F_r559 41 0 (IV F_r559) [] = true) := ⟨by decide +kernel⟩
private lemma n559 (hP : PatsOK PATS) : Ext F_r559 41 0 3 :=
  (runS hP V_r559.down c_w560.down (by decide) (by decide))

noncomputable def F_r560 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r560 : PLift (RootS F_r560 F_r560 (IV F_r560) = true) := ⟨by decide +kernel⟩
noncomputable def c_w561 : PLift (GW 3 F_r560 41 0 (IV F_r560) [] = true) := ⟨by decide +kernel⟩
private lemma n560 (hP : PatsOK PATS) : Ext F_r560 41 0 3 :=
  (runS hP V_r560.down c_w561.down (by decide) (by decide))

noncomputable def F_r561 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 2), (23, 1), (31, 2)]
noncomputable def V_r561 : PLift (RootS F_r561 F_r561 (IV F_r561) = true) := ⟨by decide +kernel⟩
noncomputable def c_w562 : PLift (GW 3 F_r561 41 0 (IV F_r561) [] = true) := ⟨by decide +kernel⟩
private lemma n561 (hP : PatsOK PATS) : Ext F_r561 41 0 3 :=
  (runS hP V_r561.down c_w562.down (by decide) (by decide))

noncomputable def F_r562 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 2), (23, 2), (31, 1)]
noncomputable def V_r562 : PLift (RootS F_r562 F_r562 (IV F_r562) = true) := ⟨by decide +kernel⟩
noncomputable def c_w563 : PLift (GW 3 F_r562 41 0 (IV F_r562) [] = true) := ⟨by decide +kernel⟩
private lemma n562 (hP : PatsOK PATS) : Ext F_r562 41 0 3 :=
  (runS hP V_r562.down c_w563.down (by decide) (by decide))

noncomputable def F_r563 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 3), (23, 1), (31, 1)]
noncomputable def V_r563 : PLift (RootS F_r563 F_r563 (IV F_r563) = true) := ⟨by decide +kernel⟩
noncomputable def c_w564 : PLift (GW 3 F_r563 41 0 (IV F_r563) [] = true) := ⟨by decide +kernel⟩
private lemma n563 (hP : PatsOK PATS) : Ext F_r563 41 0 3 :=
  (runS hP V_r563.down c_w564.down (by decide) (by decide))

noncomputable def F_r564 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 3), (23, 2), (31, 1)]
noncomputable def G_r564 : List (ℕ × ℕ) := [(3, 1), (5, 8), (17, 3), (23, 2), (31, 1)]
noncomputable def V_r564 : PLift (RootS F_r564 G_r564 (IV G_r564) = true) := ⟨by decide +kernel⟩
noncomputable def c_w565 : PLift (GW 3 F_r564 41 0 (IV G_r564) [] = true) := ⟨by decide +kernel⟩
private lemma n564 (hP : PatsOK PATS) : Ext F_r564 41 0 3 :=
  (runS hP V_r564.down c_w565.down (by decide) (by decide))

noncomputable def F_r565 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 4), (23, 1), (31, 1)]
noncomputable def G_r565 : List (ℕ × ℕ) := [(3, 1), (5, 9), (17, 4), (23, 1), (31, 1)]
noncomputable def V_r565 : PLift (RootS F_r565 G_r565 (IV G_r565) = true) := ⟨by decide +kernel⟩
noncomputable def c_w566 : PLift (GW 3 F_r565 41 0 (IV G_r565) [] = true) := ⟨by decide +kernel⟩
private lemma n565 (hP : PatsOK PATS) : Ext F_r565 41 0 3 :=
  (runS hP V_r565.down c_w566.down (by decide) (by decide))

noncomputable def F_r566 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r566 : PLift (RootS F_r566 F_r566 (IV F_r566) = true) := ⟨by decide +kernel⟩
noncomputable def c_w567 : PLift (GW 3 F_r566 41 0 (IV F_r566) [] = true) := ⟨by decide +kernel⟩
private lemma n566 (hP : PatsOK PATS) : Ext F_r566 41 0 3 :=
  (runS hP V_r566.down c_w567.down (by decide) (by decide))

noncomputable def F_r567 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r567 : PLift (RootS F_r567 F_r567 (IV F_r567) = true) := ⟨by decide +kernel⟩
noncomputable def c_w568 : PLift (GW 3 F_r567 41 0 (IV F_r567) [] = true) := ⟨by decide +kernel⟩
private lemma n567 (hP : PatsOK PATS) : Ext F_r567 41 0 3 :=
  (runS hP V_r567.down c_w568.down (by decide) (by decide))

noncomputable def F_r568 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 1), (23, 1), (31, 3)]
noncomputable def V_r568 : PLift (RootS F_r568 F_r568 (IV F_r568) = true) := ⟨by decide +kernel⟩
noncomputable def c_w569 : PLift (GW 3 F_r568 41 0 (IV F_r568) [] = true) := ⟨by decide +kernel⟩
private lemma n568 (hP : PatsOK PATS) : Ext F_r568 41 0 3 :=
  (runS hP V_r568.down c_w569.down (by decide) (by decide))

noncomputable def F_r569 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r569 : PLift (RootS F_r569 F_r569 (IV F_r569) = true) := ⟨by decide +kernel⟩
noncomputable def c_w570 : PLift (GW 3 F_r569 41 0 (IV F_r569) [] = true) := ⟨by decide +kernel⟩
private lemma n569 (hP : PatsOK PATS) : Ext F_r569 41 0 3 :=
  (runS hP V_r569.down c_w570.down (by decide) (by decide))

noncomputable def F_r570 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 1), (23, 2), (31, 2)]
noncomputable def G_r570 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 1), (23, 2), (31, 2)]
noncomputable def V_r570 : PLift (RootS F_r570 G_r570 (IV G_r570) = true) := ⟨by decide +kernel⟩
noncomputable def c_w571 : PLift (GW 3 F_r570 41 0 (IV G_r570) [] = true) := ⟨by decide +kernel⟩
private lemma n570 (hP : PatsOK PATS) : Ext F_r570 41 0 3 :=
  (runS hP V_r570.down c_w571.down (by decide) (by decide))

noncomputable def F_r571 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 1), (23, 3), (31, 1)]
noncomputable def V_r571 : PLift (RootS F_r571 F_r571 (IV F_r571) = true) := ⟨by decide +kernel⟩
noncomputable def c_w572 : PLift (GW 3 F_r571 41 0 (IV F_r571) [] = true) := ⟨by decide +kernel⟩
private lemma n571 (hP : PatsOK PATS) : Ext F_r571 41 0 3 :=
  (runS hP V_r571.down c_w572.down (by decide) (by decide))

noncomputable def F_r572 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r572 : PLift (RootS F_r572 F_r572 (IV F_r572) = true) := ⟨by decide +kernel⟩
noncomputable def c_w573 : PLift (GW 3 F_r572 41 0 (IV F_r572) [] = true) := ⟨by decide +kernel⟩
private lemma n572 (hP : PatsOK PATS) : Ext F_r572 41 0 3 :=
  (runS hP V_r572.down c_w573.down (by decide) (by decide))

noncomputable def F_r573 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 2), (23, 1), (31, 2)]
noncomputable def G_r573 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 2), (23, 1), (31, 2)]
noncomputable def V_r573 : PLift (RootS F_r573 G_r573 (IV G_r573) = true) := ⟨by decide +kernel⟩
noncomputable def c_w574 : PLift (GW 3 F_r573 41 0 (IV G_r573) [] = true) := ⟨by decide +kernel⟩
private lemma n573 (hP : PatsOK PATS) : Ext F_r573 41 0 3 :=
  (runS hP V_r573.down c_w574.down (by decide) (by decide))

noncomputable def F_r574 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 2), (23, 2), (31, 1)]
noncomputable def G_r574 : List (ℕ × ℕ) := [(3, 1), (5, 11), (17, 2), (23, 2), (31, 1)]
noncomputable def V_r574 : PLift (RootS F_r574 G_r574 (IV G_r574) = true) := ⟨by decide +kernel⟩
noncomputable def c_w575 : PLift (GW 3 F_r574 41 0 (IV G_r574) [] = true) := ⟨by decide +kernel⟩
private lemma n574 (hP : PatsOK PATS) : Ext F_r574 41 0 3 :=
  (runS hP V_r574.down c_w575.down (by decide) (by decide))

noncomputable def F_r575 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 3), (23, 1), (31, 1)]
noncomputable def V_r575 : PLift (RootS F_r575 F_r575 (IV F_r575) = true) := ⟨by decide +kernel⟩
noncomputable def c_w576 : PLift (GW 3 F_r575 41 0 (IV F_r575) [] = true) := ⟨by decide +kernel⟩
private lemma n575 (hP : PatsOK PATS) : Ext F_r575 41 0 3 :=
  (runS hP V_r575.down c_w576.down (by decide) (by decide))

noncomputable def F_r576 : List (ℕ × ℕ) := [(3, 1), (5, 13), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r576 : PLift (RootS F_r576 F_r576 (IV F_r576) = true) := ⟨by decide +kernel⟩
noncomputable def c_w577 : PLift (GW 3 F_r576 41 0 (IV F_r576) [] = true) := ⟨by decide +kernel⟩
private lemma n576 (hP : PatsOK PATS) : Ext F_r576 41 0 3 :=
  (runS hP V_r576.down c_w577.down (by decide) (by decide))

noncomputable def F_r577 : List (ℕ × ℕ) := [(3, 1), (5, 13), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r577 : PLift (RootS F_r577 F_r577 (IV F_r577) = true) := ⟨by decide +kernel⟩
noncomputable def c_w578 : PLift (GW 3 F_r577 41 0 (IV F_r577) [] = true) := ⟨by decide +kernel⟩
private lemma n577 (hP : PatsOK PATS) : Ext F_r577 41 0 3 :=
  (runS hP V_r577.down c_w578.down (by decide) (by decide))

noncomputable def F_r578 : List (ℕ × ℕ) := [(3, 1), (5, 13), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r578 : PLift (RootS F_r578 F_r578 (IV F_r578) = true) := ⟨by decide +kernel⟩
noncomputable def c_w579 : PLift (GW 3 F_r578 41 0 (IV F_r578) [] = true) := ⟨by decide +kernel⟩
private lemma n578 (hP : PatsOK PATS) : Ext F_r578 41 0 3 :=
  (runS hP V_r578.down c_w579.down (by decide) (by decide))

noncomputable def F_r579 : List (ℕ × ℕ) := [(3, 1), (5, 13), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r579 : PLift (RootS F_r579 F_r579 (IV F_r579) = true) := ⟨by decide +kernel⟩
noncomputable def c_w580 : PLift (GW 3 F_r579 41 0 (IV F_r579) [] = true) := ⟨by decide +kernel⟩
private lemma n579 (hP : PatsOK PATS) : Ext F_r579 41 0 3 :=
  (runS hP V_r579.down c_w580.down (by decide) (by decide))

noncomputable def F_r580 : List (ℕ × ℕ) := [(3, 1), (5, 13), (17, 3), (23, 1), (31, 1)]
noncomputable def G_r580 : List (ℕ × ℕ) := [(3, 1), (5, 12), (17, 3), (23, 1), (31, 1)]
noncomputable def V_r580 : PLift (RootS F_r580 G_r580 (IV G_r580) = true) := ⟨by decide +kernel⟩
noncomputable def c_w581 : PLift (GW 3 F_r580 41 0 (IV G_r580) [] = true) := ⟨by decide +kernel⟩
private lemma n580 (hP : PatsOK PATS) : Ext F_r580 41 0 3 :=
  (runS hP V_r580.down c_w581.down (by decide) (by decide))

noncomputable def F_r581 : List (ℕ × ℕ) := [(3, 1), (5, 14), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r581 : PLift (RootS F_r581 F_r581 (IV F_r581) = true) := ⟨by decide +kernel⟩
noncomputable def c_w582 : PLift (GW 3 F_r581 41 0 (IV F_r581) [] = true) := ⟨by decide +kernel⟩
private lemma n581 (hP : PatsOK PATS) : Ext F_r581 41 0 3 :=
  (runS hP V_r581.down c_w582.down (by decide) (by decide))

noncomputable def F_r582 : List (ℕ × ℕ) := [(3, 1), (5, 14), (17, 1), (23, 1), (31, 2)]
noncomputable def V_r582 : PLift (RootS F_r582 F_r582 (IV F_r582) = true) := ⟨by decide +kernel⟩
noncomputable def c_w583 : PLift (GW 3 F_r582 41 0 (IV F_r582) [] = true) := ⟨by decide +kernel⟩
private lemma n582 (hP : PatsOK PATS) : Ext F_r582 41 0 3 :=
  (runS hP V_r582.down c_w583.down (by decide) (by decide))

noncomputable def F_r583 : List (ℕ × ℕ) := [(3, 1), (5, 14), (17, 1), (23, 2), (31, 1)]
noncomputable def V_r583 : PLift (RootS F_r583 F_r583 (IV F_r583) = true) := ⟨by decide +kernel⟩
noncomputable def c_w584 : PLift (GW 3 F_r583 41 0 (IV F_r583) [] = true) := ⟨by decide +kernel⟩
private lemma n583 (hP : PatsOK PATS) : Ext F_r583 41 0 3 :=
  (runS hP V_r583.down c_w584.down (by decide) (by decide))

noncomputable def F_r584 : List (ℕ × ℕ) := [(3, 1), (5, 14), (17, 2), (23, 1), (31, 1)]
noncomputable def V_r584 : PLift (RootS F_r584 F_r584 (IV F_r584) = true) := ⟨by decide +kernel⟩
noncomputable def c_w585 : PLift (GW 3 F_r584 41 0 (IV F_r584) [] = true) := ⟨by decide +kernel⟩
private lemma n584 (hP : PatsOK PATS) : Ext F_r584 41 0 3 :=
  (runS hP V_r584.down c_w585.down (by decide) (by decide))

noncomputable def F_r585 : List (ℕ × ℕ) := [(3, 1), (5, 15), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r585 : PLift (RootS F_r585 F_r585 (IV F_r585) = true) := ⟨by decide +kernel⟩
noncomputable def c_w586 : PLift (GW 3 F_r585 41 0 (IV F_r585) [] = true) := ⟨by decide +kernel⟩
private lemma n585 (hP : PatsOK PATS) : Ext F_r585 41 0 3 :=
  (runS hP V_r585.down c_w586.down (by decide) (by decide))

noncomputable def F_r586 : List (ℕ × ℕ) := [(3, 1), (5, 16), (17, 1), (23, 1), (31, 1)]
noncomputable def V_r586 : PLift (RootS F_r586 F_r586 (IV F_r586) = true) := ⟨by decide +kernel⟩
noncomputable def c_w587 : PLift (GW 3 F_r586 41 0 (IV F_r586) [] = true) := ⟨by decide +kernel⟩
private lemma n586 (hP : PatsOK PATS) : Ext F_r586 41 0 3 :=
  (runS hP V_r586.down c_w587.down (by decide) (by decide))

private lemma link : Facts → Closes [(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false), (31, 1, false)] 41 3 (10 ^ 21) := by
  intro hf xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  have hP := hPats hf
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p4, e4⟩, xs5, hs4, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 1 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, ha1, _⟩
  rcases hs2 with ⟨_, rfl, ha2, _⟩
  rcases hs3 with ⟨_, rfl, ha3, _⟩
  rcases hs4 with ⟨_, rfl, ha4, _⟩
  have key : Ext [(3, 1), (5, e1), (17, e2), (23, e3), (31, e4)] 41 0 3 := by
    rcases Nat.lt_or_ge 16 e1 with hk1 | hk1
    · exact ext_kill (l1 := [(3, 1), (5, 17), (17, 1), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
    interval_cases e1
    · rcases Nat.lt_or_ge 9 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 10), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 8 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 1), (23, 9), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 7 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 1), (23, 1), (31, 8)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n0 hP
          · exact n1 hP
          · exact n2 hP
          · exact n3 hP
          · exact n4 hP
          · exact n5 hP
          · exact n6 hP
        · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 1), (23, 2), (31, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n7 hP
          · exact n8 hP
          · exact n9 hP
          · exact n10 hP
          · exact n11 hP
          · exact n12 hP
        · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 1), (23, 3), (31, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n13 hP
          · exact n14 hP
          · exact n15 hP
          · exact n16 hP
          · exact n17 hP
          · exact n18 hP
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 1), (23, 4), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n19 hP
          · exact n20 hP
          · exact n21 hP
          · exact n22 hP
          · exact n23 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 1), (23, 5), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n24 hP
          · exact n25 hP
          · exact n26 hP
          · exact n27 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 1), (23, 6), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n28 hP
          · exact n29 hP
          · exact n30 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 1), (23, 7), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n31 hP
          · exact n32 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 1), (23, 8), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n33 hP
      · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 2), (23, 8), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 7 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 2), (23, 1), (31, 8)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n34 hP
          · exact n35 hP
          · exact n36 hP
          · exact n37 hP
          · exact n38 hP
          · exact n39 hP
          · exact n40 hP
        · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 2), (23, 2), (31, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n41 hP
          · exact n42 hP
          · exact n43 hP
          · exact n44 hP
          · exact n45 hP
          · exact n46 hP
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 2), (23, 3), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n47 hP
          · exact n48 hP
          · exact n49 hP
          · exact n50 hP
          · exact n51 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 2), (23, 4), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n52 hP
          · exact n53 hP
          · exact n54 hP
          · exact n55 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 2), (23, 5), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n56 hP
          · exact n57 hP
          · exact n58 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 2), (23, 6), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n59 hP
          · exact n60 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 2), (23, 7), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n61 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 3), (23, 7), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 3), (23, 1), (31, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n62 hP
          · exact n63 hP
          · exact n64 hP
          · exact n65 hP
          · exact n66 hP
          · exact n67 hP
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 3), (23, 2), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n68 hP
          · exact n69 hP
          · exact n70 hP
          · exact n71 hP
          · exact n72 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 3), (23, 3), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n73 hP
          · exact n74 hP
          · exact n75 hP
          · exact n76 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 3), (23, 4), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n77 hP
          · exact n78 hP
          · exact n79 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 3), (23, 5), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n80 hP
          · exact n81 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 3), (23, 6), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n82 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 4), (23, 6), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 4), (23, 1), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n83 hP
          · exact n84 hP
          · exact n85 hP
          · exact n86 hP
          · exact n87 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 4), (23, 2), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n88 hP
          · exact n89 hP
          · exact n90 hP
          · exact n91 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 4), (23, 3), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n92 hP
          · exact n93 hP
          · exact n94 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 4), (23, 4), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n95 hP
          · exact n96 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 4), (23, 5), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n97 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 5), (23, 5), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 5), (23, 1), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n98 hP
          · exact n99 hP
          · exact n100 hP
          · exact n101 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 5), (23, 2), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n102 hP
          · exact n103 hP
          · exact n104 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 5), (23, 3), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n105 hP
          · exact n106 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 5), (23, 4), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n107 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 6), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 6), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n108 hP
          · exact n109 hP
          · exact n110 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 6), (23, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n111 hP
          · exact n112 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 6), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n113 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 7), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 7), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n114 hP
          · exact n115 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 7), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n116 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 7), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n117 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 8), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 8), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n118 hP
          · exact n119 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 8), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n120 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 9), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 2), (17, 9), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n121 hP
    · rcases Nat.lt_or_ge 8 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 9), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 1), (23, 8), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 7 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 1), (23, 1), (31, 8)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n122 hP
          · exact n123 hP
          · exact n124 hP
          · exact n125 hP
          · exact n126 hP
          · exact n127 hP
          · exact n128 hP
        · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 1), (23, 2), (31, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n129 hP
          · exact n130 hP
          · exact n131 hP
          · exact n132 hP
          · exact n133 hP
          · exact n134 hP
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 1), (23, 3), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n135 hP
          · exact n136 hP
          · exact n137 hP
          · exact n138 hP
          · exact n139 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 1), (23, 4), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n140 hP
          · exact n141 hP
          · exact n142 hP
          · exact n143 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 1), (23, 5), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n144 hP
          · exact n145 hP
          · exact n146 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 1), (23, 6), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n147 hP
          · exact n148 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 1), (23, 7), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n149 hP
      · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 2), (23, 8), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 2), (23, 1), (31, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n150 hP
          · exact n151 hP
          · exact n152 hP
          · exact n153 hP
          · exact n154 hP
          · exact n155 hP
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 2), (23, 2), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n156 hP
          · exact n157 hP
          · exact n158 hP
          · exact n159 hP
          · exact n160 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 2), (23, 3), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n161 hP
          · exact n162 hP
          · exact n163 hP
          · exact n164 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 2), (23, 4), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n165 hP
          · exact n166 hP
          · exact n167 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 2), (23, 5), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n168 hP
          · exact n169 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 2), (23, 6), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n170 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 2), (23, 7), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n171 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 3), (23, 7), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 3), (23, 1), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n172 hP
          · exact n173 hP
          · exact n174 hP
          · exact n175 hP
          · exact n176 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 3), (23, 2), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n177 hP
          · exact n178 hP
          · exact n179 hP
          · exact n180 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 3), (23, 3), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n181 hP
          · exact n182 hP
          · exact n183 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 3), (23, 4), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n184 hP
          · exact n185 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 3), (23, 5), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n186 hP
          · exact n187 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 3), (23, 6), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n188 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 4), (23, 6), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 4), (23, 1), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n189 hP
          · exact n190 hP
          · exact n191 hP
          · exact n192 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 4), (23, 2), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n193 hP
          · exact n194 hP
          · exact n195 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 4), (23, 3), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n196 hP
          · exact n197 hP
          · exact n198 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 4), (23, 4), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n199 hP
          · exact n200 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 4), (23, 5), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n201 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 5), (23, 5), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 5), (23, 1), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n202 hP
          · exact n203 hP
          · exact n204 hP
          · exact n205 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 5), (23, 2), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n206 hP
          · exact n207 hP
          · exact n208 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 5), (23, 3), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n209 hP
          · exact n210 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 5), (23, 4), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n211 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 6), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 6), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n212 hP
          · exact n213 hP
          · exact n214 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 6), (23, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n215 hP
          · exact n216 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 6), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n217 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 7), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 7), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n218 hP
          · exact n219 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 7), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n220 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 8), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 3), (17, 8), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n221 hP
    · rcases Nat.lt_or_ge 8 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 9), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 7 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 1), (23, 8), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 1), (23, 1), (31, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n222 hP
          · exact n223 hP
          · exact n224 hP
          · exact n225 hP
          · exact n226 hP
          · exact n227 hP
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 1), (23, 2), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n228 hP
          · exact n229 hP
          · exact n230 hP
          · exact n231 hP
          · exact n232 hP
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 1), (23, 3), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n233 hP
          · exact n234 hP
          · exact n235 hP
          · exact n236 hP
          · exact n237 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 1), (23, 4), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n238 hP
          · exact n239 hP
          · exact n240 hP
          · exact n241 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 1), (23, 5), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n242 hP
          · exact n243 hP
          · exact n244 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 1), (23, 6), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n245 hP
          · exact n246 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 1), (23, 7), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n247 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 2), (23, 7), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 2), (23, 1), (31, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n248 hP
          · exact n249 hP
          · exact n250 hP
          · exact n251 hP
          · exact n252 hP
          · exact n253 hP
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 2), (23, 2), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n254 hP
          · exact n255 hP
          · exact n256 hP
          · exact n257 hP
          · exact n258 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 2), (23, 3), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n259 hP
          · exact n260 hP
          · exact n261 hP
          · exact n262 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 2), (23, 4), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n263 hP
          · exact n264 hP
          · exact n265 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 2), (23, 5), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n266 hP
          · exact n267 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 2), (23, 6), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n268 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 3), (23, 6), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 3), (23, 1), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n269 hP
          · exact n270 hP
          · exact n271 hP
          · exact n272 hP
          · exact n273 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 3), (23, 2), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n274 hP
          · exact n275 hP
          · exact n276 hP
          · exact n277 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 3), (23, 3), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n278 hP
          · exact n279 hP
          · exact n280 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 3), (23, 4), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n281 hP
          · exact n282 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 3), (23, 5), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n283 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 4), (23, 5), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 4), (23, 1), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n284 hP
          · exact n285 hP
          · exact n286 hP
          · exact n287 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 4), (23, 2), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n288 hP
          · exact n289 hP
          · exact n290 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 4), (23, 3), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n291 hP
          · exact n292 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 4), (23, 4), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n293 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 5), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 5), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n294 hP
          · exact n295 hP
          · exact n296 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 5), (23, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n297 hP
          · exact n298 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 5), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n299 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 6), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 6), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n300 hP
          · exact n301 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 6), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n302 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 7), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 7), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n303 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 7), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n304 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 8), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 4), (17, 8), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n305 hP
    · rcases Nat.lt_or_ge 7 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 8), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 1), (23, 7), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 6 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 1), (23, 1), (31, 7)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n306 hP
          · exact n307 hP
          · exact n308 hP
          · exact n309 hP
          · exact n310 hP
          · exact n311 hP
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 1), (23, 2), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n312 hP
          · exact n313 hP
          · exact n314 hP
          · exact n315 hP
          · exact n316 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 1), (23, 3), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n317 hP
          · exact n318 hP
          · exact n319 hP
          · exact n320 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 1), (23, 4), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n321 hP
          · exact n322 hP
          · exact n323 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 1), (23, 5), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n324 hP
          · exact n325 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 1), (23, 6), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n326 hP
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 2), (23, 7), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 2), (23, 1), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n327 hP
          · exact n328 hP
          · exact n329 hP
          · exact n330 hP
          · exact n331 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 2), (23, 2), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n332 hP
          · exact n333 hP
          · exact n334 hP
          · exact n335 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 2), (23, 3), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n336 hP
          · exact n337 hP
          · exact n338 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 2), (23, 4), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n339 hP
          · exact n340 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 2), (23, 5), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n341 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 2), (23, 6), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n342 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 3), (23, 6), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 3), (23, 1), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n343 hP
          · exact n344 hP
          · exact n345 hP
          · exact n346 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 3), (23, 2), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n347 hP
          · exact n348 hP
          · exact n349 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 3), (23, 3), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n350 hP
          · exact n351 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 3), (23, 4), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n352 hP
          · exact n353 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 3), (23, 5), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n354 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 4), (23, 5), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 4), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n355 hP
          · exact n356 hP
          · exact n357 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 4), (23, 2), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n358 hP
          · exact n359 hP
          · exact n360 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 4), (23, 3), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n361 hP
          · exact n362 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 4), (23, 4), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n363 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 5), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 5), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n364 hP
          · exact n365 hP
          · exact n366 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 5), (23, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n367 hP
          · exact n368 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 5), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n369 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 6), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 6), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n370 hP
          · exact n371 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 6), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n372 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 7), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 5), (17, 7), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n373 hP
    · rcases Nat.lt_or_ge 7 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 8), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 6 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 1), (23, 7), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 1), (23, 1), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n374 hP
          · exact n375 hP
          · exact n376 hP
          · exact n377 hP
          · exact n378 hP
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 1), (23, 2), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n379 hP
          · exact n380 hP
          · exact n381 hP
          · exact n382 hP
          · exact n383 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 1), (23, 3), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n384 hP
          · exact n385 hP
          · exact n386 hP
          · exact n387 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 1), (23, 4), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n388 hP
          · exact n389 hP
          · exact n390 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 1), (23, 5), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n391 hP
          · exact n392 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 1), (23, 6), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n393 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 2), (23, 6), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 2), (23, 1), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n394 hP
          · exact n395 hP
          · exact n396 hP
          · exact n397 hP
          · exact n398 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 2), (23, 2), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n399 hP
          · exact n400 hP
          · exact n401 hP
          · exact n402 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 2), (23, 3), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n403 hP
          · exact n404 hP
          · exact n405 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 2), (23, 4), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n406 hP
          · exact n407 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 2), (23, 5), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n408 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 3), (23, 5), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 3), (23, 1), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n409 hP
          · exact n410 hP
          · exact n411 hP
          · exact n412 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 3), (23, 2), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n413 hP
          · exact n414 hP
          · exact n415 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 3), (23, 3), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n416 hP
          · exact n417 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 3), (23, 4), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n418 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 4), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 4), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n419 hP
          · exact n420 hP
          · exact n421 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 4), (23, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n422 hP
          · exact n424 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 4), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n425 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 5), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 5), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n426 hP
          · exact n427 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 5), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n428 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 6), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 6), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n429 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 7), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 6), (17, 7), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n430 hP
    · rcases Nat.lt_or_ge 6 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 7), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 1), (23, 6), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 1), (23, 1), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n431 hP
          · exact n432 hP
          · exact n433 hP
          · exact n434 hP
          · exact n435 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 1), (23, 2), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n436 hP
          · exact n437 hP
          · exact n438 hP
          · exact n439 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 1), (23, 3), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n440 hP
          · exact n441 hP
          · exact n442 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 1), (23, 4), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n443 hP
          · exact n444 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 1), (23, 5), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n445 hP
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 2), (23, 6), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 2), (23, 1), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n446 hP
          · exact n447 hP
          · exact n448 hP
          · exact n449 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 2), (23, 2), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n450 hP
          · exact n451 hP
          · exact n452 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 2), (23, 3), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n453 hP
          · exact n454 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 2), (23, 4), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n455 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 2), (23, 5), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n456 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 3), (23, 5), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 3), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n457 hP
          · exact n458 hP
          · exact n459 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 3), (23, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n460 hP
          · exact n461 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 3), (23, 3), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n462 hP
          · exact n463 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 3), (23, 4), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n464 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 4), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 4), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n465 hP
          · exact n466 hP
          · exact n467 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 4), (23, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n468 hP
          · exact n469 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 4), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n470 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 5), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 5), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n471 hP
          · exact n472 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 5), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n473 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 6), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 7), (17, 6), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n474 hP
    · rcases Nat.lt_or_ge 5 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 6), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 5 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 1), (23, 6), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 5 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 1), (23, 1), (31, 6)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n475 hP
          · exact n476 hP
          · exact n477 hP
          · exact n478 hP
          · exact n479 hP
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 1), (23, 2), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n480 hP
          · exact n481 hP
          · exact n482 hP
          · exact n483 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 1), (23, 3), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n484 hP
          · exact n485 hP
          · exact n486 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 1), (23, 4), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n487 hP
          · exact n488 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 1), (23, 5), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n489 hP
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 2), (23, 5), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 2), (23, 1), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n490 hP
          · exact n491 hP
          · exact n492 hP
          · exact n493 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 2), (23, 2), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n494 hP
          · exact n495 hP
          · exact n496 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 2), (23, 3), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n497 hP
          · exact n498 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 2), (23, 4), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n499 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 3), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 3), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n500 hP
          · exact n501 hP
          · exact n502 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 3), (23, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n503 hP
          · exact n504 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 3), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n505 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 4), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 4), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n506 hP
          · exact n507 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 4), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n508 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 5), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 8), (17, 5), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n509 hP
    · rcases Nat.lt_or_ge 5 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 6), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 1), (23, 5), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 1), (23, 1), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n510 hP
          · exact n511 hP
          · exact n512 hP
          · exact n513 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 1), (23, 2), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n514 hP
          · exact n515 hP
          · exact n516 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 1), (23, 3), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n517 hP
          · exact n518 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 1), (23, 4), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n519 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 2), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 2), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n520 hP
          · exact n521 hP
          · exact n522 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 2), (23, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n523 hP
          · exact n524 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 2), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n525 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 3), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 3), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n526 hP
          · exact n527 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 3), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n528 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 3), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n529 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 4), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 4), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n530 hP
          · exact n531 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 4), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n532 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 5), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 9), (17, 5), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n533 hP
    · rcases Nat.lt_or_ge 4 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 5), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 4 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 1), (23, 5), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 4 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 1), (23, 1), (31, 5)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n534 hP
          · exact n535 hP
          · exact n536 hP
          · exact n537 hP
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 1), (23, 2), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n538 hP
          · exact n539 hP
          · exact n540 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 1), (23, 3), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n541 hP
          · exact n542 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 1), (23, 4), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n543 hP
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 2), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 2), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n544 hP
          · exact n545 hP
          · exact n546 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 2), (23, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n547 hP
          · exact n548 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 2), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n549 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 3), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 3), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n550 hP
          · exact n551 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 3), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n552 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 4), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 10), (17, 4), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n553 hP
    · rcases Nat.lt_or_ge 4 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 5), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 1), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 1), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n554 hP
          · exact n555 hP
          · exact n556 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 1), (23, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n557 hP
          · exact n558 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 1), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n559 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 2), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 2), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n560 hP
          · exact n561 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 2), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n562 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 3), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 3), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n563 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 3), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n564 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 4), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 11), (17, 4), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n565 hP
    · rcases Nat.lt_or_ge 3 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 4), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 3 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 1), (23, 4), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 3 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 1), (23, 1), (31, 4)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n566 hP
          · exact n567 hP
          · exact n568 hP
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 1), (23, 2), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n569 hP
          · exact n570 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 1), (23, 3), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n571 hP
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 2), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 2), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n572 hP
          · exact n573 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 2), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n574 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 3), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 12), (17, 3), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n575 hP
    · rcases Nat.lt_or_ge 3 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 13), (17, 4), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 13), (17, 1), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 13), (17, 1), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n576 hP
          · exact n577 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 13), (17, 1), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n578 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 13), (17, 2), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 13), (17, 2), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n579 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 13), (17, 3), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 13), (17, 3), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n580 hP
    · rcases Nat.lt_or_ge 2 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 14), (17, 3), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 2 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 14), (17, 1), (23, 3), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 2 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 14), (17, 1), (23, 1), (31, 3)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n581 hP
          · exact n582 hP
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 14), (17, 1), (23, 2), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n583 hP
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 14), (17, 2), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 14), (17, 2), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n584 hP
    · rcases Nat.lt_or_ge 1 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 15), (17, 2), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 15), (17, 1), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 15), (17, 1), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n585 hP
    · rcases Nat.lt_or_ge 1 e2 with hk2 | hk2
      · exact ext_kill (l1 := [(3, 1), (5, 16), (17, 2), (23, 1), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
      interval_cases e2
      · rcases Nat.lt_or_ge 1 e3 with hk3 | hk3
        · exact ext_kill (l1 := [(3, 1), (5, 16), (17, 1), (23, 2), (31, 1)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
        interval_cases e3
        · rcases Nat.lt_or_ge 1 e4 with hk4 | hk4
          · exact ext_kill (l1 := [(3, 1), (5, 16), (17, 1), (23, 1), (31, 2)]) (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, le_rfl, by norm_num⟩ (List.Forall₂.cons ⟨rfl, by omega, by norm_num⟩ List.Forall₂.nil))))) (by decide +kernel)
          interval_cases e4
          · exact n586 hP
  exact key ys (Or.inl rfl) hys hlen hpr hpw hlt hW hD

end Erdos470S182i0T

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := Erdos470S182i0T.link
