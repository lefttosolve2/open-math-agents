import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H3_R1

/-
Sort the support into 3,11,p,r,x,y,z. Use the given closure above exponent
three. For 3² or 3³ an abundancy estimate leaves six choices of (e,p,r).
For each, check an interval of proper divisor sums with margin 46, lift it
through repeated powers of 11,p,r, and then through x,y,z. Smaller excesses
are represented directly or excluded by a finite gcd and prime-window check.
The latter search starts one prime earlier to share work across the six roots.

Adapted from S105 by @adammcarter, PR #242664, with a different initial
interval, exceptional excesses and divisibility filter.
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

/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2, 5, 6, 7, 8, 16, 18, 19, 25, 29, 35, 38]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (9 * u) + D ∧ 9 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (9 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (9 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (9 * (u * T)) + D ∧ 9 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (9 * (u * q ^ e * T)) + D := hW
        _ = 2 * (9 * (u * (q ^ e * T))) + D := by ring
    · calc 9 * (u * (q ^ e * T)) = 9 * (u * q ^ e * T) := by ring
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
    2 * (9 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 9 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (9 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (9 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (9 * u) * (q - 1) ^ ys.length)
          = 2 * (9 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 9 * u * q ^ ys.length ≤ 9 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 9 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (9 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (9 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (9 * (u * T)) := by
    rw [show 2 * (9 * (u * T)) = 2 * (9 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (9 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (9 * u))) 0) && Nat.blt s (2 * (9 * u))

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
  let m := 9 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (9 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (9 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (9 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (9 * u)) ∣ D)
    (hlt : s < 2 * (9 * u)) : okB u s = true := by
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨List.any_eq_true.mpr ⟨D,hD,by simp only [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd⟩, hlt⟩

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 13 → q % p ≠ 0 := by
    intro p hp hp13 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  have h11 := hne 11 (by norm_num) (by norm_num)
  have h13 := hne 13 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7, beqF h11, beqF h13]; rfl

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
    have heq' : s * sigmaPE q e = 2 * (9 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 9 * u * q ^ e < NB := by
      calc 9 * u * q ^ e = 9 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (9 * u) - s) - 1) / (2 * (9 * u) - s)) = true then
        (s - D + (2 * (9 * u) - s) - 1) / (2 * (9 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (9 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (9 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 9 * (u * q ^ j * T) := by
          have hp : 0 < 9 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 9 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 9 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 9 * u * q ^ j * q ^ k' ≤ 9 * (u * q ^ e * T) := by
        calc 9 * u * q ^ j * q ^ k' ≤ 9 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 9 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : 0 < u)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h17, h => by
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
        rw [if_pos (wheelB_of hq h17)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq hu (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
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
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd h17 h D hD ys hlen hhd hsol
    intro q u' s' hq hq17 hn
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

private def Cov (N : ℕ) : Prop :=
  ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 46 ≤ t → t < 46 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 92 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 46 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 46 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 46 ≤ x := by
        have h0 : p * 46 = 46 * p := Nat.mul_comm p 46
        have : p * 46 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 46 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 92) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 46 ≤ t → t < 46 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 92 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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

private def Small (m : ℕ) : Prop :=
  ∀ t, 0 < t → t < 46 → t ∉ Ds → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t

private lemma small_mono {m n : ℕ} (h : Small m) (hd : m ∣ n) (hn : 0 < n) : Small n := by
  intro t h1 h2 h3
  obtain ⟨T, hT, hs⟩ := h t h1 h2 h3
  exact ⟨T, hT.trans (prop_mono hd hn.ne'), hs⟩

private def rootChk (m s : ℕ) (l : List ℕ) : Bool :=
  nodupBool l && l.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 46 && Nat.ble (s - m - 46) iv.2) &&
    (List.range 46).all (fun t => Nat.beq t 0 || Ds.contains t ||
      (subsetSumIvs l).any (fun iv => Nat.ble iv.1 t && Nat.ble t iv.2))

private lemma root_ok {m s : ℕ} (hm : 0 < m) (hs : ∑ d ∈ m.divisors, d = s)
    (l : List ℕ) (h : rootChk m s l = true) : Cov m ∧ Small m := by
  simp only [rootChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have hv := validIvs_subsetSumIvs l (nodup_of_nodupBool h1)
  have hsub : l.toFinset ⊆ m.properDivisors := by
    intro d hd
    have h := List.all_eq_true.mp h2 d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1,h.2⟩
  constructor
  · intro t ht hu
    have := propsum hm
    obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h3
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨T,hT,he⟩ := hv iv hiv t (by omega) (by omega)
    exact ⟨T, hT.trans hsub, he⟩
  · intro t ht hu hD
    have h := List.all_eq_true.mp h4 t (List.mem_range.mpr hu)
    simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at h
    obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp (h.resolve_left (by aesop))
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨T,hT,he⟩ := hv iv hiv t hc.1 hc.2
    exact ⟨T, hT.trans hsub, he⟩

private def Res (p n : ℕ) : Prop := ∀ c, c < p → ∃ R : Finset ℕ,
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ 100 ∧ (∑ d ∈ R, d) % p = c

private lemma repeat_prime {m p n : ℕ} (hp : p.Prime) (hlo : 11 ≤ p) (hhi : p ≤ 23)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hd : n ∣ m) (hres : Res p n)
    (h3 : 3 ∣ m) (h6 : 6000 ≤ m * p) (hc : Cov (m * p)) :
    ∀ k, 1 ≤ k → Cov (m * p ^ k)
  | 0, hk => by omega
  | 1, _ => by simpa using hc
  | k + 2, _ => by
    have ih := repeat_prime hp hlo hhi hm hnd hd hres h3 h6 hc (k+1) (by omega)
    have hM : 0 < m * p ^ (k + 1) := by positivity
    have hprop := three_le_prop (dvd_mul_of_dvd_left h3 (p ^ (k + 1))) hM
    have hbig := h6.trans (Nat.mul_le_mul_left m (Nat.le_self_pow (by omega : k + 1 ≠ 0) p))
    refine cov_lift hp hnd hm 100 ih ?_ ?_ ?_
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

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 9 * u)
    (hs : ∑ d ∈ (9 * u).divisors, d = s) :
    ∑ d ∈ (9 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 9 * (u * q ^ e) = 9 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 9 * u) : ¬ q ∣ 9 * (u * p ^ k) := by
  rw [show 9 * (u * p ^ k) = 9 * u * p ^ k by ring]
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

private lemma no_prod {p m n : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hn : ¬ p ∣ n) : ¬ p ∣ m * n :=
  fun h => (hp.dvd_mul.mp h).elim hm hn

private lemma extend_root {m p r a b c : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp1 : 13 ≤ p) (hpr : p < r) (hr1 : r ≤ 23)
    (h3 : 3 ∣ m) (h11 : ¬ 11 ∣ m) (hp0 : ¬ p ∣ m) (hr0 : ¬ r ∣ m)
    (h6 : 6000 ≤ m * 11 * p * r) (hc : Cov (m * 11 * p * r) ∧ Small (m * 11 * p * r))
    (r11 : Res 11 (m * p * r)) (rp : Res p (m * 11 * r)) (rr : Res r (m * 11 * p))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ c) :
    Cov (m * 11 ^ a * p ^ b * r ^ c) ∧ Small (m * 11 ^ a * p ^ b * r ^ c) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact h11 (dvd_zero _))
  have hpp := hp.pos
  have hrp := hr.pos
  have e11 : Nat.Prime 11 := by decide
  have da : 11 ∣ 11 ^ a := dvd_pow_self _ (by omega)
  have db : p ∣ p ^ b := dvd_pow_self _ (by omega)
  have dc : r ∣ r ^ c := dvd_pow_self _ (by omega)
  have hd1 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left m da) (dvd_refl p)) (dvd_refl r)
  have hd2 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left m da) db) (dvd_refl r)
  have hd3 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left m da) db) dc
  refine ⟨?_, small_mono hc.2 hd3 (by positivity)⟩
  have c11 : Cov (m * p * r * 11 ^ a) := by
    have eq : m * p * r * 11 = m * 11 * p * r := by ring
    refine repeat_prime e11 le_rfl (by decide) (by positivity) ?_ dvd_rfl r11
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _) (by rw [eq]; exact h6) (eq.symm ▸ hc.1) a ha
    exact no_prod e11 (no_prod e11 h11 (by intro h; have := (Nat.prime_dvd_prime_iff_eq e11 hp).mp h; omega))
      (by intro h; have := (Nat.prime_dvd_prime_iff_eq e11 hr).mp h; omega)
  have cp : Cov (m * 11 ^ a * r * p ^ b) := by
    have eq : m * 11 ^ a * r * p = m * 11 ^ a * p * r := by ring
    refine repeat_prime hp (by omega) (by omega) (by positivity) ?_
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left m da) (dvd_refl r)) rp
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _) ?_ ?_ b hb
    · exact no_prod hp (no_prod hp hp0 (not_dvd_pow hp e11 (by omega)))
        (by intro h; have := (Nat.prime_dvd_prime_iff_eq hp hr).mp h; omega)
    · rw [eq]; exact h6.trans (Nat.le_of_dvd (by positivity) hd1)
    · rw [show m * 11 ^ a * r * p = m * p * r * 11 ^ a by ring]; exact c11
  refine repeat_prime hr (by omega) hr1 (by positivity)
    (no_prod hr (no_prod hr hr0 (not_dvd_pow hr e11 (by omega))) (not_dvd_pow hr hp (by omega)))
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left m da) db) rr
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _) (h6.trans (Nat.le_of_dvd (by positivity) hd2)) ?_ c hd
  rw [show m * 11 ^ a * p ^ b * r = m * 11 ^ a * r * p ^ b by ring]
  exact cp

private lemma res11_1989 : Res 11 1989 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{1,17}, by decide⟩
  · exact ⟨{1,3,9,17}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res11_2223 : Res 11 2223 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{1,9,19}, by decide⟩
  · exact ⟨{19}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res11_5967 : Res 11 5967 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{1,17}, by decide⟩
  · exact ⟨{1,3,9,17}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res11_6669 : Res 11 6669 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{1,9,19}, by decide⟩
  · exact ⟨{19}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res11_8073 : Res 11 8073 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{1,3,13,23}, by decide⟩
  · exact ⟨{3,27}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res11_8721 : Res 11 8721 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,9,17}, by decide⟩
  · exact ⟨{17}, by decide⟩
  · exact ⟨{1,17}, by decide⟩
  · exact ⟨{19}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res13_1683 : Res 13 1683 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,17}, by decide⟩
  · exact ⟨{1,3,11,17}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩

private lemma res13_1881 : Res 13 1881 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,9,19}, by decide⟩
  · exact ⟨{19}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩

private lemma res13_5049 : Res 13 5049 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,17}, by decide⟩
  · exact ⟨{1,3,11,17}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩

private lemma res13_5643 : Res 13 5643 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,9,19}, by decide⟩
  · exact ⟨{19}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩

private lemma res13_6831 : Res 13 6831 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,3,27}, by decide⟩
  · exact ⟨{9,23}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩

private lemma res17_1287 : Res 17 1287 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{3,9,11,13}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{9,13}, by decide⟩
  · exact ⟨{3,9,11}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{3,9,13}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,13}, by decide⟩

private lemma res17_3861 : Res 17 3861 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{3,9,11,13}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{9,13}, by decide⟩
  · exact ⟨{3,9,11}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{3,9,13}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,13}, by decide⟩

private lemma res17_5643 : Res 17 5643 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{19}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,19}, by decide⟩
  · exact ⟨{3,9,11}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{3,9,11,19}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,11,19}, by decide⟩

private lemma res19_1287 : Res 19 1287 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{3,9,13}, by decide⟩
  · exact ⟨{1,3,9,13}, by decide⟩
  · exact ⟨{3,11,13}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{1,3,9,11,13}, by decide⟩

private lemma res19_3861 : Res 19 3861 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{3,9,13}, by decide⟩
  · exact ⟨{1,3,9,13}, by decide⟩
  · exact ⟨{3,11,13}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{1,3,9,11,13}, by decide⟩

private lemma res19_5049 : Res 19 5049 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{17,27}, by decide⟩
  · exact ⟨{9,17}, by decide⟩
  · exact ⟨{1,9,17}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{1,9,17,27}, by decide⟩
  · exact ⟨{17}, by decide⟩
  · exact ⟨{1,17}, by decide⟩

private lemma res23_3861 : Res 23 3861 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{3,9,13}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,3,11,13}, by decide⟩
  · exact ⟨{3,9,13,27}, by decide⟩
  · exact ⟨{3,27}, by decide⟩
  · exact ⟨{1,3,27}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{3,11,27}, by decide⟩
  · exact ⟨{1,3,11,27}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{9,13}, by decide⟩

private lemma root_2_13_17 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 2 * 11 ^ a * 13 ^ b * 17 ^ c) ∧ Small (3 ^ 2 * 11 ^ a * 13 ^ b * 17 ^ c) := by
  have hs : ∑ d ∈ (21879 : ℕ).divisors, d = 39312 := by
    rw [show (21879 : ℕ) = 3 ^ 2 * 11 ^ 1 * 13 ^ 1 * 17 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_1989 res13_1683 res17_1287 ha hb hc
  exact root_ok (by decide) hs [7293, 2431, 1989, 1683, 1287, 663, 561, 429, 221, 187, 153, 143, 117, 99, 51, 39, 33, 17, 13, 11, 9, 3, 1] (by decide +kernel)

private lemma root_2_13_19 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 2 * 11 ^ a * 13 ^ b * 19 ^ c) ∧ Small (3 ^ 2 * 11 ^ a * 13 ^ b * 19 ^ c) := by
  have hs : ∑ d ∈ (24453 : ℕ).divisors, d = 43680 := by
    rw [show (24453 : ℕ) = 3 ^ 2 * 11 ^ 1 * 13 ^ 1 * 19 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_2223 res13_1881 res19_1287 ha hb hc
  exact root_ok (by decide) hs [8151, 2717, 2223, 1881, 1287, 741, 627, 429, 247, 209, 171, 143, 117, 99, 57, 39, 33, 19, 13, 11, 9, 3, 1] (by decide +kernel)

private lemma root_3_13_17 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 3 * 11 ^ a * 13 ^ b * 17 ^ c) ∧ Small (3 ^ 3 * 11 ^ a * 13 ^ b * 17 ^ c) := by
  have hs : ∑ d ∈ (65637 : ℕ).divisors, d = 120960 := by
    rw [show (65637 : ℕ) = 3 ^ 3 * 11 ^ 1 * 13 ^ 1 * 17 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_5967 res13_5049 res17_3861 ha hb hc
  exact root_ok (by decide) hs [21879, 7293, 5967, 5049, 3861, 2431, 1989, 1683, 1287, 663, 561, 459, 429, 351, 297, 221, 187, 153, 143, 117, 99, 51, 39, 33, 27, 17, 13, 11, 9, 3, 1] (by decide +kernel)

private lemma root_3_13_19 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 3 * 11 ^ a * 13 ^ b * 19 ^ c) ∧ Small (3 ^ 3 * 11 ^ a * 13 ^ b * 19 ^ c) := by
  have hs : ∑ d ∈ (73359 : ℕ).divisors, d = 134400 := by
    rw [show (73359 : ℕ) = 3 ^ 3 * 11 ^ 1 * 13 ^ 1 * 19 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_6669 res13_5643 res19_3861 ha hb hc
  exact root_ok (by decide) hs [24453, 8151, 6669, 5643, 3861, 2717, 2223, 1881, 1287, 741, 627, 513, 429, 351, 297, 247, 209, 171, 143, 117, 99, 57, 39, 33, 27, 19, 13, 11, 9, 3, 1] (by decide +kernel)

private lemma root_3_13_23 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 3 * 11 ^ a * 13 ^ b * 23 ^ c) ∧ Small (3 ^ 3 * 11 ^ a * 13 ^ b * 23 ^ c) := by
  have hs : ∑ d ∈ (88803 : ℕ).divisors, d = 161280 := by
    rw [show (88803 : ℕ) = 3 ^ 3 * 11 ^ 1 * 13 ^ 1 * 23 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_8073 res13_6831 res23_3861 ha hb hc
  exact root_ok (by decide) hs [29601, 9867, 8073, 6831, 3861, 3289, 2691, 2277, 1287, 897, 759, 621, 429, 351, 299, 297, 253, 207, 143, 117, 99, 69, 39, 33, 27, 23, 13, 11, 9, 3, 1] (by decide +kernel)

private lemma root_3_17_19 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 3 * 11 ^ a * 17 ^ b * 19 ^ c) ∧ Small (3 ^ 3 * 11 ^ a * 17 ^ b * 19 ^ c) := by
  have hs : ∑ d ∈ (95931 : ℕ).divisors, d = 172800 := by
    rw [show (95931 : ℕ) = 3 ^ 3 * 11 ^ 1 * 17 ^ 1 * 19 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_8721 res17_5643 res19_5049 ha hb hc
  exact root_ok (by decide) hs [31977, 10659, 8721, 5643, 5049, 3553, 2907, 1881, 1683, 969, 627, 561, 513, 459, 323, 297, 209, 187, 171, 153, 99, 57, 51, 33, 27, 19, 17, 11, 9, 3, 1] (by decide +kernel)

private def baseL : List ℕ := [33,11,9,3,1]

private lemma approximate (j : ℕ) (h : j ≤ 48) :
    ∃ U ⊆ (99 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 8 := by
  have cert : ∀ i : Fin 49, (subsetSumIvs baseL).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 8)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 8)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL, 99 % d = 0 ∧ d < 99 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 99 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 12*q + 92 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 46 ≤ t) (ht' : t < 46*q + (46 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 46) / q
  have hj : j ≤ 48 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 46 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 46 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 46) q
    have hm := Nat.mod_lt (t - 46) hp.pos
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq13 : 13 ≤ q) (hnd : ¬ q ∣ M) (hd : 99 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 12 * q + 92 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq13 hnd hd hM hcov hbig k
    refine cov_lift hq hnd hM (46 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 46 < q * (46 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 46 q
        have := Nat.mod_lt 46 hq.pos
        omega
      have hhi := Nat.mul_div_le 46 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (46 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 99).trans hd) hM
      have aux : 12 * q * q + 92 * q + 4 * (∑ d ∈ M.properDivisors, d) ≤
          q * (∑ d ∈ M.properDivisors, d) + 4 * (12 * q + 92) := by
        obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 4 ≤ q by omega)
        nlinarith [Nat.mul_le_mul_left x hbig]
      nlinarith [Nat.mul_le_mul_left q h1]

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : x * x ≤ y * y := Nat.mul_le_mul h h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (9 * (u * q ^ e)) < s * sigmaPE q e ∧ 9 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (9 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 9 * u + 12 * q + 92 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

private def LG (k u s lo : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), ys.length = k → CSol u s lo ys → NoFail u s ys

private lemma csol_head {u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys)) :
    lo ≤ q ∧ q.Prime ∧ 1 ≤ e := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩

private lemma csol_with {u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys))
    (hl : lo' ≤ q) : CSol u s lo' ((q, e) :: ys) := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩

private lemma csol_total : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), CSol u s lo ys →
    ∃ W T, 2 * (9 * (u * T)) < s * W ∧ 9 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T
  | [], _, _, _, h => h.elim
  | [(q, e)], u, s, lo, h => by
    obtain ⟨hlo, hq, he, hab, hsz⟩ := h
    refine ⟨sigmaPE q e, q ^ e, hab, hsz, ?_, ?_, pow_pos hq.pos e⟩
    · show lo ^ 1 ≤ q ^ e
      rw [pow_one]
      exact le_trans hlo (pow_ge_self hq.one_lt.le he)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      simpa using hA.le
  | (q, e) :: y :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total (y :: ys) _ _ _ hrest
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, Nat.mul_pos (pow_pos hq.pos e) hT⟩
    · calc 2 * (9 * (u * (q ^ e * T))) = 2 * (9 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 9 * (u * (q ^ e * T)) = 9 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ (y :: ys).length ≤ (q + 2) ^ (y :: ys).length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo (pow_ge_self hq.one_lt.le he)
      calc lo ^ ((q, e) :: y :: ys).length = lo * lo ^ (y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: y :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ (y :: ys).length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ (y :: ys).length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring

private lemma invBound {u s q e : ℕ} (h : 15 * u ≤ s) : 15 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 15 * (u * q ^ e) = (15 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 15 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have hu35 : 35 ≤ u := by
        by_contra! hu
        have hsmall := Nat.mul_le_mul hu.le hu.le
        exact (by decide : ¬ NB ≤ 35 * 35) (hNB.trans hsmall)
      have huq : u ≤ 9 * q := by omega
      have h1 : u * u ≤ 9 * (u * T) := by
        calc u * u ≤ u * (9 * T) := Nat.mul_le_mul_left _ (by omega)
          _ = 9 * (u * T) := by ring
      exact absurd (lt_of_le_of_lt (hNB.trans h1) hsz) (lt_irrefl _)
    · rcases ys with _ | ⟨y, ys⟩
      · trivial
      · obtain ⟨-, -, -, -, hrest⟩ := hc
        have hu : u ≤ u * q ^ e := Nat.le_mul_of_pos_right _ (pow_pos hq.pos e)
        exact deep (y :: ys) _ _ _ (invBound hinv) (okL_false hu hok) hrest

private lemma condB_of_csol {u s lo t : ℕ} {ys : List (ℕ × ℕ)} (hc : CSol u s lo ys)
    (ht2 : 2 ≤ t) (htlo : t ≤ lo) : condB ys.length u s t = true := by
  obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total ys u s lo hc
  simp only [condB, Bool.and_eq_true, Nat.blt_eq]
  have htT : t ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left htlo _) hpow
  constructor
  · have hr := hrat t ht2 htlo
    have hpos : 0 < (t - 1) ^ ys.length := pow_pos (by omega) _
    have e1 : 2 * (9 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (9 * u) * (t - 1) ^ ys.length * T
          = 2 * (9 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 9 * u * t ^ ys.length ≤ 9 * u * T := Nat.mul_le_mul_left _ htT
      _ = 9 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 9 * u - 92) / 12 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    9 * u + 12 * q + 92 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 9 * u - 92) / 12 < q := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      omega
    omega
  have h2 : 2 ≤ thr u s lo := le_trans hlo2 (le_max_left _ _)
  have hcb := condB_of_csol (csol_with hc le_rfl) h2 hthr
  rw [hlen] at hcb
  simp [nodeOK, hcb] at h

private def leLoop (u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if okL (u * pe) then
      (if Nat.blt (s * se) (2 * (9 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 15 * u ≤ s)
    (hnext : ∀ u' s', 15 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (9 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 15 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
    subst hpe hse
    by_cases hb : okL (u * q ^ j) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have h1 := h.1
        rw [if_pos (Nat.blt_eq.mpr hdef)] at h1
        exact hnext _ _ hinv' h1 ys hlen hc
      · exact leLoop_sound hq hinv hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ]) h.2 e ys hlt hlen hdef hc
    · have hb' : okL (u * q ^ j) = false := by simpa using hb
      exact deep ys _ _ _ hinv'
        (okL_false (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 hj)) hb') hc

private def LGh (k u s lo hi : ℕ) : Prop :=
  15 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 15 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 15 * u' ≤ s' → next u' s' (q + 2) = true →
      LG k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → lqLoop (k' + 1) u s hi next f q = true →
      ∀ (q1 e1 : ℕ) (ys : List (ℕ × ℕ)), ys.length = k' → (hi = 0 ∨ q1 < hi) →
        CSol u s q ((q1, e1) :: ys) → NoFail (u * q1 ^ e1) (s * sigmaPE q1 e1) ys
  | 0, _, _, _, h => by simp [lqLoop] at h
  | f + 1, q, hodd, hlo13, h => by
    intro q1 e1 ys hlen hhi hc
    simp only [lqLoop] at h
    obtain ⟨hlo, hq1, he1⟩ := csol_head hc
    have hh : (Nat.beq hi 0 || Nat.blt q hi) = true := by
      rcases hhi with rfl | hlt
      · rfl
      · simp [Nat.blt_eq.mpr (lt_of_le_of_lt hlo hlt)]
    by_cases hb : ((Nat.beq hi 0 || Nat.blt q hi) && condB (k' + 1) u s q && okL (u * q)) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq1 hlo13)] at h1
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, hdef, hrest⟩ := hc
          exact leLoop_sound hq1 hinv (hnext q · · hodd hlo13) 80 1 q (1 + q) (pow_one q).symm
            (by simp [sigmaPE]) h1 e1 (y :: ys) he1 hlen hdef hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq1.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact lqLoop_sound hinv hnext f (q + 2) (by omega) (by omega) h.2 q1 e1 ys hlen hhi
          (csol_with hc (by omega))
    · by_cases hc1 : condB (k' + 1) u s q = true
      · have hok : okL (u * q) = false := by
          cases h2 : okL (u * q)
          · rfl
          · rw [hh, hc1, h2] at hb
            exact absurd rfl hb
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, -, hrest⟩ := hc
          have hle : u * q ≤ u * q1 ^ e1 :=
            Nat.mul_le_mul_left _ (le_trans hlo (pow_ge_self hq1.one_lt.le he1))
          exact deep _ _ _ _ (invBound hinv) (okL_false hle hok) hrest
      · exfalso
        apply hc1
        have := condB_of_csol hc (by omega) le_rfl
        have hl : ((q1, e1) :: ys).length = k' + 1 := by simp [hlen]
        rwa [hl] at this

private def lchk (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | 1, u, s, lo, _ => nodeOK 1 u s lo
  | k + 2, u, s, lo, hi => nodeOK (k + 2) u s lo &&
      lqLoop (k + 2) u s hi
        (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo

private lemma lchk_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) :
    ∀ (k u s lo hi : ℕ), lchk sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → LGh k u s lo hi
  | 0, _, _, _, _, _, _, _ => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨y, ys⟩
    · exact False.elim hc
    · simp at hlen
  | 1, u, s, lo, hi, h, _, hlo13 => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · have h' : nodeOK 1 u s lo = true := h
      refine ⟨nodeOK_sound h' (by omega) hlen hc, ?_⟩
      have : ys = [] := by simpa using hlen
      subst this
      trivial
  | k + 2, u, s, lo, hi, h, hodd, hlo13 => by
    intro hinv ys hlen hhd hc
    change (nodeOK (k + 2) u s lo && lqLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo) = true at h
    rw [Bool.and_eq_true] at h
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · refine ⟨nodeOK_sound h.1 (by omega) hlen hc, ?_⟩
      have hl : ys.length = k + 1 := by simp at hlen; omega
      refine lqLoop_sound (k' := k + 1) hinv ?_ 1000000 lo hodd hlo13 h.2 q e ys hl
        (hhd (q, e) (by simp)) hc
      intro q' u' s' hqo hq13 hinv' hn ys' hlen' hc'
      rcases Bool.or_eq_true_iff.mp hn with hskp | hc2
      · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
        simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
        have := hsk x hx
        rw [h1, h2, h3, h4] at this
        exact this hinv' ys' hlen' (fun _ _ => Or.inl rfl) hc'
      · exact lchk_sound sk hsk (k + 1) u' s' (q' + 2) 0 hc2 (by omega) (by omega) hinv' ys' hlen'
          (fun _ _ => Or.inl rfl) hc'

private lemma lsk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0 := by
  simp

/- ### Assembly of the cases -/

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 143 ≤ u0) (hS0 : ∑ d ∈ (9 * u0).divisors, d = S0)
    (cov1 : Cov (9 * (u0 * q1 ^ e1))) (sm1 : Small (9 * (u0 * q1 ^ e1))) (h99 : 99 ∣ 9 * u0)
    (nd0 : ∀ q, q.Prime → q1 ≤ q → ¬ q ∣ 9 * u0)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 9 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 le_rfl) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 143 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
  have hb2 : 143 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 143 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 143 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have m0 : 9 * u0 ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      9 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 9 * (u0 * q1 ^ e1) ∈
      (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      9 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 9 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      9 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 9 * u0) (by omega)
  have hP1 := propsum (N := 9 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 9 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
    intro T hT hs
    exact hW.2 (pseudoperfect_of_complement (by omega) (by rw [hS4]; exact hAb) hT (by rw [hS4]; exact hs))
  have hq1N : q1 < NB := by
    have : q1 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
      calc q1 ≤ u0 * q1 ^ e1 := le_trans g1 (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  by_cases hDs : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_mono sm1 (Nat.mem_properDivisors.mp m1).1 (by omega) _ (by omega) hsm hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have hd : ∀ u, 99 ∣ 9 * (u0 * u) := fun u => by rw [← mul_assoc]; exact h99.trans (dvd_mul_right _ _)
  have L2 : 12 * q2 + 92 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (hd _) (by omega) cov1 L2 e2
  rw [show 9 * (u0 * q1 ^ e1) * q2 ^ e2 = 9 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 12 * q3 + 92 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (by rw [mul_assoc u0]; exact hd _) (by omega) cov2 L3 e3
  rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 12 * q4 + 92 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (by rw [mul_assoc u0, mul_assoc u0]; exact hd _) (by omega) cov3 L4 e4
  rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs




private def Seed (e p a b : ℕ) : Prop :=
  let u := 3 ^ (e - 2) * (11 ^ a * p ^ b)
  let s := sigmaPE 3 e * sigmaPE 11 a * sigmaPE p b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {e p a b u s : ℕ} (hu : 3 ^ (e - 2) * (11 ^ a * p ^ b) = u)
    (hs : sigmaPE 3 e * sigmaPE 11 a * sigmaPE p b = s) (hinv : 15 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : LGh 4 u s 17 0) : Seed e p a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact hl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private def size (e p a b : ℕ) := 9 * (3 ^ (e - 2) * (11 ^ a * p ^ b)) * 17 ^ 4

private lemma size_mono {e p a b i j : ℕ} (hp : 0 < p) (ha : i ≤ a) (hb : j ≤ b) :
    size e p i j ≤ size e p a b :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right hp hb))))

private lemma ratio { e a p b r c x i y j z k P R X Y Z : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 13 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (hp2 : 2 ≤ P) (hr2 : 2 ≤ R) (hx2 : 2 ≤ X) (hy2 : 2 ≤ Y) (hz2 : 2 ≤ Z)
    (hp3 : P ≤ p) (hr3 : R ≤ r) (hx3 : X ≤ x) (hy3 : Y ≤ y) (hz3 : Z ≤ z)
    (hW : (3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird)
    (hm : sigmaPE 3 e * (11 * P * R * X * Y * Z) ≤
      2 * 3 ^ e * (10 * (P-1) * (R-1) * (X-1) * (Y-1) * (Z-1))) : False := by
  have h11 : Nat.Prime 11 := by decide
  have h3 : Nat.Prime 3 := by decide
  have s0 := sum_divisors_prime_pow_eq_sigmaPE h3 e
  have s1 := congrArg (· * sigmaPE 11 a) s0
  rw [← sig_mul_pow h11 (not_dvd_pow h11 h3 (by omega))] at s1
  have s2 := congrArg (· * sigmaPE p b) s1
  rw [← sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h11 (by omega)))] at s2
  have s3 := congrArg (· * sigmaPE r c) s2
  rw [← sig_mul_pow hr (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h11 (by omega))) (not_dvd_pow hr hp (by omega)))] at s3
  have s4 := congrArg (· * sigmaPE x i) s3
  rw [← sig_mul_pow hx (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h11 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))] at s4
  have s5 := congrArg (· * sigmaPE y j) s4
  rw [← sig_mul_pow hy (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h11 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))] at s5
  have s6 := congrArg (· * sigmaPE z k) s5
  rw [← sig_mul_pow hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h11 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))] at s6
  have b0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 11) le_rfl a).le
  have b1 := (sigmaPE_mul_sub_lt_of_le hp2 hp3 b).le
  have b2 := (sigmaPE_mul_sub_lt_of_le hr2 hr3 c).le
  have b3 := (sigmaPE_mul_sub_lt_of_le hx2 hx3 i).le
  have b4 := (sigmaPE_mul_sub_lt_of_le hy2 hy3 j).le
  have b5 := (sigmaPE_mul_sub_lt_of_le hz2 hz3 k).le
  have hv := Nat.mul_le_mul_left (sigmaPE 3 e)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4) b5)
  let d := 10 * (P-1) * (R-1) * (X-1) * (Y-1) * (Z-1)
  have hle : (sigmaPE 3 e * sigmaPE 11 a * sigmaPE p b * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k) * d ≤ 2 * (3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) * d := by
    calc _ = sigmaPE 3 e * ((sigmaPE 11 a * (11-1)) * (sigmaPE p b * (P-1)) * (sigmaPE r c * (R-1)) *
          (sigmaPE x i * (X-1)) * (sigmaPE y j * (Y-1)) * (sigmaPE z k * (Z-1))) := by unfold d; norm_num; ring
      _ ≤ _ := hv
      _ = sigmaPE 3 e * (11 * P * R * X * Y * Z) * (11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) := by ring
      _ ≤ 2 * 3 ^ e * d * (11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  have hd : 0 < d := by
    have bp : 0 < P-1 := by omega
    have br : 0 < R-1 := by omega
    have bx : 0 < X-1 := by omega
    have by' : 0 < Y-1 := by omega
    have bz : 0 < Z-1 := by omega
    unfold d
    positivity
  have hh := Nat.le_of_mul_le_mul_right hle hd
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) (by
    have := hp.pos; have := hr.pos; have := hx.pos; have := hy.pos; have := hz.pos; positivity)
  rw [s6] at hs
  omega

private def Allowed (e p r : ℕ) : Prop :=
  (e = 2 ∧ p = 13 ∧ (r = 17 ∨ r = 19)) ∨
  (e = 3 ∧ p = 13 ∧ (r = 17 ∨ r = 19 ∨ r = 23)) ∨
  (e = 3 ∧ p = 17 ∧ r = 19)

private lemma choices { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 13 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : 2 ≤ e) (he' : e < 4) (hW : (3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : Allowed e p r := by
  have h17 : 17 ≤ r := prime_gap hr (a := 15) (by omega) (by decide)
  have h19 : 19 ≤ x := by omega
  have h23 : 23 ≤ y := prime_gap hy (a := 21) (by omega) (by decide)
  have h29 : 29 ≤ z := prime_gap hz (a := 25) (by omega) (by decide)
  have px : p = 13 ∨ 17 ≤ p := by
    by_cases h : p = 13
    · exact Or.inl h
    exact Or.inr (prime_gap hp (a := 14) (by omega) (by decide))
  have rx : r = 17 ∨ r = 19 ∨ 23 ≤ r := by
    by_cases h : r = 17
    · exact Or.inl h
    have hh : 19 ≤ r := prime_gap hr (a := 18) (by omega) (by decide)
    by_cases h' : r = 19
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr (prime_gap hr (a := 20) (by omega) (by decide)))
  unfold Allowed
  interval_cases e
  · have pp : p = 13 := by
      by_contra h
      have gp : 17 ≤ p := by omega
      have gr : 19 ≤ r := by omega
      have gx : 23 ≤ x := prime_gap hx (a := 21) (by omega) (by decide)
      have gy : 29 ≤ y := prime_gap hy (a := 25) (by omega) (by decide)
      have gz : 31 ≤ z := by omega
      exact @ratio _ a p b r c x i y j z k 17 19 23 29 31 hp hr hx hy hz hp1 hpr hrx hxy hyz
        (by decide) (by decide) (by decide) (by decide) (by decide) gp gr gx gy gz hW (by decide +kernel)
    have rr : r = 17 ∨ r = 19 := by
      by_contra h
      have gp : 13 ≤ p := by omega
      have gr : 23 ≤ r := by omega
      have gx : 29 ≤ x := prime_gap hx (a := 25) (by omega) (by decide)
      have gy : 31 ≤ y := by omega
      have gz : 37 ≤ z := prime_gap hz (a := 33) (by omega) (by decide)
      exact @ratio _ a p b r c x i y j z k 13 23 29 31 37 hp hr hx hy hz hp1 hpr hrx hxy hyz
        (by decide) (by decide) (by decide) (by decide) (by decide) gp gr gx gy gz hW (by decide +kernel)
    exact Or.inl ⟨rfl,pp,rr⟩
  · have pp : p = 13 ∨ p = 17 := by
      by_contra h
      have gp : 19 ≤ p := prime_gap hp (a := 18) (by omega) (by decide)
      have gr : 23 ≤ r := prime_gap hr (a := 21) (by omega) (by decide)
      have gx : 29 ≤ x := prime_gap hx (a := 25) (by omega) (by decide)
      have gy : 31 ≤ y := by omega
      have gz : 37 ≤ z := prime_gap hz (a := 33) (by omega) (by decide)
      exact @ratio _ a p b r c x i y j z k 19 23 29 31 37 hp hr hx hy hz hp1 hpr hrx hxy hyz
        (by decide) (by decide) (by decide) (by decide) (by decide) gp gr gx gy gz hW (by decide +kernel)
    right
    rcases pp with h | h
    · left
      refine ⟨rfl,h,?_⟩
      by_contra hh
      have gp : 13 ≤ p := by omega
      have gr : 29 ≤ r := prime_gap hr (a := 24) (by omega) (by decide)
      have gx : 31 ≤ x := by omega
      have gy : 37 ≤ y := prime_gap hy (a := 33) (by omega) (by decide)
      have gz : 41 ≤ z := prime_gap hz (a := 39) (by omega) (by decide)
      exact @ratio _ a p b r c x i y j z k 13 29 31 37 41 hp hr hx hy hz hp1 hpr hrx hxy hyz
        (by decide) (by decide) (by decide) (by decide) (by decide) gp gr gx gy gz hW (by decide +kernel)
    · right
      refine ⟨rfl,h,?_⟩
      by_contra hh
      have gp : 17 ≤ p := by omega
      have gr : 23 ≤ r := by omega
      have gx : 29 ≤ x := prime_gap hx (a := 25) (by omega) (by decide)
      have gy : 31 ≤ y := by omega
      have gz : 37 ≤ z := prime_gap hz (a := 33) (by omega) (by decide)
      exact @ratio _ a p b r c x i y j z k 17 23 29 31 37 hp hr hx hy hz hp1 hpr hrx hxy hyz
        (by decide) (by decide) (by decide) (by decide) (by decide) gp gr gx gy gz hW (by decide +kernel)

private def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H1.lean
-- Use the sorted support argument of OddWeirdCover.sorted_support for the first two primes.
private lemma support {n : ℕ} (hn : n ≠ 0) (ho : Odd n) (hcard : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : 11 ∣ n) :
    ∃ u q r s t, n.primeFactors.sort = [3,11,u,q,r,s,t] := by
  have info (p : ℕ) (hp : p ∈ n.primeFactors.sort) :
      p.Prime ∧ Odd p ∧ p ≠ 5 ∧ p ≠ 7 := by
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hd := Nat.dvd_of_mem_primeFactors hm
    exact ⟨Nat.prime_of_mem_primeFactors hm, ho.of_dvd_nat hd,
      (fun heq => h5 (heq ▸ hd)), fun heq => h7 (heq ▸ hd)⟩
  have hlen : n.primeFactors.sort.length = 7 := by simpa using hcard
  have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩ : p ∈ n.primeFactors)
  have m3 := hmem (by decide) h3
  have m11 := hmem (by decide) h11
  have ord : n.primeFactors.sort.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  generalize n.primeFactors.sort = L at info hlen m3 m11 ord ⊢
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨q, _ | ⟨r, _ | ⟨s, _ | ⟨t, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  obtain ⟨ha,ord⟩ := List.pairwise_cons.mp ord
  obtain ⟨hb,_⟩ := List.pairwise_cons.mp ord
  have hab := ha b (by simp)
  have a3 : a = 3 := by
    obtain ⟨hp, ⟨k,hk⟩, _⟩ := info a (by simp)
    have := hp.two_le
    rcases List.mem_cons.mp m3 with h | h
    · exact h.symm
    · have := ha 3 h
      omega
  subst a
  have b11 : b = 11 := by
    obtain ⟨hp, ⟨k,hk⟩, hn5, hn7⟩ := info b (by simp)
    have hn9 : b ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
    rcases List.mem_cons.mp ((List.mem_cons.mp m11).resolve_left (by decide)) with h | h
    · exact h.symm
    · have := hb 11 h
      omega
  exact ⟨c,q,r,s,t, by rw [b11]⟩

private lemma finish {n : ℕ} (cl : Closes [(3,2,false),(11,1,false)] 13 5 (10^21))
    (hn : n < 10^21) (ho : Odd n) (ha : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 7)
    (he : 2 ≤ n.factorization 3) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : 11 ∣ n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rintro rfl; exact h5 (dvd_zero _)
  obtain ⟨u,q,r,s,t,hsort⟩ := support hn0 ho hc h3 h5 h7 h11
  have hi (p : ℕ) (hp : p ∈ [3,11,u,q,r,s,t]) : p.Prime ∧ Odd p ∧ 0 < n.factorization p := by
    rw [← hsort] at hp
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hp' := Nat.prime_of_mem_primeFactors hm
    have hd' := Nat.dvd_of_mem_primeFactors hm
    exact ⟨hp', ho.of_dvd_nat hd', hp'.factorization_pos_of_dvd hn0 hd'⟩
  have horder := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at horder
  have tail : [11,u,q,r,s,t].Pairwise (· < ·) := (List.pairwise_cons.mp horder).2
  obtain ⟨hlu,htu⟩ := List.pairwise_cons.mp tail
  obtain ⟨hl0,ht0⟩ := List.pairwise_cons.mp htu
  have h11u := hlu u (by simp)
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
  let F := fun p => (p, n.factorization p)
  let xs := [F 3,F 11]
  let ys := [F u,F q,F r,F s,F t]
  have heq : xs ++ ys = [3,11,u,q,r,s,t].map F := rfl
  have hprod : ((xs ++ ys).map fun (p,e) => p ^ e).prod = n := by
    rw [heq, ← hsort, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hprimes : ∀ x ∈ xs ++ ys, x.1.Prime := by
    rw [heq]
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (hi p hp).1
  have hpairs : (xs ++ ys).Pairwise (fun x y => x.1 < y.1) := by
    rw [heq, List.pairwise_map]
    exact horder
  by_contra hw
  have hw' : n.Weird := ⟨ha, hw⟩
  refine cl xs ys ?_ ⟨hprimes,hpairs⟩
    (by rw [hprod]; exact hn) (by rw [hprod]; exact hw') (by rw [hprod]; exact hd)
  exact ⟨.cons ⟨(by decide : Nat.Prime 3), rfl,he,by simp⟩
      (.cons ⟨(by decide : Nat.Prime 11), rfl,(hi 11 (by simp)).2.2,by simp⟩ .nil),
    ⟨by change 13 ≤ u; omega,by change 2 < u; omega,pu,ou,eu,
      by change u+2 ≤ q; omega,by change 2 < q; omega,pq,oq,eq,
      by change q+2 ≤ r; omega,by change 2 < r; omega,pr,orr,er,
      by change r+2 ≤ s; omega,by change 2 < s; omega,ps,os,es,
      by change s+2 ≤ t; omega,by change 2 < t; omega,pt,ot,et,trivial⟩, rfl⟩

private lemma root_cases {e p r a b c : ℕ} (h : Allowed e p r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ e * 11 ^ a * p ^ b * r ^ c) ∧ Small (3 ^ e * 11 ^ a * p ^ b * r ^ c) := by
  rcases h with ⟨rfl,rfl,rfl|rfl⟩ | ⟨rfl,rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact root_2_13_17 ha hb hc
  · exact root_2_13_19 ha hb hc
  · exact root_3_13_17 ha hb hc
  · exact root_3_13_19 ha hb hc
  · exact root_3_13_23 ha hb hc
  · exact root_3_17_19 ha hb hc

private def AllSeeds : Prop := ∀ {e p r a b}, Allowed e p r → 1 ≤ a → 1 ≤ b →
    size e p a b < NB → Seed e p a b

private lemma lower_case { e a p b r c x i y j z k : ℕ} (seeds : AllSeeds)
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 13 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : 2 ≤ e) (he' : e < 4) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k < NB) (hW : (3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird)
    (hdef : ∀ d ∈ (3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient) : False := by
  have hch := choices hp hr hx hy hz hp1 hpr hrx hxy hyz he he' hW
  have h17 : 17 ≤ r := prime_gap hr (a := 15) (by omega) (by decide)
  have hpp := hp.pos
  let u := 3 ^ (e - 2) * (11 ^ a * p ^ b)
  have hu : 143 ≤ u := by
    have hp13 : 13 ≤ p ^ b := hp1.trans (pow_ge_self hp.one_lt.le hb)
    have h11a : 11 ≤ 11 ^ a := pow_ge_self (by decide : 1 ≤ 11) ha
    exact le_trans (Nat.mul_le_mul h11a hp13) (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 : 3 ^ e = 9 * 3 ^ (e - 2) := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le he]
  have hbase : 3 ^ e * 11 ^ a * p ^ b = 9 * u := by rw [h3]; unfold u; ring
  have hfull : 3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 9 * (u * r ^ c * x ^ i * y ^ j * z ^ k) := by
    rw [hbase]; ring
  have hsize : size e p a b < NB := by
    change 9 * u * 17 ^ 4 < NB
    refine lt_of_le_of_lt ?_ hn
    rw [hbase, show (17 : ℕ) ^ 4 = 17 * 17 * 17 * 17 by decide, ← mul_assoc (9 * u), ← mul_assoc (9 * u), ← mul_assoc (9 * u)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
      (h17.trans (pow_ge_self hr.one_lt.le hc))) (le_trans (by omega) (pow_ge_self hx.one_lt.le hi)))
      (le_trans (by omega) (pow_ge_self hy.one_lt.le hj))) (le_trans (by omega) (pow_ge_self hz.one_lt.le hk))
  have hse := seeds hch ha hb hsize
  have h11 : Nat.Prime 11 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hs : ∑ d ∈ (9 * u).divisors, d = sigmaPE 3 e * sigmaPE 11 a * sigmaPE p b := by
    rw [← hbase, sig_mul_pow hp (no_prod hp (not_dvd_pow hp hp3 (by omega)) (not_dvd_pow hp h11 (by omega))),
      sig_mul_pow h11 (not_dvd_pow h11 hp3 (by decide)), sum_divisors_prime_pow_eq_sigmaPE hp3]
  have h99 : 99 ∣ 9 * u := by
    have d : 11 ∣ 11 ^ a := dvd_pow_self _ (by omega)
    exact Nat.mul_dvd_mul (dvd_refl 9) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d _) _)
  have nd (q : ℕ) (hq : q.Prime) (hq1 : r ≤ q) : ¬ q ∣ 9 * u := by
    rw [← hbase]
    exact no_prod hq (no_prod hq (not_dvd_pow hq hp3 (by omega)) (not_dvd_pow hq h11 (by omega)))
      (not_dvd_pow hq hp (by omega))
  have hroot := root_cases hch ha hb hc
  rw [hbase, mul_assoc] at hroot
  rw [hfull] at hn hW hdef
  exact core_gen hu hs hroot.1 hroot.2 h99 nd hse.1 hse.2 hr hx hy hz h17 hrx hxy hyz hc hi hj hk hn hW hdef

private lemma close_all (hi3 : Closes [(3,4,false),(11,1,false)] 13 5 (10^21))
    (seeds : AllSeeds) : Closes [(3,2,false),(11,1,false)] 13 5 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpw
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p11', a⟩, xs2, h11, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, he, _⟩
  rcases h11 with ⟨_, rfl, ha, _⟩
  intro n hn hW hdef
  change 2 ≤ e at he
  change 1 ≤ a at ha
  by_cases hh : 4 ≤ e
  · exact hi3 [(3,e),(11,a)] ys
      ⟨.cons ⟨(by decide : Nat.Prime 3),rfl,hh,by simp⟩
        (.cons ⟨(by decide : Nat.Prime 11),rfl,ha,by simp⟩ .nil), hys, hlen⟩ hpw hn hW hdef
  rcases ys with _ | ⟨⟨p,b⟩, _ | ⟨⟨r,c⟩, _ | ⟨⟨x,i⟩, _ | ⟨⟨y,j⟩, _ | ⟨⟨z,k⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1, _, hp, _, hb, hpr, _, hr, _, hc, hrx, _, hx, _, hi, hxy, _, hy, _, hj, hyz, _, hz, _, hk, _⟩
  have hn_eq : n = 3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact lower_case seeds hp hr hx hy hz hp1 hpr hrx hxy hyz he (by omega) ha hb hc hi hj hk hn hW hdef

/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 5832795372261 102449619464640 21 NB :=
  (chkN_sound [] sk_nil 2 5832795372261 102449619464640 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 2851563 49512960 25 NB :=
  (chkN_sound [] sk_nil 2 2851563 49512960 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 65585949 1140861120 25 NB :=
  (chkN_sound [] sk_nil 2 65585949 1140861120 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 34694967021 603565045440 25 NB :=
  (chkN_sound [] sk_nil 2 34694967021 603565045440 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 2 18353637554109 319285958550720 25 NB :=
  (chkN_sound [] sk_nil 2 18353637554109 319285958550720 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near5 : Good 2 422133663744507 7343577048729600 25 NB :=
  (chkN_sound [] sk_nil 2 422133663744507 7343577048729600 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near6 : Good 2 9709074266123661 168902272122843840 25 NB :=
  (chkN_sound [] sk_nil 2 9709074266123661 168902272122843840 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near7 : Good 2 3595449 61891200 31 NB :=
  (chkN_sound [] sk_nil 2 3595449 61891200 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near8 : Good 2 3023772609 52112390400 31 NB :=
  (chkN_sound [] sk_nil 2 3023772609 52112390400 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near9 : Good 2 87689405661 1511261384640 31 NB :=
  (chkN_sound [] sk_nil 2 87689405661 1511261384640 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near10 : Good 2 73746790160901 1270970886373440 31 NB :=
  (chkN_sound [] sk_nil 2 73746790160901 1270970886373440 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near11 : Good 2 2138656914666129 36858155706892800 31 NB :=
  (chkN_sound [] sk_nil 2 2138656914666129 36858155706892800 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near12 : Good 3 123981 2063040 19 NB :=
  (good_split (chkN_sound [(2, 5832795372261, 102449619464640, 21), (2, 2851563, 49512960, 25), (2, 65585949, 1140861120, 25), (2, 34694967021, 603565045440, 25), (2, 18353637554109, 319285958550720, 25), (2, 422133663744507, 7343577048729600, 25), (2, 9709074266123661, 168902272122843840, 25), (2, 3595449, 61891200, 31), (2, 3023772609, 52112390400, 31), (2, 87689405661, 1511261384640, 31), (2, 73746790160901, 1270970886373440, 31), (2, 2138656914666129, 36858155706892800, 31)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 (sk_cons near11 sk_nil)))))))))))) 3 123981 2063040 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 123981 2063040 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near13 : Good 2 18954339261 329775754560 25 NB :=
  (chkN_sound [] sk_nil 2 18954339261 329775754560 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 2 10026845469069 174465686310720 25 NB :=
  (chkN_sound [] sk_nil 2 10026845469069 174465686310720 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near15 : Good 2 5304201253137501 92292362370519360 25 NB :=
  (chkN_sound [] sk_nil 2 5304201253137501 92292362370519360 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near16 : Good 2 1039084761 17890185600 31 NB :=
  (chkN_sound [] sk_nil 2 1039084761 17890185600 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near17 : Good 2 873870284001 15063536275200 31 NB :=
  (chkN_sound [] sk_nil 2 873870284001 15063536275200 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near18 : Good 2 25342238236029 436843148320320 31 NB :=
  (chkN_sound [] sk_nil 2 25342238236029 436843148320320 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near19 : Good 2 21312822356500389 367385105627574720 31 NB :=
  (chkN_sound [] sk_nil 2 21312822356500389 367385105627574720 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 2 1110745779 19082864640 33 NB :=
  (chkN_sound [] sk_nil 2 1110745779 19082864640 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near21 : Good 2 34433119149 592165143360 33 NB :=
  (chkN_sound [] sk_nil 2 34433119149 592165143360 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near22 : Good 2 1025797052567859 17641783950981120 33 NB :=
  (chkN_sound [] sk_nil 2 1025797052567859 17641783950981120 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near23 : Good 2 31799708629603629 546895303076754240 33 NB :=
  (chkN_sound [] sk_nil 2 31799708629603629 546895303076754240 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near24 : Good 3 35830509 596339520 19 NB :=
  (good_split (chkN_sound [(2, 18954339261, 329775754560, 25), (2, 10026845469069, 174465686310720, 25), (2, 5304201253137501, 92292362370519360, 25), (2, 1039084761, 17890185600, 31), (2, 873870284001, 15063536275200, 31), (2, 25342238236029, 436843148320320, 31), (2, 21312822356500389, 367385105627574720, 31), (2, 1110745779, 19082864640, 33), (2, 34433119149, 592165143360, 33), (2, 1025797052567859, 17641783950981120, 33), (2, 31799708629603629, 546895303076754240, 33)] (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 sk_nil))))))))))) 3 35830509 596339520 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 35830509 596339520 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near25 : Good 2 321005530131 5514951751680 33 NB :=
  (chkN_sound [] sk_nil 2 321005530131 5514951751680 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near26 : Good 3 10355017101 172342242240 19 NB :=
  (chkN_sound [(2, 321005530131, 5514951751680, 33)] (sk_cons near25 sk_nil) 3 10355017101 172342242240 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near27 : Good 3 8151 134400 21 NB :=
  (chkN_sound [] sk_nil 3 8151 134400 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near28 : Good 3 2942511 48652800 21 NB :=
  (chkN_sound [] sk_nil 3 2942511 48652800 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near29 : Good 3 55907709 924409920 21 NB :=
  (chkN_sound [] sk_nil 3 55907709 924409920 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near30 : Good 3 20182682949 333712115520 21 NB :=
  (chkN_sound [] sk_nil 3 20182682949 333712115520 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near31 : Good 3 383470976031 6340530201600 21 NB :=
  (chkN_sound [] sk_nil 3 383470976031 6340530201600 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near32 : Good 3 120051789 1966009920 25 NB :=
  (chkN_sound [] sk_nil 3 120051789 1966009920 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 4 429 6720 17 NB :=
  (chkN_sound [(3, 123981, 2063040, 19), (3, 35830509, 596339520, 19), (3, 10355017101, 172342242240, 19), (3, 8151, 134400, 21), (3, 2942511, 48652800, 21), (3, 55907709, 924409920, 21), (3, 20182682949, 333712115520, 21), (3, 383470976031, 6340530201600, 21), (3, 120051789, 1966009920, 25)] (sk_cons near12 (sk_cons near24 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 sk_nil))))))))) 4 429 6720 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near34 : Good 2 59634861 1024741440 39 NB :=
  (chkN_sound [] sk_nil 2 59634861 1024741440 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near35 : Good 3 1611753 26966880 19 NB :=
  (chkN_sound [(2, 59634861, 1024741440, 39)] (sk_cons near34 sk_nil) 3 1611753 26966880 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 3 465796617 7795009440 19 NB :=
  (chkN_sound [] sk_nil 3 465796617 7795009440 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near37 : Good 3 726800217 12083358240 21 NB :=
  (chkN_sound [] sk_nil 3 726800217 12083358240 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near38 : Good 3 262374878337 4362094081440 21 NB :=
  (chkN_sound [] sk_nil 3 262374878337 4362094081440 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near39 : Good 3 4985122688403 82879787635200 21 NB :=
  (chkN_sound [] sk_nil 3 4985122688403 82879787635200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near40 : Good 3 2950233 48575520 25 NB :=
  (chkN_sound [] sk_nil 3 2950233 48575520 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near41 : Good 3 1560673257 25698558240 25 NB :=
  (chkN_sound [] sk_nil 3 1560673257 25698558240 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near42 : Good 3 436740364912137 7191511353764640 25 NB :=
  (chkN_sound [] sk_nil 3 436740364912137 7191511353764640 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near43 : Good 4 5577 87840 17 NB :=
  (chkN_sound [(3, 1611753, 26966880, 19), (3, 465796617, 7795009440, 19), (3, 726800217, 12083358240, 21), (3, 262374878337, 4362094081440, 21), (3, 4985122688403, 82879787635200, 21), (3, 2950233, 48575520, 25), (3, 1560673257, 25698558240, 25), (3, 436740364912137, 7191511353764640, 25)] (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 sk_nil)))))))) 4 5577 87840 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near44 : Good 3 1377519 22848000 21 NB :=
  (chkN_sound [] sk_nil 3 1377519 22848000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near45 : Good 3 497284359 8270976000 21 NB :=
  (chkN_sound [] sk_nil 3 497284359 8270976000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near46 : Good 3 64806594949239 1077890134272000 21 NB :=
  (chkN_sound [] sk_nil 3 64806594949239 1077890134272000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near47 : Good 3 38353029 631747200 25 NB :=
  (chkN_sound [] sk_nil 3 38353029 631747200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near48 : Good 3 20288752341 334221686400 25 NB :=
  (chkN_sound [] sk_nil 3 20288752341 334221686400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near49 : Good 3 10732749988389 176803299523200 25 NB :=
  (chkN_sound [] sk_nil 3 10732749988389 176803299523200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near50 : Good 3 5677624743857781 93528945475190400 25 NB :=
  (chkN_sound [] sk_nil 3 5677624743857781 93528945475190400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near51 : Good 4 72501 1142400 17 NB :=
  (good_split (chkN_sound [(3, 1377519, 22848000, 21), (3, 497284359, 8270976000, 21), (3, 64806594949239, 1077890134272000, 21), (3, 38353029, 631747200, 25), (3, 20288752341, 334221686400, 25), (3, 10732749988389, 176803299523200, 25), (3, 5677624743857781, 93528945475190400, 25)] (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 sk_nil))))))) 4 72501 1142400 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 72501 1142400 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near52 : Good 2 144092329953 2521384565280 25 NB :=
  (chkN_sound [] sk_nil 2 144092329953 2521384565280 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near53 : Good 2 3314123588919 57996404467200 25 NB :=
  (chkN_sound [] sk_nil 2 3314123588919 57996404467200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near54 : Good 2 76224842545137 1333921862211360 25 NB :=
  (chkN_sound [] sk_nil 2 76224842545137 1333921862211360 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near55 : Good 2 7899201453 136783972800 31 NB :=
  (chkN_sound [] sk_nil 2 7899201453 136783972800 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near56 : Good 2 6643228421973 115172105097600 31 NB :=
  (chkN_sound [] sk_nil 2 6643228421973 115172105097600 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near57 : Good 2 192653624237217 3339995607296160 31 NB :=
  (chkN_sound [] sk_nil 2 192653624237217 3339995607296160 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near58 : Good 2 8443973967 145902904320 33 NB :=
  (chkN_sound [] sk_nil 2 8443973967 145902904320 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near59 : Good 2 261763192977 4527549499680 33 NB :=
  (chkN_sound [] sk_nil 2 261763192977 4527549499680 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near60 : Good 2 10078291509 173259698880 39 NB :=
  (chkN_sound [] sk_nil 2 10078291509 173259698880 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near61 : Good 2 372896785833 6415168324320 39 NB :=
  (chkN_sound [] sk_nil 2 372896785833 6415168324320 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near62 : Good 2 13797181075821 237365787465600 39 NB :=
  (chkN_sound [] sk_nil 2 13797181075821 237365787465600 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near63 : Good 3 272386257 4559465760 19 NB :=
  (good_split (chkN_sound [(2, 144092329953, 2521384565280, 25), (2, 3314123588919, 57996404467200, 25), (2, 76224842545137, 1333921862211360, 25), (2, 7899201453, 136783972800, 31), (2, 6643228421973, 115172105097600, 31), (2, 192653624237217, 3339995607296160, 31), (2, 8443973967, 145902904320, 33), (2, 261763192977, 4527549499680, 33), (2, 10078291509, 173259698880, 39), (2, 372896785833, 6415168324320, 39), (2, 13797181075821, 237365787465600, 39)] (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 sk_nil))))))))))) 3 272386257 4559465760 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 272386257 4559465760 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near64 : Good 3 78719628273 1317952934880 19 NB :=
  (good_split (chkN_sound [] sk_nil 3 78719628273 1317952934880 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 78719628273 1317952934880 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near65 : Good 3 17907747 297033600 21 NB :=
  (chkN_sound [] sk_nil 3 17907747 297033600 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near66 : Good 3 6464696667 107526163200 21 NB :=
  (chkN_sound [] sk_nil 3 6464696667 107526163200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near67 : Good 3 2333755496787 38817241948800 21 NB :=
  (chkN_sound [] sk_nil 3 2333755496787 38817241948800 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near68 : Good 3 44341354438953 737527611878880 21 NB :=
  (chkN_sound [] sk_nil 3 44341354438953 737527611878880 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 3 842485734340107 14013024640550400 21 NB :=
  (chkN_sound [] sk_nil 3 842485734340107 14013024640550400 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 3 21677799 356440320 25 NB :=
  (chkN_sound [] sk_nil 3 21677799 356440320 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near71 : Good 3 498589377 8212979040 25 NB :=
  (chkN_sound [] sk_nil 3 498589377 8212979040 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near72 : Good 3 11467555671 188913369600 25 NB :=
  (chkN_sound [] sk_nil 3 11467555671 188913369600 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near73 : Good 3 263753780433 4345022352480 25 NB :=
  (chkN_sound [] sk_nil 3 263753780433 4345022352480 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near74 : Good 3 139525749849057 2298517180902240 25 NB :=
  (chkN_sound [] sk_nil 3 139525749849057 2298517180902240 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near75 : Good 3 3209092246528311 52865895175603200 25 NB :=
  (chkN_sound [] sk_nil 3 3209092246528311 52865895175603200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near76 : Good 4 942513 14851680 17 NB :=
  (good_split (chkN_sound [(3, 272386257, 4559465760, 19), (3, 78719628273, 1317952934880, 19), (3, 17907747, 297033600, 21), (3, 6464696667, 107526163200, 21), (3, 2333755496787, 38817241948800, 21), (3, 44341354438953, 737527611878880, 21), (3, 842485734340107, 14013024640550400, 21), (3, 21677799, 356440320, 25), (3, 498589377, 8212979040, 25), (3, 11467555671, 188913369600, 25), (3, 263753780433, 4345022352480, 25), (3, 139525749849057, 2298517180902240, 25), (3, 3209092246528311, 52865895175603200, 25)] (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 sk_nil))))))))))))) 4 942513 14851680 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 942513 14851680 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near77 : Good 3 3541021341 59273202240 19 NB :=
  (chkN_sound [] sk_nil 3 3541021341 59273202240 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near78 : Good 4 12252669 193072320 17 NB :=
  (chkN_sound [(3, 3541021341, 59273202240, 19)] (sk_cons near77 sk_nil) 4 12252669 193072320 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near79 : Good 2 1427031600423 24657656847360 33 NB :=
  (chkN_sound [] sk_nil 2 1427031600423 24657656847360 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near80 : Good 2 1703231265021 29280967506240 39 NB :=
  (chkN_sound [] sk_nil 2 1703231265021 29280967506240 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 3 46033277433 770551776480 19 NB :=
  (chkN_sound [(2, 1427031600423, 24657656847360, 33), (2, 1703231265021, 29280967506240, 39)] (sk_cons near79 (sk_cons near80 sk_nil)) 3 46033277433 770551776480 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near82 : Good 3 57501775617 956287383840 21 NB :=
  (chkN_sound [] sk_nil 3 57501775617 956287383840 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near83 : Good 3 1092533736723 18171970233600 21 NB :=
  (chkN_sound [] sk_nil 3 1092533736723 18171970233600 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near84 : Good 3 20758140997737 345269944379040 21 NB :=
  (chkN_sound [] sk_nil 3 20758140997737 345269944379040 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near85 : Good 3 84261604713 1387997173920 25 NB :=
  (chkN_sound [] sk_nil 3 84261604713 1387997173920 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near86 : Good 3 44574388893177 734310743579040 25 NB :=
  (chkN_sound [] sk_nil 3 44574388893177 734310743579040 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near87 : Good 4 159284697 2509940640 17 NB :=
  (chkN_sound [(3, 46033277433, 770551776480, 19), (3, 57501775617, 956287383840, 21), (3, 1092533736723, 18171970233600, 21), (3, 20758140997737, 345269944379040, 21), (3, 84261604713, 1387997173920, 25), (3, 44574388893177, 734310743579040, 25)] (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 sk_nil)))))) 4 159284697 2509940640 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near88 : Good 4 2070701061 32629228800 17 NB :=
  (chkN_sound [] sk_nil 4 2070701061 32629228800 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near89 : Good 4 4549330231017 71686415761440 17 NB :=
  (chkN_sound [] sk_nil 4 4549330231017 71686415761440 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near90 : Good 4 59141293003221 931923404899200 17 NB :=
  (chkN_sound [] sk_nil 4 59141293003221 931923404899200 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near91 : Good 4 768836809041873 12115004263690080 17 NB :=
  (chkN_sound [] sk_nil 4 768836809041873 12115004263690080 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near92 : Good 3 80223 1340640 19 NB :=
  (chkN_sound [] sk_nil 3 80223 1340640 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near93 : Good 2 721445439 12644544080 25 NB :=
  (chkN_sound [] sk_nil 2 721445439 12644544080 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near94 : Good 2 16593245097 290847379200 25 NB :=
  (chkN_sound [] sk_nil 2 16593245097 290847379200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near95 : Good 2 381644637231 6689512586960 25 NB :=
  (chkN_sound [] sk_nil 2 381644637231 6689512586960 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near96 : Good 2 4643470301189577 81391312290086400 25 NB :=
  (chkN_sound [] sk_nil 2 4643470301189577 81391312290086400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near97 : Good 2 39549939 685960800 31 NB :=
  (chkN_sound [] sk_nil 2 39549939 685960800 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near98 : Good 2 33261498699 577578993600 31 NB :=
  (chkN_sound [] sk_nil 2 33261498699 577578993600 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near99 : Good 2 964583462271 16749813679760 31 NB :=
  (chkN_sound [] sk_nil 2 964583462271 16749813679760 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near100 : Good 2 811214691769911 14086593990638960 31 NB :=
  (chkN_sound [] sk_nil 2 811214691769911 14086593990638960 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near101 : Good 2 23525226061327419 408511225751395200 31 NB :=
  (chkN_sound [] sk_nil 2 23525226061327419 408511225751395200 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near102 : Good 2 42277521 731691520 33 NB :=
  (chkN_sound [] sk_nil 2 42277521 731691520 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near103 : Good 2 1310603151 22705302480 33 NB :=
  (chkN_sound [] sk_nil 2 1310603151 22705302480 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near104 : Good 2 39044178471441 676436371484160 33 NB :=
  (chkN_sound [] sk_nil 2 39044178471441 676436371484160 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near105 : Good 2 1210369532614671 20969527538874320 33 NB :=
  (chkN_sound [] sk_nil 2 1210369532614671 20969527538874320 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near106 : Good 3 1363791 22865360 19 NB :=
  (good_split (chkN_sound [(2, 721445439, 12644544080, 25), (2, 16593245097, 290847379200, 25), (2, 381644637231, 6689512586960, 25), (2, 4643470301189577, 81391312290086400, 25), (2, 39549939, 685960800, 31), (2, 33261498699, 577578993600, 31), (2, 964583462271, 16749813679760, 31), (2, 811214691769911, 14086593990638960, 31), (2, 23525226061327419, 408511225751395200, 31), (2, 42277521, 731691520, 33), (2, 1310603151, 22705302480, 33), (2, 39044178471441, 676436371484160, 33), (2, 1210369532614671, 20969527538874320, 33)] (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 sk_nil))))))))))))) 3 1363791 22865360 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1363791 22865360 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near107 : Good 2 110295300159759 1933661356610480 25 NB :=
  (chkN_sound [] sk_nil 2 110295300159759 1933661356610480 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near108 : Good 2 11429932371 198282890400 31 NB :=
  (chkN_sound [] sk_nil 2 11429932371 198282890400 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near109 : Good 2 9612573124011 166954193716800 31 NB :=
  (chkN_sound [] sk_nil 2 9612573124011 166954193716800 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near110 : Good 2 278764620596319 4841678227216880 31 NB :=
  (chkN_sound [] sk_nil 2 278764620596319 4841678227216880 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near111 : Good 2 12218203569 211501749760 33 NB :=
  (chkN_sound [] sk_nil 2 12218203569 211501749760 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near112 : Good 2 378764310639 6563163672240 33 NB :=
  (chkN_sound [] sk_nil 2 378764310639 6563163672240 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near113 : Good 2 11283767578246449 195529772123374080 33 NB :=
  (chkN_sound [] sk_nil 2 11283767578246449 195529772123374080 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near114 : Good 2 14583017163 251158327840 39 NB :=
  (chkN_sound [] sk_nil 2 14583017163 251158327840 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 2 539571635031 9299467559760 39 NB :=
  (chkN_sound [] sk_nil 2 539571635031 9299467559760 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 2 19964150496147 344086909140800 39 NB :=
  (chkN_sound [] sk_nil 2 19964150496147 344086909140800 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near117 : Good 3 394135599 6609429680 19 NB :=
  (good_split (chkN_sound [(2, 110295300159759, 1933661356610480, 25), (2, 11429932371, 198282890400, 31), (2, 9612573124011, 166954193716800, 31), (2, 278764620596319, 4841678227216880, 31), (2, 12218203569, 211501749760, 33), (2, 378764310639, 6563163672240, 33), (2, 11283767578246449, 195529772123374080, 33), (2, 14583017163, 251158327840, 39), (2, 539571635031, 9299467559760, 39), (2, 19964150496147, 344086909140800, 39)] (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 sk_nil)))))))))) 3 394135599 6609429680 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 394135599 6609429680 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 2 4214491960107 72584807690080 39 NB :=
  (chkN_sound [] sk_nil 2 4214491960107 72584807690080 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near119 : Good 2 155936202523959 2687548011051120 39 NB :=
  (chkN_sound [] sk_nil 2 155936202523959 2687548011051120 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near120 : Good 2 4670112712551 80225313762720 43 NB :=
  (chkN_sound [] sk_nil 2 4670112712551 80225313762720 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near121 : Good 2 191474621214591 3291147990789680 43 NB :=
  (chkN_sound [] sk_nil 2 191474621214591 3291147990789680 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near122 : Good 2 7850459469798231 134938977748895040 43 NB :=
  (chkN_sound [] sk_nil 2 7850459469798231 134938977748895040 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near123 : Good 3 113905188111 1910126518160 19 NB :=
  (chkN_sound [(2, 4214491960107, 72584807690080, 39), (2, 155936202523959, 2687548011051120, 39), (2, 4670112712551, 80225313762720, 43), (2, 191474621214591, 3291147990789680, 43), (2, 7850459469798231, 134938977748895040, 43)] (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 sk_nil))))) 3 113905188111 1910126518160 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near124 : Good 3 89661 1489600 21 NB :=
  (chkN_sound [] sk_nil 3 89661 1489600 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 3 32367621 539235200 21 NB :=
  (chkN_sound [] sk_nil 3 32367621 539235200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near126 : Good 3 614984799 10245543280 21 NB :=
  (chkN_sound [] sk_nil 3 614984799 10245543280 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 3 222009512439 3698642613680 21 NB :=
  (chkN_sound [] sk_nil 3 222009512439 3698642613680 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near128 : Good 3 4218180736341 70274209734400 21 NB :=
  (chkN_sound [] sk_nil 3 4218180736341 70274209734400 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near129 : Good 3 108537 1787520 25 NB :=
  (chkN_sound [] sk_nil 3 108537 1787520 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near130 : Good 3 2496351 41187440 25 NB :=
  (chkN_sound [] sk_nil 3 2496351 41187440 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near131 : Good 3 57416073 947385600 25 NB :=
  (chkN_sound [] sk_nil 3 57416073 947385600 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near132 : Good 3 1320569679 21789943280 25 NB :=
  (chkN_sound [] sk_nil 3 1320569679 21789943280 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near133 : Good 3 698581360191 11526881782640 25 NB :=
  (chkN_sound [] sk_nil 3 698581360191 11526881782640 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near134 : Good 3 16067371284393 265118281075200 25 NB :=
  (chkN_sound [] sk_nil 3 16067371284393 265118281075200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 3 369549539541039 6097720464804080 25 NB :=
  (chkN_sound [] sk_nil 3 369549539541039 6097720464804080 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near136 : Good 4 4719 74480 17 NB :=
  (good_split (chkN_sound [(3, 80223, 1340640, 19), (3, 1363791, 22865360, 19), (3, 394135599, 6609429680, 19), (3, 113905188111, 1910126518160, 19), (3, 89661, 1489600, 21), (3, 32367621, 539235200, 21), (3, 614984799, 10245543280, 21), (3, 222009512439, 3698642613680, 21), (3, 4218180736341, 70274209734400, 21), (3, 108537, 1787520, 25), (3, 2496351, 41187440, 25), (3, 57416073, 947385600, 25), (3, 1320569679, 21789943280, 25), (3, 698581360191, 11526881782640, 25), (3, 16067371284393, 265118281075200, 25), (3, 369549539541039, 6097720464804080, 25)] (sk_cons near92 (sk_cons near106 (sk_cons near117 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 sk_nil)))))))))))))))) 4 4719 74480 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4719 74480 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near137 : Good 2 549607773 9564253440 33 NB :=
  (chkN_sound [] sk_nil 2 549607773 9564253440 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near138 : Good 2 507574320128733 8841989712971520 33 NB :=
  (chkN_sound [] sk_nil 2 507574320128733 8841989712971520 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near139 : Good 2 15734803923990723 274101681401000040 33 NB :=
  (chkN_sound [] sk_nil 2 15734803923990723 274101681401000040 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near140 : Good 2 655983471 11357550960 39 NB :=
  (chkN_sound [] sk_nil 2 655983471 11357550960 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near141 : Good 2 24271388427 420528268440 39 NB :=
  (chkN_sound [] sk_nil 2 24271388427 420528268440 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near142 : Good 2 898041371799 15559844815200 39 NB :=
  (chkN_sound [] sk_nil 2 898041371799 15559844815200 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near143 : Good 2 1229418637992831 21301438909559760 39 NB :=
  (chkN_sound [] sk_nil 2 1229418637992831 21301438909559760 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near144 : Good 2 45488489605734747 788153239952594040 39 NB :=
  (chkN_sound [] sk_nil 2 45488489605734747 788153239952594040 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 2 726900603 12553082640 43 NB :=
  (chkN_sound [] sk_nil 2 726900603 12553082640 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 2 29802924723 514975271160 43 NB :=
  (chkN_sound [] sk_nil 2 29802924723 514975271160 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near147 : Good 2 1221919913643 21114285000480 43 NB :=
  (chkN_sound [] sk_nil 2 1221919913643 21114285000480 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near148 : Good 2 50098716459363 865685983902600 43 NB :=
  (chkN_sound [] sk_nil 2 50098716459363 865685983902600 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near149 : Good 3 17729283 298882920 19 NB :=
  (good_split (chkN_sound [(2, 549607773, 9564253440, 33), (2, 507574320128733, 8841989712971520, 33), (2, 15734803923990723, 274101681401000040, 33), (2, 655983471, 11357550960, 39), (2, 24271388427, 420528268440, 39), (2, 898041371799, 15559844815200, 39), (2, 1229418637992831, 21301438909559760, 39), (2, 45488489605734747, 788153239952594040, 39), (2, 726900603, 12553082640, 43), (2, 29802924723, 514975271160, 43), (2, 1221919913643, 21114285000480, 43), (2, 50098716459363, 865685983902600, 43)] (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 sk_nil)))))))))))) 3 17729283 298882920 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17729283 298882920 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 3 5123762787 86394687960 19 NB :=
  (chkN_sound [] sk_nil 3 5123762787 86394687960 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near151 : Good 3 32452563 538378680 25 NB :=
  (chkN_sound [] sk_nil 3 32452563 538378680 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near152 : Good 3 9081557682483 150672811873080 25 NB :=
  (chkN_sound [] sk_nil 3 9081557682483 150672811873080 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near153 : Good 4 61347 973560 17 NB :=
  (good_split (chkN_sound [(3, 17729283, 298882920, 19), (3, 5123762787, 86394687960, 19), (3, 32452563, 538378680, 25), (3, 9081557682483, 150672811873080, 25)] (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 sk_nil)))) 4 61347 973560 17 29 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 61347 973560 29 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near154 : Good 3 18342753 303878400 25 NB :=
  (chkN_sound [] sk_nil 3 18342753 303878400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 3 421883319 7001864800 25 NB :=
  (chkN_sound [] sk_nil 3 421883319 7001864800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near156 : Good 3 9703316337 161055552000 25 NB :=
  (chkN_sound [] sk_nil 3 9703316337 161055552000 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near157 : Good 3 223176275751 3704290357600 25 NB :=
  (chkN_sound [] sk_nil 3 223176275751 3704290357600 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near158 : Good 3 118060249872279 1959569903048800 25 NB :=
  (chkN_sound [] sk_nil 3 118060249872279 1959569903048800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near159 : Good 3 2715385747062417 45070107782784000 25 NB :=
  (chkN_sound [] sk_nil 3 2715385747062417 45070107782784000 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near160 : Good 3 564064377591 9275141125600 31 NB :=
  (chkN_sound [] sk_nil 3 564064377591 9275141125600 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near161 : Good 4 797511 12661600 17 NB :=
  (good_split (chkN_sound [(3, 18342753, 303878400, 25), (3, 421883319, 7001864800, 25), (3, 9703316337, 161055552000, 25), (3, 223176275751, 3704290357600, 25), (3, 118060249872279, 1959569903048800, 25), (3, 2715385747062417, 45070107782784000, 25), (3, 564064377591, 9275141125600, 31)] (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 sk_nil))))))) 4 797511 12661600 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 797511 12661600 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near162 : Good 2 838473267996507 14784300639509240 25 NB :=
  (chkN_sound [] sk_nil 2 838473267996507 14784300639509240 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near163 : Good 2 86891215983 1516022365200 31 NB :=
  (chkN_sound [] sk_nil 2 86891215983 1516022365200 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near164 : Good 2 73075512641703 1276490831498400 31 NB :=
  (chkN_sound [] sk_nil 2 73075512641703 1276490831498400 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near165 : Good 2 2119189866609387 37018284647532440 31 NB :=
  (chkN_sound [] sk_nil 2 2119189866609387 37018284647532440 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near166 : Good 2 92883713637 1617090522880 33 NB :=
  (chkN_sound [] sk_nil 2 92883713637 1617090522880 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near167 : Good 2 2879395122747 50180340288120 33 NB :=
  (chkN_sound [] sk_nil 2 2879395122747 50180340288120 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near168 : Good 2 110861206599 1920294995920 39 NB :=
  (chkN_sound [] sk_nil 2 110861206599 1920294995920 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near169 : Good 2 4101864644163 71101448927880 39 NB :=
  (chkN_sound [] sk_nil 2 4101864644163 71101448927880 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near170 : Good 2 151768991834031 2630804144410400 39 NB :=
  (chkN_sound [] sk_nil 2 151768991834031 2630804144410400 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 2 122846201907 2122431311280 43 NB :=
  (chkN_sound [] sk_nil 2 122846201907 2122431311280 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 2 5036694278187 87070217841320 43 NB :=
  (chkN_sound [] sk_nil 2 5036694278187 87070217841320 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near173 : Good 2 206504465405667 3569929465572960 43 NB :=
  (chkN_sound [] sk_nil 2 206504465405667 3569929465572960 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near174 : Good 3 2996248827 50534078840 19 NB :=
  (good_split (chkN_sound [(2, 838473267996507, 14784300639509240, 25), (2, 86891215983, 1516022365200, 31), (2, 73075512641703, 1276490831498400, 31), (2, 2119189866609387, 37018284647532440, 31), (2, 92883713637, 1617090522880, 33), (2, 2879395122747, 50180340288120, 33), (2, 110861206599, 1920294995920, 39), (2, 4101864644163, 71101448927880, 39), (2, 151768991834031, 2630804144410400, 39), (2, 122846201907, 2122431311280, 43), (2, 5036694278187, 87070217841320, 43), (2, 206504465405667, 3569929465572960, 43)] (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 sk_nil)))))))))))) 3 2996248827 50534078840 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2996248827 50534078840 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near175 : Good 2 43861238640034959 760456646837535200 39 NB :=
  (chkN_sound [] sk_nil 2 43861238640034959 760456646837535200 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near176 : Good 2 35502552351123 613507091186640 43 NB :=
  (chkN_sound [] sk_nil 2 35502552351123 613507091186640 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near177 : Good 2 59679790502237763 1031918927375928480 43 NB :=
  (chkN_sound [] sk_nil 2 59679790502237763 1031918927375928480 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near178 : Good 3 865915911003 14607311694920 19 NB :=
  (good_split (chkN_sound [(2, 43861238640034959, 760456646837535200, 39), (2, 35502552351123, 613507091186640, 43), (2, 59679790502237763, 1031918927375928480, 43)] (sk_cons near175 (sk_cons near176 (sk_cons near177 sk_nil))) 3 865915911003 14607311694920 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 865915911003 14607311694920 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near179 : Good 3 250249698279867 4221516042742040 19 NB :=
  (chkN_sound [] sk_nil 3 250249698279867 4221516042742040 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near180 : Good 3 196985217 3292122400 21 NB :=
  (chkN_sound [] sk_nil 3 196985217 3292122400 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 3 1351121603403 22643382473320 21 NB :=
  (chkN_sound [] sk_nil 3 1351121603403 22643382473320 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near182 : Good 3 238455789 3950546880 25 NB :=
  (chkN_sound [] sk_nil 3 238455789 3950546880 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near183 : Good 3 5484483147 91027184360 25 NB :=
  (chkN_sound [] sk_nil 3 5484483147 91027184360 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near184 : Good 3 126143112381 2093789846400 25 NB :=
  (chkN_sound [] sk_nil 3 126143112381 2093789846400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near185 : Good 3 2901291584763 48157331073320 25 NB :=
  (chkN_sound [] sk_nil 3 2901291584763 48157331073320 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near186 : Good 4 10367643 164606120 17 NB :=
  (chkN_sound [(3, 2996248827, 50534078840, 19), (3, 865915911003, 14607311694920, 19), (3, 250249698279867, 4221516042742040, 19), (3, 196985217, 3292122400, 21), (3, 1351121603403, 22643382473320, 21), (3, 238455789, 3950546880, 25), (3, 5484483147, 91027184360, 25), (3, 126143112381, 2093789846400, 25), (3, 2901291584763, 48157331073320, 25)] (sk_cons near174 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 sk_nil))))))))) 4 10367643 164606120 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near187 : Good 3 38951234751 656944658160 19 NB :=
  (chkN_sound [] sk_nil 3 38951234751 656944658160 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near188 : Good 4 134779359 2139884880 17 NB :=
  (chkN_sound [(3, 38951234751, 656944658160, 19)] (sk_cons near187 sk_nil) 4 134779359 2139884880 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near189 : Good 2 18735543915231 324530723194160 39 NB :=
  (chkN_sound [] sk_nil 2 18735543915231 324530723194160 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near190 : Good 2 693215124863547 12016177040373240 39 NB :=
  (chkN_sound [] sk_nil 2 693215124863547 12016177040373240 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near191 : Good 2 25648959619951239 444607090775999200 39 NB :=
  (chkN_sound [] sk_nil 2 25648959619951239 444607090775999200 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near192 : Good 3 506366051763 8540282189320 19 NB :=
  (good_split (chkN_sound [(2, 18735543915231, 324530723194160, 39), (2, 693215124863547, 12016177040373240, 39), (2, 25648959619951239, 444607090775999200, 39)] (sk_cons near189 (sk_cons near190 (sk_cons near191 sk_nil))) 3 506366051763 8540282189320 19 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 506366051763 8540282189320 41 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near193 : Good 3 12017871103953 201406003422400 21 NB :=
  (chkN_sound [] sk_nil 3 12017871103953 201406003422400 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near194 : Good 3 228339550975107 3826741883534360 21 NB :=
  (chkN_sound [] sk_nil 3 228339550975107 3826741883534360 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near195 : Good 3 40299028341 667644210240 25 NB :=
  (chkN_sound [] sk_nil 3 40299028341 667644210240 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near196 : Good 3 926877651843 15383635344280 25 NB :=
  (chkN_sound [] sk_nil 3 926877651843 15383635344280 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near197 : Good 3 21318185992389 353851431427200 25 NB :=
  (chkN_sound [] sk_nil 3 21318185992389 353851431427200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near198 : Good 3 490318277824947 8138610741334360 25 NB :=
  (chkN_sound [] sk_nil 3 490318277824947 8138610741334360 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near199 : Good 3 1239249437567427 20378198225559160 31 NB :=
  (chkN_sound [] sk_nil 3 1239249437567427 20378198225559160 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near200 : Good 4 1752131667 27818508760 17 NB :=
  (chkN_sound [(3, 506366051763, 8540282189320, 19), (3, 12017871103953, 201406003422400, 21), (3, 228339550975107, 3826741883534360, 21), (3, 40299028341, 667644210240, 25), (3, 926877651843, 15383635344280, 25), (3, 21318185992389, 353851431427200, 25), (3, 490318277824947, 8138610741334360, 25), (3, 1239249437567427, 20378198225559160, 31)] (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 sk_nil)))))))) 4 1752131667 27818508760 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near201 : Good 4 22777711671 361640619200 17 NB :=
  (chkN_sound [] sk_nil 4 22777711671 361640619200 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near202 : Good 4 296110251723 4701328054920 17 NB :=
  (chkN_sound [] sk_nil 4 296110251723 4701328054920 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near203 : Good 4 50042632541187 794524441355960 17 NB :=
  (chkN_sound [] sk_nil 4 50042632541187 794524441355960 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near204 : Good 4 650554223035431 10328817737632800 17 NB :=
  (chkN_sound [] sk_nil 4 650554223035431 10328817737632800 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near205 : Good 2 345039123 6040581120 25 NB :=
  (chkN_sound [] sk_nil 2 345039123 6040581120 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near206 : Good 2 7935899829 139185056640 25 NB :=
  (chkN_sound [] sk_nil 2 7935899829 139185056640 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near207 : Good 2 4198091009541 73634935543680 25 NB :=
  (chkN_sound [] sk_nil 2 4198091009541 73634935543680 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near208 : Good 2 2220790144047189 38952886943187840 25 NB :=
  (chkN_sound [] sk_nil 2 2220790144047189 38952886943187840 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near209 : Good 2 51078173313085347 895916399945011200 25 NB :=
  (chkN_sound [] sk_nil 2 51078173313085347 895916399945011200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near210 : Good 2 435049329 7550726400 31 NB :=
  (chkN_sound [] sk_nil 2 435049329 7550726400 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near211 : Good 2 365876485689 6357711628800 31 NB :=
  (chkN_sound [] sk_nil 2 365876485689 6357711628800 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near212 : Good 2 10610418084981 184373888926080 31 NB :=
  (chkN_sound [] sk_nil 2 10610418084981 184373888926080 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near213 : Good 2 8923361609469021 155058448137559680 31 NB :=
  (chkN_sound [] sk_nil 2 8923361609469021 155058448137559680 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near214 : Good 2 465052731 8054108160 33 NB :=
  (chkN_sound [] sk_nil 2 465052731 8054108160 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near215 : Good 2 14416634661 249929043840 33 NB :=
  (chkN_sound [] sk_nil 2 14416634661 249929043840 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near216 : Good 2 429485963185851 7445886074081280 33 NB :=
  (chkN_sound [] sk_nil 2 429485963185851 7445886074081280 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near217 : Good 2 13314064858761381 230822468548210560 33 NB :=
  (chkN_sound [] sk_nil 2 13314064858761381 230822468548210560 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near218 : Good 3 15001701 251690880 19 NB :=
  (good_split (chkN_sound [(2, 345039123, 6040581120, 25), (2, 7935899829, 139185056640, 25), (2, 4198091009541, 73634935543680, 25), (2, 2220790144047189, 38952886943187840, 25), (2, 51078173313085347, 895916399945011200, 25), (2, 435049329, 7550726400, 31), (2, 365876485689, 6357711628800, 31), (2, 10610418084981, 184373888926080, 31), (2, 8923361609469021, 155058448137559680, 31), (2, 465052731, 8054108160, 33), (2, 14416634661, 249929043840, 33), (2, 429485963185851, 7445886074081280, 33), (2, 13314064858761381, 230822468548210560, 33)] (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 sk_nil))))))))))))) 3 15001701 251690880 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15001701 251690880 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near219 : Good 2 125729256081 2182602643200 31 NB :=
  (chkN_sound [] sk_nil 2 125729256081 2182602643200 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near220 : Good 2 105738304364121 1837751425574400 31 NB :=
  (chkN_sound [] sk_nil 2 105738304364121 1837751425574400 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near221 : Good 2 3066410826559509 53294864095079040 31 NB :=
  (chkN_sound [] sk_nil 2 3066410826559509 53294864095079040 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near222 : Good 2 134400239259 2328109486080 33 NB :=
  (chkN_sound [] sk_nil 2 134400239259 2328109486080 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near223 : Good 2 4166407417029 72244147489920 33 NB :=
  (chkN_sound [] sk_nil 2 4166407417029 72244147489920 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near224 : Good 2 160413188793 2764630014720 39 NB :=
  (chkN_sound [] sk_nil 2 160413188793 2764630014720 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near225 : Good 2 219605655457617 3787543120166400 39 NB :=
  (chkN_sound [] sk_nil 2 219605655457617 3787543120166400 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near226 : Good 2 298806415805469 5139592704207360 43 NB :=
  (chkN_sound [] sk_nil 2 298806415805469 5139592704207360 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near227 : Good 2 12251063048024229 210723373625923200 43 NB :=
  (chkN_sound [] sk_nil 2 12251063048024229 210723373625923200 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near228 : Good 3 4335491589 72753421440 19 NB :=
  (good_split (chkN_sound [(2, 125729256081, 2182602643200, 31), (2, 105738304364121, 1837751425574400, 31), (2, 3066410826559509, 53294864095079040, 31), (2, 134400239259, 2328109486080, 33), (2, 4166407417029, 72244147489920, 33), (2, 160413188793, 2764630014720, 39), (2, 219605655457617, 3787543120166400, 39), (2, 298806415805469, 5139592704207360, 43), (2, 12251063048024229, 210723373625923200, 43)] (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 sk_nil))))))))) 3 4335491589 72753421440 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4335491589 72753421440 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near229 : Good 3 1252957069221 21025753553280 19 NB :=
  (chkN_sound [] sk_nil 3 1252957069221 21025753553280 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near230 : Good 3 986271 16396800 21 NB :=
  (chkN_sound [] sk_nil 3 986271 16396800 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near231 : Good 3 356043831 5935641600 21 NB :=
  (chkN_sound [] sk_nil 3 356043831 5935641600 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near232 : Good 3 2442104636829 40712878093440 21 NB :=
  (chkN_sound [] sk_nil 3 2442104636829 40712878093440 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near233 : Good 3 46399988099751 773544684595200 21 NB :=
  (chkN_sound [] sk_nil 3 46399988099751 773544684595200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near234 : Good 4 51909 819840 17 NB :=
  (good_split (chkN_sound [(3, 15001701, 251690880, 19), (3, 4335491589, 72753421440, 19), (3, 1252957069221, 21025753553280, 19), (3, 986271, 16396800, 21), (3, 356043831, 5935641600, 21), (3, 2442104636829, 40712878093440, 21), (3, 46399988099751, 773544684595200, 21)] (sk_cons near218 (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 sk_nil))))))) 4 51909 819840 17 23 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 51909 819840 23 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near235 : Good 2 9878455089789 171275284281600 39 NB :=
  (chkN_sound [] sk_nil 2 9878455089789 171275284281600 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near236 : Good 2 327832171953 5668599977280 43 NB :=
  (chkN_sound [] sk_nil 2 327832171953 5668599977280 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near237 : Good 2 551085881052993 9529054740100800 43 NB :=
  (chkN_sound [] sk_nil 2 551085881052993 9529054740100800 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near238 : Good 2 666741794946513 11515519041831360 45 NB :=
  (chkN_sound [] sk_nil 2 666741794946513 11515519041831360 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near239 : Good 3 195022113 3289959360 19 NB :=
  (chkN_sound [(2, 9878455089789, 171275284281600, 39), (2, 327832171953, 5668599977280, 43), (2, 551085881052993, 9529054740100800, 43), (2, 666741794946513, 11515519041831360, 45)] (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 sk_nil)))) 3 195022113 3289959360 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near240 : Good 3 56361390657 950991151680 19 NB :=
  (chkN_sound [] sk_nil 3 56361390657 950991151680 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near241 : Good 3 31747360278777 532175477935680 21 NB :=
  (chkN_sound [] sk_nil 3 31747360278777 532175477935680 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 3 603199845296763 10111334091494400 21 NB :=
  (chkN_sound [] sk_nil 3 603199845296763 10111334091494400 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near243 : Good 3 356978193 5926213440 25 NB :=
  (chkN_sound [] sk_nil 3 356978193 5926213440 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near244 : Good 3 188841464097 3135224105280 25 NB :=
  (chkN_sound [] sk_nil 3 188841464097 3135224105280 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near245 : Good 3 99897134507313 1658533808888640 25 NB :=
  (chkN_sound [] sk_nil 3 99897134507313 1658533808888640 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near246 : Good 4 674817 10716480 17 NB :=
  (chkN_sound [(3, 195022113, 3289959360, 19), (3, 56361390657, 950991151680, 19), (3, 31747360278777, 532175477935680, 21), (3, 603199845296763, 10111334091494400, 21), (3, 356978193, 5926213440, 25), (3, 188841464097, 3135224105280, 25), (3, 99897134507313, 1658533808888640, 25)] (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 sk_nil))))))) 4 674817 10716480 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near247 : Good 3 166679799 2787456000 21 NB :=
  (chkN_sound [] sk_nil 3 166679799 2787456000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near248 : Good 3 60171407439 1009059072000 21 NB :=
  (chkN_sound [] sk_nil 3 60171407439 1009059072000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near249 : Good 3 4640716509 77073158400 25 NB :=
  (chkN_sound [] sk_nil 3 4640716509 77073158400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near250 : Good 3 1298662748595069 21570002541830400 25 NB :=
  (chkN_sound [] sk_nil 3 1298662748595069 21570002541830400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near251 : Good 4 8772621 139372800 17 NB :=
  (good_split (chkN_sound [(3, 166679799, 2787456000, 21), (3, 60171407439, 1009059072000, 21), (3, 4640716509, 77073158400, 25), (3, 1298662748595069, 21570002541830400, 25)] (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 sk_nil)))) 4 8772621 139372800 17 29 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 8772621 139372800 29 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near252 : Good 2 401008954259199 7075561344998400 25 NB :=
  (chkN_sound [] sk_nil 2 401008954259199 7075561344998400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near253 : Good 2 9223205947961577 162738467189785920 25 NB :=
  (chkN_sound [] sk_nil 2 9223205947961577 162738467189785920 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near254 : Good 2 955803375813 16687644681600 31 NB :=
  (chkN_sound [] sk_nil 2 955803375813 16687644681600 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near255 : Good 2 23311088532703257 407479464090131520 31 NB :=
  (chkN_sound [] sk_nil 2 23311088532703257 407479464090131520 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near256 : Good 2 1021720850007 17800154327040 33 NB :=
  (chkN_sound [] sk_nil 2 1021720850007 17800154327040 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near257 : Good 2 31673346350217 552361038960960 33 NB :=
  (chkN_sound [] sk_nil 2 31673346350217 552361038960960 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near258 : Good 2 1219473272589 21137683263360 39 NB :=
  (chkN_sound [] sk_nil 2 1219473272589 21137683263360 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near259 : Good 2 45120511085793 782650535567040 39 NB :=
  (chkN_sound [] sk_nil 2 45120511085793 782650535567040 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near260 : Good 2 1669458910174341 28958626070803200 39 NB :=
  (chkN_sound [] sk_nil 2 1669458910174341 28958626070803200 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near261 : Good 2 1351308220977 23362702554240 43 NB :=
  (chkN_sound [] sk_nil 2 1351308220977 23362702554240 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near262 : Good 2 55403637060057 958427059546560 43 NB :=
  (chkN_sound [] sk_nil 2 55403637060057 958427059546560 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near263 : Good 3 32958737097 556254822720 19 NB :=
  (good_split (chkN_sound [(2, 401008954259199, 7075561344998400, 25), (2, 9223205947961577, 162738467189785920, 25), (2, 955803375813, 16687644681600, 31), (2, 23311088532703257, 407479464090131520, 31), (2, 1021720850007, 17800154327040, 33), (2, 31673346350217, 552361038960960, 33), (2, 1219473272589, 21137683263360, 39), (2, 45120511085793, 782650535567040, 39), (2, 1669458910174341, 28958626070803200, 39), (2, 1351308220977, 23362702554240, 43), (2, 55403637060057, 958427059546560, 43)] (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 sk_nil))))))))))) 3 32958737097 556254822720 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32958737097 556254822720 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 3 9525075021033 160790258055360 19 NB :=
  (chkN_sound [] sk_nil 3 9525075021033 160790258055360 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near265 : Good 3 2166837387 36238099200 21 NB :=
  (chkN_sound [] sk_nil 3 2166837387 36238099200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near266 : Good 3 60329314617 1001983442880 25 NB :=
  (chkN_sound [] sk_nil 3 60329314617 1001983442880 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near267 : Good 3 1387574236191 23047431091200 25 NB :=
  (chkN_sound [] sk_nil 3 1387574236191 23047431091200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near268 : Good 3 31914207432393 530092727002560 25 NB :=
  (chkN_sound [] sk_nil 3 31914207432393 530092727002560 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near269 : Good 4 114044073 1811904960 17 NB :=
  (chkN_sound [(3, 32958737097, 556254822720, 19), (3, 9525075021033, 160790258055360, 19), (3, 2166837387, 36238099200, 21), (3, 60329314617, 1001983442880, 25), (3, 1387574236191, 23047431091200, 25), (3, 31914207432393, 530092727002560, 25)] (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 sk_nil)))))) 4 114044073 1811904960 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near270 : Good 3 1048595677941669 17254873624544640 31 NB :=
  (chkN_sound [] sk_nil 3 1048595677941669 17254873624544640 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near271 : Good 4 1482572949 23554823040 17 NB :=
  (chkN_sound [(3, 1048595677941669, 17254873624544640, 31)] (sk_cons near270 sk_nil) 4 1482572949 23554823040 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near272 : Good 3 5570026569393 94007316730560 19 NB :=
  (chkN_sound [] sk_nil 3 5570026569393 94007316730560 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near273 : Good 4 19273448337 306212758080 17 NB :=
  (chkN_sound [(3, 5570026569393, 94007316730560, 19)] (sk_cons near272 sk_nil) 4 19273448337 306212758080 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near274 : Good 4 250554828381 3980765913600 17 NB :=
  (chkN_sound [] sk_nil 4 250554828381 3980765913600 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near275 : Good 4 550468957953057 8745742722895680 17 NB :=
  (chkN_sound [] sk_nil 4 550468957953057 8745742722895680 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near276 : Good 2 491687809899 8451337104000 39 NB :=
  (chkN_sound [] sk_nil 2 491687809899 8451337104000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near277 : Good 3 9706983 162338400 19 NB :=
  (chkN_sound [(2, 491687809899, 8451337104000, 39)] (sk_cons near276 sk_nil) 3 9706983 162338400 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near278 : Good 2 3795430353 66450518400 25 NB :=
  (chkN_sound [] sk_nil 2 3795430353 66450518400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near279 : Good 2 87294898119 1531130694800 25 NB :=
  (chkN_sound [] sk_nil 2 87294898119 1531130694800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near280 : Good 2 2007782656737 35218774752000 25 NB :=
  (chkN_sound [] sk_nil 2 2007782656737 35218774752000 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near281 : Good 2 46179001104951 810034588067600 25 NB :=
  (chkN_sound [] sk_nil 2 46179001104951 810034588067600 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near282 : Good 2 24428691584519079 428508363538278800 25 NB :=
  (chkN_sound [] sk_nil 2 24428691584519079 428508363538278800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near283 : Good 2 4785542619 83063148000 31 NB :=
  (chkN_sound [] sk_nil 2 4785542619 83063148000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near284 : Good 2 4024641342579 69939170616000 31 NB :=
  (chkN_sound [] sk_nil 2 4024641342579 69939170616000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near285 : Good 2 116714598934791 2028238716635600 31 NB :=
  (chkN_sound [] sk_nil 2 116714598934791 2028238716635600 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near286 : Good 2 98156977704159231 1705748843753687600 31 NB :=
  (chkN_sound [] sk_nil 2 98156977704159231 1705748843753687600 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near287 : Good 2 5115580041 88600691200 33 NB :=
  (chkN_sound [] sk_nil 2 5115580041 88600691200 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near288 : Good 2 158582981271 2749390198800 33 NB :=
  (chkN_sound [] sk_nil 2 158582981271 2749390198800 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near289 : Good 2 4724345595044361 81909832802649600 33 NB :=
  (chkN_sound [] sk_nil 2 4724345595044361 81909832802649600 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near290 : Good 3 165018711 2768771600 19 NB :=
  (good_split (chkN_sound [(2, 3795430353, 66450518400, 25), (2, 87294898119, 1531130694800, 25), (2, 2007782656737, 35218774752000, 25), (2, 46179001104951, 810034588067600, 25), (2, 24428691584519079, 428508363538278800, 25), (2, 4785542619, 83063148000, 31), (2, 4024641342579, 69939170616000, 31), (2, 116714598934791, 2028238716635600, 31), (2, 98156977704159231, 1705748843753687600, 31), (2, 5115580041, 88600691200, 33), (2, 158582981271, 2749390198800, 33), (2, 4724345595044361, 81909832802649600, 33)] (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 sk_nil)))))))))))) 3 165018711 2768771600 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 165018711 2768771600 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near291 : Good 3 2805318087 47078136000 19 NB :=
  (chkN_sound [] sk_nil 3 2805318087 47078136000 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near292 : Good 2 13345731319330839 234147489836178800 25 NB :=
  (chkN_sound [] sk_nil 2 13345731319330839 234147489836178800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near293 : Good 2 1383021816891 24010119924000 31 NB :=
  (chkN_sound [] sk_nil 2 1383021816891 24010119924000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near294 : Good 2 1163121348005331 20216520976008000 31 NB :=
  (chkN_sound [] sk_nil 2 1163121348005331 20216520976008000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near295 : Good 2 33730519092154599 586279908641562800 31 NB :=
  (chkN_sound [] sk_nil 2 33730519092154599 586279908641562800 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near296 : Good 2 1478402631849 25610794585600 33 NB :=
  (chkN_sound [] sk_nil 2 1478402631849 25610794585600 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near297 : Good 2 45830481587319 794734969484400 33 NB :=
  (chkN_sound [] sk_nil 2 45830481587319 794734969484400 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near298 : Good 2 1764545076723 30412818570400 39 NB :=
  (chkN_sound [] sk_nil 2 1764545076723 30412818570400 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near299 : Good 2 65288167838751 1126074624435600 39 NB :=
  (chkN_sound [] sk_nil 2 65288167838751 1126074624435600 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near300 : Good 3 47690407479 800337330800 19 NB :=
  (good_split (chkN_sound [(2, 13345731319330839, 234147489836178800, 25), (2, 1383021816891, 24010119924000, 31), (2, 1163121348005331, 20216520976008000, 31), (2, 33730519092154599, 586279908641562800, 31), (2, 1478402631849, 25610794585600, 33), (2, 45830481587319, 794734969484400, 33), (2, 1764545076723, 30412818570400, 39), (2, 65288167838751, 1126074624435600, 39)] (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 sk_nil)))))))) 3 47690407479 800337330800 19 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 47690407479 800337330800 41 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near301 : Good 3 13782527761431 231297650939600 19 NB :=
  (chkN_sound [] sk_nil 3 13782527761431 231297650939600 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near302 : Good 2 10425870741 179113368000 33 NB :=
  (chkN_sound [] sk_nil 2 10425870741 179113368000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near303 : Good 3 10848981 180376000 21 NB :=
  (chkN_sound [(2, 10425870741, 179113368000, 33)] (sk_cons near302 sk_nil) 3 10848981 180376000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near304 : Good 3 206130639 3436162800 21 NB :=
  (chkN_sound [] sk_nil 3 206130639 3436162800 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near305 : Good 3 3916482141 65296112000 21 NB :=
  (chkN_sound [] sk_nil 3 3916482141 65296112000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near306 : Good 3 74413160679 1240635146800 21 NB :=
  (chkN_sound [] sk_nil 3 74413160679 1240635146800 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near307 : Good 3 13132977 216451200 25 NB :=
  (chkN_sound [] sk_nil 3 13132977 216451200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near308 : Good 3 302058471 4987396400 25 NB :=
  (chkN_sound [] sk_nil 3 302058471 4987396400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near309 : Good 3 159788931159 2638549146800 25 NB :=
  (chkN_sound [] sk_nil 3 159788931159 2638549146800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near310 : Good 3 84528344583111 1395792715108400 25 NB :=
  (chkN_sound [] sk_nil 3 84528344583111 1395792715108400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near311 : Good 3 1944151925411553 32103232456512000 25 NB :=
  (chkN_sound [] sk_nil 3 1944151925411553 32103232456512000 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near312 : Good 4 570999 9018800 17 NB :=
  (good_split (chkN_sound [(3, 9706983, 162338400, 19), (3, 165018711, 2768771600, 19), (3, 2805318087, 47078136000, 19), (3, 47690407479, 800337330800, 19), (3, 13782527761431, 231297650939600, 19), (3, 10848981, 180376000, 21), (3, 206130639, 3436162800, 21), (3, 3916482141, 65296112000, 21), (3, 74413160679, 1240635146800, 21), (3, 13132977, 216451200, 25), (3, 302058471, 4987396400, 25), (3, 159788931159, 2638549146800, 25), (3, 84528344583111, 1395792715108400, 25), (3, 1944151925411553, 32103232456512000, 25)] (sk_cons near277 (sk_cons near290 (sk_cons near291 (sk_cons near300 (sk_cons near301 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 sk_nil)))))))))))))) 4 570999 9018800 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 570999 9018800 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near313 : Good 2 49340594589 868603204800 25 NB :=
  (chkN_sound [] sk_nil 2 49340594589 868603204800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near314 : Good 2 1134833675547 20014065510600 25 NB :=
  (chkN_sound [] sk_nil 2 1134833675547 20014065510600 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near315 : Good 2 600327014364363 10588309258312200 25 NB :=
  (chkN_sound [] sk_nil 2 600327014364363 10588309258312200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near316 : Good 2 62212054047 1085754006000 31 NB :=
  (chkN_sound [] sk_nil 2 62212054047 1085754006000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near317 : Good 2 52320337453527 914204873052000 31 NB :=
  (chkN_sound [] sk_nil 2 52320337453527 914204873052000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near318 : Good 2 1517289786152283 26511977510308200 31 NB :=
  (chkN_sound [] sk_nil 2 1517289786152283 26511977510308200 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near319 : Good 2 66502540533 1158137606400 33 NB :=
  (chkN_sound [] sk_nil 2 66502540533 1158137606400 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near320 : Good 2 2061578756523 35938457598600 33 NB :=
  (chkN_sound [] sk_nil 2 2061578756523 35938457598600 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near321 : Good 2 61416492735576693 1070678528777491200 33 NB :=
  (chkN_sound [] sk_nil 2 61416492735576693 1070678528777491200 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near322 : Good 2 79373999991 1375288407600 39 NB :=
  (chkN_sound [] sk_nil 2 79373999991 1375288407600 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near323 : Good 2 2936837999667 50921862881400 39 NB :=
  (chkN_sound [] sk_nil 2 2936837999667 50921862881400 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near324 : Good 2 108663005987679 1884145118412000 39 NB :=
  (chkN_sound [] sk_nil 2 108663005987679 1884145118412000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near325 : Good 3 2145243243 36191800200 19 NB :=
  (good_split (chkN_sound [(2, 49340594589, 868603204800, 25), (2, 1134833675547, 20014065510600, 25), (2, 600327014364363, 10588309258312200, 25), (2, 62212054047, 1085754006000, 31), (2, 52320337453527, 914204873052000, 31), (2, 1517289786152283, 26511977510308200, 31), (2, 66502540533, 1158137606400, 33), (2, 2061578756523, 35938457598600, 33), (2, 61416492735576693, 1070678528777491200, 33), (2, 79373999991, 1375288407600, 39), (2, 2936837999667, 50921862881400, 39), (2, 108663005987679, 1884145118412000, 39)] (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 sk_nil)))))))))))) 3 2145243243 36191800200 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2145243243 36191800200 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near326 : Good 2 22939085997399 397538985598800 39 NB :=
  (chkN_sound [] sk_nil 2 22939085997399 397538985598800 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near327 : Good 3 619975297227 10461552252600 19 NB :=
  (good_split (chkN_sound [(2, 22939085997399, 397538985598800, 39)] (sk_cons near326 sk_nil) 3 619975297227 10461552252600 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 619975297227 10461552252600 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near328 : Good 3 141036753 2357772000 21 NB :=
  (chkN_sound [] sk_nil 3 141036753 2357772000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near329 : Good 3 50914267833 853513464000 21 NB :=
  (chkN_sound [] sk_nil 3 50914267833 853513464000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near330 : Good 3 18380050687713 308120718276000 21 NB :=
  (chkN_sound [] sk_nil 3 18380050687713 308120718276000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near331 : Good 3 349220963066547 5854293765132600 21 NB :=
  (chkN_sound [] sk_nil 3 349220963066547 5854293765132600 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near332 : Good 3 3926760123 65192395800 25 NB :=
  (chkN_sound [] sk_nil 3 3926760123 65192395800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near333 : Good 3 90315482829 1499542992000 25 NB :=
  (chkN_sound [] sk_nil 3 90315482829 1499542992000 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near334 : Good 3 2077256105067 34489606704600 25 NB :=
  (chkN_sound [] sk_nil 3 2077256105067 34489606704600 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near335 : Good 3 1098868479580443 18245004776059800 25 NB :=
  (chkN_sound [] sk_nil 3 1098868479580443 18245004776059800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near336 : Good 4 7422987 117888600 17 NB :=
  (good_split (chkN_sound [(3, 2145243243, 36191800200, 19), (3, 619975297227, 10461552252600, 19), (3, 141036753, 2357772000, 21), (3, 50914267833, 853513464000, 21), (3, 18380050687713, 308120718276000, 21), (3, 349220963066547, 5854293765132600, 21), (3, 3926760123, 65192395800, 25), (3, 90315482829, 1499542992000, 25), (3, 2077256105067, 34489606704600, 25), (3, 1098868479580443, 18245004776059800, 25)] (sk_cons near325 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 sk_nil)))))))))) 4 7422987 117888600 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 7422987 117888600 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near337 : Good 3 1833477789 30663920000 21 NB :=
  (chkN_sound [] sk_nil 3 1833477789 30663920000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near338 : Good 3 34836077991 584147676000 21 NB :=
  (chkN_sound [] sk_nil 3 34836077991 584147676000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near339 : Good 3 661885481829 11100339040000 21 NB :=
  (chkN_sound [] sk_nil 3 661885481829 11100339040000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near340 : Good 3 1174101276777 19502253120000 25 NB :=
  (chkN_sound [] sk_nil 3 1174101276777 19502253120000 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near341 : Good 3 27004329365871 448553354956000 25 NB :=
  (chkN_sound [] sk_nil 3 27004329365871 448553354956000 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near342 : Good 4 96498831 1533196000 17 NB :=
  (chkN_sound [(3, 1833477789, 30663920000, 21), (3, 34836077991, 584147676000, 21), (3, 661885481829, 11100339040000, 21), (3, 1174101276777, 19502253120000, 25), (3, 27004329365871, 448553354956000, 25)] (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 sk_nil))))) 4 96498831 1533196000 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near343 : Good 3 21326241651 358779459600 19 NB :=
  (chkN_sound [] sk_nil 3 21326241651 358779459600 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near344 : Good 2 10513837133943 183575490162000 31 NB :=
  (chkN_sound [] sk_nil 2 10513837133943 183575490162000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near345 : Good 2 8842137029646063 154570562716404000 31 NB :=
  (chkN_sound [] sk_nil 2 8842137029646063 154570562716404000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near346 : Good 2 11238929350077 195813856172800 33 NB :=
  (chkN_sound [] sk_nil 2 11238929350077 195813856172800 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near347 : Good 2 348406809852387 6076348724362200 33 NB :=
  (chkN_sound [] sk_nil 2 348406809852387 6076348724362200 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near348 : Good 2 13414205998479 232528954205200 39 NB :=
  (chkN_sound [] sk_nil 2 13414205998479 232528954205200 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near349 : Good 2 496325621943723 8609690488597800 39 NB :=
  (chkN_sound [] sk_nil 2 496325621943723 8609690488597800 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near350 : Good 2 18364048011917751 318564667261124000 39 NB :=
  (chkN_sound [] sk_nil 2 18364048011917751 318564667261124000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near351 : Good 2 14864390430747 257005686226800 43 NB :=
  (chkN_sound [] sk_nil 2 14864390430747 257005686226800 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near352 : Good 2 609440007660627 10543352318304200 43 NB :=
  (chkN_sound [] sk_nil 2 609440007660627 10543352318304200 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near353 : Good 2 24987040314085707 432283564233477600 43 NB :=
  (chkN_sound [] sk_nil 2 24987040314085707 432283564233477600 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near354 : Good 3 362546108067 6119183005400 19 NB :=
  (good_split (chkN_sound [(2, 10513837133943, 183575490162000, 31), (2, 8842137029646063, 154570562716404000, 31), (2, 11238929350077, 195813856172800, 33), (2, 348406809852387, 6076348724362200, 33), (2, 13414205998479, 232528954205200, 39), (2, 496325621943723, 8609690488597800, 39), (2, 18364048011917751, 318564667261124000, 39), (2, 14864390430747, 257005686226800, 43), (2, 609440007660627, 10543352318304200, 43), (2, 24987040314085707, 432283564233477600, 43)] (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 sk_nil)))))))))) 3 362546108067 6119183005400 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 362546108067 6119183005400 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near355 : Good 3 23835211257 398643844000 21 NB :=
  (chkN_sound [] sk_nil 3 23835211257 398643844000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near356 : Good 3 452869013883 7594165228200 21 NB :=
  (chkN_sound [] sk_nil 3 452869013883 7594165228200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near357 : Good 3 8604511263777 144309071528000 21 NB :=
  (chkN_sound [] sk_nil 3 8604511263777 144309071528000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near358 : Good 3 28853150469 478372612800 25 NB :=
  (chkN_sound [] sk_nil 3 28853150469 478372612800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near359 : Good 3 663622460787 11022502286600 25 NB :=
  (chkN_sound [] sk_nil 3 663622460787 11022502286600 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near360 : Good 3 351056281756323 5831382082224200 25 NB :=
  (chkN_sound [] sk_nil 3 351056281756323 5831382082224200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near361 : Good 4 1254484803 19932192200 17 NB :=
  (good_split (chkN_sound [(3, 21326241651, 358779459600, 19), (3, 362546108067, 6119183005400, 19), (3, 23835211257, 398643844000, 21), (3, 452869013883, 7594165228200, 21), (3, 8604511263777, 144309071528000, 21), (3, 28853150469, 478372612800, 25), (3, 663622460787, 11022502286600, 25), (3, 351056281756323, 5831382082224200, 25)] (sk_cons near343 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 sk_nil)))))))) 4 1254484803 19932192200 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1254484803 19932192200 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near362 : Good 3 4713099404871 79549576839600 19 NB :=
  (chkN_sound [] sk_nil 3 4713099404871 79549576839600 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near363 : Good 4 16308302439 259119142800 17 NB :=
  (chkN_sound [(3, 4713099404871, 79549576839600, 19)] (sk_cons near362 sk_nil) 4 16308302439 259119142800 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near364 : Good 3 4028150702433 67370990012000 21 NB :=
  (chkN_sound [] sk_nil 3 4028150702433 67370990012000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near365 : Good 3 1454162403578313 24388298384344000 21 NB :=
  (chkN_sound [] sk_nil 3 1454162403578313 24388298384344000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near366 : Good 3 4876182429261 80845188014400 25 NB :=
  (chkN_sound [] sk_nil 3 4876182429261 80845188014400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near367 : Good 3 112152195873003 1862807873831800 25 NB :=
  (chkN_sound [] sk_nil 3 112152195873003 1862807873831800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near368 : Good 4 212007931707 3368549500600 17 NB :=
  (chkN_sound [(3, 4028150702433, 67370990012000, 21), (3, 1454162403578313, 24388298384344000, 21), (3, 4876182429261, 80845188014400, 25), (3, 112152195873003, 1862807873831800, 25)] (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 sk_nil)))) 4 212007931707 3368549500600 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near369 : Good 4 2756103112191 43791144152000 17 NB :=
  (chkN_sound [] sk_nil 4 2756103112191 43791144152000 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near370 : Good 4 35829340458483 569284874620200 17 NB :=
  (chkN_sound [] sk_nil 4 35829340458483 569284874620200 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near371 : Good 4 6280989 99207360 17 NB :=
  (chkN_sound [] sk_nil 4 6280989 99207360 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near372 : Good 4 1061487141 16865251200 17 NB :=
  (chkN_sound [] sk_nil 4 1061487141 16865251200 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near373 : Good 4 13799332833 219255351840 17 NB :=
  (chkN_sound [] sk_nil 4 13799332833 219255351840 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near374 : Good 4 2332087248777 37054253668320 17 NB :=
  (chkN_sound [] sk_nil 4 2332087248777 37054253668320 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near375 : Good 4 30317134234101 481705304774400 17 NB :=
  (chkN_sound [] sk_nil 4 30317134234101 481705304774400 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near376 : Good 3 1174544943 19643067360 19 NB :=
  (chkN_sound [] sk_nil 3 1174544943 19643067360 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near377 : Good 2 242941701465177 4261497986860800 25 NB :=
  (chkN_sound [] sk_nil 2 242941701465177 4261497986860800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near378 : Good 2 579050656899 10050702799200 31 NB :=
  (chkN_sound [] sk_nil 2 579050656899 10050702799200 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near379 : Good 2 486981602452059 8462691756926400 31 NB :=
  (chkN_sound [] sk_nil 2 486981602452059 8462691756926400 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near380 : Good 2 14122466471109711 245418395974292240 31 NB :=
  (chkN_sound [] sk_nil 2 14122466471109711 245418395974292240 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near381 : Good 2 618985184961 10720749652480 33 NB :=
  (chkN_sound [] sk_nil 2 618985184961 10720749652480 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near382 : Good 2 19188540733791 332678262653520 33 NB :=
  (chkN_sound [] sk_nil 2 19188540733791 332678262653520 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near383 : Good 2 738788769147 12730890212320 39 NB :=
  (chkN_sound [] sk_nil 2 738788769147 12730890212320 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near384 : Good 2 27335184458439 471377961282480 39 NB :=
  (chkN_sound [] sk_nil 2 27335184458439 471377961282480 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near385 : Good 2 1011401824962243 17441319590878400 39 NB :=
  (chkN_sound [] sk_nil 2 1011401824962243 17441319590878400 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near386 : Good 3 19967264031 335023426640 19 NB :=
  (chkN_sound [(2, 242941701465177, 4261497986860800, 25), (2, 579050656899, 10050702799200, 31), (2, 486981602452059, 8462691756926400, 31), (2, 14122466471109711, 245418395974292240, 31), (2, 618985184961, 10720749652480, 33), (2, 19188540733791, 332678262653520, 33), (2, 738788769147, 12730890212320, 39), (2, 27335184458439, 471377961282480, 39), (2, 1011401824962243, 17441319590878400, 39)] (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 sk_nil))))))))) 3 19967264031 335023426640 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near387 : Good 3 5770539304959 96841413366320 19 NB :=
  (chkN_sound [] sk_nil 3 5770539304959 96841413366320 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near388 : Good 3 1312726701 21825630400 21 NB :=
  (chkN_sound [] sk_nil 3 1312726701 21825630400 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near389 : Good 3 473894339061 7900878204800 21 NB :=
  (chkN_sound [] sk_nil 3 473894339061 7900878204800 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near390 : Good 3 9003992442159 150117777172720 21 NB :=
  (chkN_sound [] sk_nil 3 9003992442159 150117777172720 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near391 : Good 3 171075856401021 2852238857563200 21 NB :=
  (chkN_sound [] sk_nil 3 171075856401021 2852238857563200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near392 : Good 3 3250441271619399 54192539384982320 21 NB :=
  (chkN_sound [] sk_nil 3 3250441271619399 54192539384982320 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near393 : Good 3 1589090217 26190756480 25 NB :=
  (chkN_sound [] sk_nil 3 1589090217 26190756480 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near394 : Good 3 36549074991 603478680560 25 NB :=
  (chkN_sound [] sk_nil 3 36549074991 603478680560 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near395 : Good 3 840628724793 13881100934400 25 NB :=
  (chkN_sound [] sk_nil 3 840628724793 13881100934400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near396 : Good 3 19334460670239 319266412772720 25 NB :=
  (chkN_sound [] sk_nil 3 19334460670239 319266412772720 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near397 : Good 4 69090879 1091281520 17 NB :=
  (good_split (chkN_sound [(3, 1174544943, 19643067360, 19), (3, 19967264031, 335023426640, 19), (3, 5770539304959, 96841413366320, 19), (3, 1312726701, 21825630400, 21), (3, 473894339061, 7900878204800, 21), (3, 9003992442159, 150117777172720, 21), (3, 171075856401021, 2852238857563200, 21), (3, 3250441271619399, 54192539384982320, 21), (3, 1589090217, 26190756480, 25), (3, 36549074991, 603478680560, 25), (3, 840628724793, 13881100934400, 25), (3, 19334460670239, 319266412772720, 25)] (sk_cons near376 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 sk_nil)))))))))))) 4 69090879 1091281520 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 69090879 1091281520 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near398 : Good 2 249451029539283 4348580147542440 33 NB :=
  (chkN_sound [] sk_nil 2 249451029539283 4348580147542440 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near399 : Good 2 9604253998911 166410922061040 39 NB :=
  (chkN_sound [] sk_nil 2 9604253998911 166410922061040 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near400 : Good 2 355357397959707 6161583351049560 39 NB :=
  (chkN_sound [] sk_nil 2 355357397959707 6161583351049560 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near401 : Good 2 13148223724509159 227982963223624800 39 NB :=
  (chkN_sound [] sk_nil 2 13148223724509159 227982963223624800 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near402 : Good 2 436344620869443 7545421545030840 43 NB :=
  (chkN_sound [] sk_nil 2 436344620869443 7545421545030840 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near403 : Good 2 17890129455647163 309366662581055520 43 NB :=
  (chkN_sound [] sk_nil 2 17890129455647163 309366662581055520 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near404 : Good 3 259574432403 4379234791080 19 NB :=
  (chkN_sound [(2, 249451029539283, 4348580147542440, 33), (2, 9604253998911, 166410922061040, 39), (2, 355357397959707, 6161583351049560, 39), (2, 13148223724509159, 227982963223624800, 39), (2, 436344620869443, 7545421545030840, 43), (2, 17890129455647163, 309366662581055520, 43)] (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 sk_nil)))))) 3 259574432403 4379234791080 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near405 : Good 3 6160626407793 103275765105600 21 NB :=
  (chkN_sound [] sk_nil 3 6160626407793 103275765105600 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near406 : Good 3 117051901748067 1962253801614840 21 NB :=
  (chkN_sound [] sk_nil 3 117051901748067 1962253801614840 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near407 : Good 3 20658172821 342350602560 25 NB :=
  (chkN_sound [] sk_nil 3 20658172821 342350602560 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near408 : Good 3 475137974883 7888328467320 25 NB :=
  (chkN_sound [] sk_nil 3 475137974883 7888328467320 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near409 : Good 3 10928173422309 181445819356800 25 NB :=
  (chkN_sound [] sk_nil 3 10928173422309 181445819356800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near410 : Good 3 251347988713107 4173268109814840 25 NB :=
  (chkN_sound [] sk_nil 3 251347988713107 4173268109814840 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near411 : Good 4 898181427 14264608440 17 NB :=
  (chkN_sound [(3, 259574432403, 4379234791080, 19), (3, 6160626407793, 103275765105600, 21), (3, 117051901748067, 1962253801614840, 21), (3, 20658172821, 342350602560, 25), (3, 475137974883, 7888328467320, 25), (3, 10928173422309, 181445819356800, 25), (3, 251347988713107, 4173268109814840, 25)] (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 sk_nil))))))) 4 898181427 14264608440 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near412 : Good 3 221850812469 3710357168000 21 NB :=
  (chkN_sound [] sk_nil 3 221850812469 3710357168000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 4 11676358551 185517858400 17 NB :=
  (chkN_sound [(3, 221850812469, 3710357168000, 21)] (sk_cons near412 sk_nil) 4 11676358551 185517858400 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near414 : Good 3 43868079076107 740425703119160 19 NB :=
  (chkN_sound [] sk_nil 3 43868079076107 740425703119160 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near415 : Good 3 1041145862917017 17461505181051200 21 NB :=
  (chkN_sound [] sk_nil 3 1041145862917017 17461505181051200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near416 : Good 3 3491231206749 57883442589120 25 NB :=
  (chkN_sound [] sk_nil 3 3491231206749 57883442589120 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near417 : Good 3 80298317755227 1333730989657640 25 NB :=
  (chkN_sound [] sk_nil 3 80298317755227 1333730989657640 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near418 : Good 4 151792661163 2411810107880 17 NB :=
  (good_split (chkN_sound [(3, 43868079076107, 740425703119160, 19), (3, 1041145862917017, 17461505181051200, 21), (3, 3491231206749, 57883442589120, 25), (3, 80298317755227, 1333730989657640, 25)] (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 sk_nil)))) 4 151792661163 2411810107880 17 29 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 151792661163 2411810107880 29 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near419 : Good 4 1973304595119 31353609351120 17 NB :=
  (chkN_sound [] sk_nil 4 1973304595119 31353609351120 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near420 : Good 4 25652959736547 407596999513240 17 NB :=
  (chkN_sound [] sk_nil 4 25652959736547 407596999513240 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near421 : Good 4 333488476575111 5298761071620800 17 NB :=
  (chkN_sound [] sk_nil 4 333488476575111 5298761071620800 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near422 : Good 3 219639904341 3685257864960 19 NB :=
  (chkN_sound [] sk_nil 3 219639904341 3685257864960 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near423 : Good 3 5212837729671 86909664307200 21 NB :=
  (chkN_sound [] sk_nil 3 5212837729671 86909664307200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near424 : Good 3 402039824901 6638265795840 25 NB :=
  (chkN_sound [] sk_nil 3 402039824901 6638265795840 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near425 : Good 3 212679067372629 3511930704334080 25 NB :=
  (chkN_sound [] sk_nil 3 212679067372629 3511930704334080 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near426 : Good 4 759999669 12004097280 17 NB :=
  (chkN_sound [(3, 219639904341, 3685257864960, 19), (3, 5212837729671, 86909664307200, 21), (3, 402039824901, 6638265795840, 25), (3, 212679067372629, 3511930704334080, 25)] (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 sk_nil)))) 4 759999669 12004097280 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near427 : Good 4 9879995697 156910700160 17 NB :=
  (chkN_sound [] sk_nil 4 9879995697 156910700160 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near428 : Good 4 128439944061 2040696537600 17 NB :=
  (chkN_sound [] sk_nil 4 128439944061 2040696537600 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near429 : Good 4 1669719272793 26529912424320 17 NB :=
  (chkN_sound [] sk_nil 4 1669719272793 26529912424320 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near430 : Good 4 21706350546309 344889718951680 17 NB :=
  (chkN_sound [] sk_nil 4 21706350546309 344889718951680 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near431 : Good 4 282182557102017 4483567203807360 17 NB :=
  (chkN_sound [] sk_nil 4 282182557102017 4483567203807360 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near432 : Good 3 2416038947751 40537836686480 19 NB :=
  (chkN_sound [] sk_nil 3 2416038947751 40537836686480 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near433 : Good 4 8359996359 132045070640 17 NB :=
  (chkN_sound [(3, 2416038947751, 40537836686480, 19)] (sk_cons near432 sk_nil) 4 8359996359 132045070640 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near434 : Good 4 108679952667 1726017709080 17 NB :=
  (chkN_sound [] sk_nil 4 108679952667 1726017709080 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near435 : Good 4 1412839384671 22447662008800 17 NB :=
  (chkN_sound [] sk_nil 4 1412839384671 22447662008800 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near436 : Good 4 18366912000723 291829037905160 17 NB :=
  (chkN_sound [] sk_nil 4 18366912000723 291829037905160 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near437 : Good 4 238769856009399 3793786924557840 17 NB :=
  (chkN_sound [] sk_nil 4 238769856009399 3793786924557840 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near438 : Good 4 91959959949 1452495777600 17 NB :=
  (chkN_sound [] sk_nil 4 91959959949 1452495777600 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near439 : Good 4 1195479479337 18986194807200 17 NB :=
  (chkN_sound [] sk_nil 4 1195479479337 18986194807200 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near440 : Good 4 15541233231381 246924282192000 17 NB :=
  (chkN_sound [] sk_nil 4 15541233231381 246924282192000 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near441 : Good 4 202036032007953 3210119418194400 17 NB :=
  (chkN_sound [] sk_nil 4 202036032007953 3210119418194400 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near442 : Good 4 1011559559439 15977453554160 17 NB :=
  (chkN_sound [] sk_nil 4 1011559559439 15977453554160 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near443 : Good 4 13150274272707 208848142886520 17 NB :=
  (chkN_sound [] sk_nil 4 13150274272707 208848142886520 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near444 : Good 4 170953565545191 2716167104207200 17 NB :=
  (chkN_sound [] sk_nil 4 170953565545191 2716167104207200 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near445 : Good 4 122398706692119 1933271880060080 17 NB :=
  (chkN_sound [] sk_nil 4 122398706692119 1933271880060080 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near446 : Good 2 771295805313 13235319210720 25 NB :=
  (chkN_sound [] sk_nil 2 771295805313 13235319210720 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near447 : Good 2 408015481010577 7001484948219360 25 NB :=
  (chkN_sound [] sk_nil 2 408015481010577 7001484948219360 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near448 : Good 3 2756193 45239520 19 NB :=
  (good_split (chkN_sound [(2, 771295805313, 13235319210720, 25), (2, 408015481010577, 7001484948219360, 25)] (sk_cons near446 (sk_cons near447 sk_nil)) 3 2756193 45239520 19 27 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2756193 45239520 27 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near449 : Good 3 796539777 13076873760 19 NB :=
  (chkN_sound [] sk_nil 3 796539777 13076873760 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near450 : Good 3 230199995553 3779219169120 19 NB :=
  (chkN_sound [] sk_nil 3 230199995553 3779219169120 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near451 : Good 3 1242871377 20270988960 21 NB :=
  (chkN_sound [] sk_nil 3 1242871377 20270988960 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near452 : Good 3 448676567097 7317829961760 21 NB :=
  (chkN_sound [] sk_nil 3 448676567097 7317829961760 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near453 : Good 4 9537 147360 17 NB :=
  (chkN_sound [(3, 2756193, 45239520, 19), (3, 796539777, 13076873760, 19), (3, 230199995553, 3779219169120, 19), (3, 1242871377, 20270988960, 21), (3, 448676567097, 7317829961760, 21)] (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 sk_nil))))) 4 9537 147360 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near454 : Good 3 230199995553 3779983238880 19 NB :=
  (chkN_sound [] sk_nil 3 230199995553 3779983238880 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near455 : Good 4 2756193 42595680 17 NB :=
  (chkN_sound [(3, 796539777, 13076873760, 19), (3, 230199995553, 3779983238880, 19)] (sk_cons near449 (sk_cons near454 sk_nil)) 4 2756193 42595680 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near456 : Good 4 796539777 12310160160 17 NB :=
  (chkN_sound [(3, 230199995553, 3779219169120, 19)] (sk_cons near450 sk_nil) 4 796539777 12310160160 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near457 : Good 4 230199995553 3557636294880 17 NB :=
  (chkN_sound [] sk_nil 4 230199995553 3557636294880 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near458 : Good 4 66527798714817 1028156889228960 17 NB :=
  (chkN_sound [] sk_nil 4 66527798714817 1028156889228960 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near459 : Good 4 6171 95760 17 NB :=
  (chkN_sound [] sk_nil 4 6171 95760 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near460 : Good 2 103227916695675981 1784795205218323200 25 NB :=
  (chkN_sound [] sk_nil 2 103227916695675981 1784795205218323200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near461 : Good 3 30318123 501404680 19 NB :=
  (good_split (chkN_sound [(2, 103227916695675981, 1784795205218323200, 25)] (sk_cons near460 sk_nil) 3 30318123 501404680 19 27 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 30318123 501404680 27 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near462 : Good 3 8761937547 144935350840 19 NB :=
  (chkN_sound [] sk_nil 3 8761937547 144935350840 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near463 : Good 3 43047399168411 712067880081600 19 NB :=
  (chkN_sound [] sk_nil 3 43047399168411 712067880081600 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near464 : Good 3 731805785862987 12105153963020440 19 NB :=
  (chkN_sound [] sk_nil 3 731805785862987 12105153963020440 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near465 : Good 3 1993233 32664800 21 NB :=
  (chkN_sound [] sk_nil 3 1993233 32664800 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near466 : Good 3 719557113 11824657600 21 NB :=
  (chkN_sound [] sk_nil 3 719557113 11824657600 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near467 : Good 3 13671585147 224670127640 21 NB :=
  (chkN_sound [] sk_nil 3 13671585147 224670127640 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near468 : Good 3 4935442238067 81105948742840 21 NB :=
  (chkN_sound [] sk_nil 3 4935442238067 81105948742840 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near469 : Good 3 29357279787 477822327640 25 NB :=
  (chkN_sound [] sk_nil 3 29357279787 477822327640 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near470 : Good 3 675217435101 10989915168960 25 NB :=
  (chkN_sound [] sk_nil 3 675217435101 10989915168960 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near471 : Good 3 15530001007323 252768050519320 25 NB :=
  (chkN_sound [] sk_nil 3 15530001007323 252768050519320 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near472 : Good 3 357190023168429 5813665163577600 25 NB :=
  (chkN_sound [] sk_nil 3 357190023168429 5813665163577600 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near473 : Good 4 104907 1633240 17 NB :=
  (good_split (chkN_sound [(3, 30318123, 501404680, 19), (3, 8761937547, 144935350840, 19), (3, 43047399168411, 712067880081600, 19), (3, 731805785862987, 12105153963020440, 19), (3, 1993233, 32664800, 21), (3, 719557113, 11824657600, 21), (3, 13671585147, 224670127640, 21), (3, 4935442238067, 81105948742840, 21), (3, 29357279787, 477822327640, 25), (3, 675217435101, 10989915168960, 25), (3, 15530001007323, 252768050519320, 25), (3, 357190023168429, 5813665163577600, 25)] (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 (sk_cons near471 (sk_cons near472 sk_nil)))))))))))) 4 104907 1633240 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 104907 1633240 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near474 : Good 4 1783419 27770400 17 NB :=
  (chkN_sound [] sk_nil 4 1783419 27770400 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near475 : Good 3 2532199951083 41894814230920 19 NB :=
  (chkN_sound [] sk_nil 3 2532199951083 41894814230920 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near476 : Good 4 30318123 472102120 17 NB :=
  (chkN_sound [(3, 8761937547, 144935350840, 19), (3, 2532199951083, 41894814230920, 19)] (sk_cons near462 (sk_cons near475 sk_nil)) 4 30318123 472102120 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near477 : Good 4 8761937547 136437608440 17 NB :=
  (chkN_sound [] sk_nil 4 8761937547 136437608440 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near478 : Good 4 148952938299 2319439348800 17 NB :=
  (chkN_sound [] sk_nil 4 148952938299 2319439348800 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near479 : Good 4 2532199951083 39430468934920 17 NB :=
  (chkN_sound [] sk_nil 4 2532199951083 39430468934920 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near480 : Good 4 731805785862987 11395405522287640 17 NB :=
  (chkN_sound [] sk_nil 4 731805785862987 11395405522287640 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near481 : Good 2 280472955873 4807241874240 31 NB :=
  (chkN_sound [] sk_nil 2 280472955873 4807241874240 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near482 : Good 2 8133715720317 139415533574400 31 NB :=
  (chkN_sound [] sk_nil 2 8133715720317 139415533574400 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near483 : Good 2 235877755889193 4043055992879040 31 NB :=
  (chkN_sound [] sk_nil 2 235877755889193 4043055992879040 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near484 : Good 2 10338479943 176615086080 33 NB :=
  (chkN_sound [] sk_nil 2 10338479943 176615086080 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near485 : Good 2 9935279225223 169903712808960 33 NB :=
  (chkN_sound [] sk_nil 2 9935279225223 169903712808960 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near486 : Good 2 9547803335439303 163277644624496640 33 NB :=
  (chkN_sound [] sk_nil 2 9547803335439303 163277644624496640 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near487 : Good 3 333499353 5519221440 19 NB :=
  (chkN_sound [(2, 280472955873, 4807241874240, 31), (2, 8133715720317, 139415533574400, 31), (2, 235877755889193, 4043055992879040, 31), (2, 10338479943, 176615086080, 33), (2, 9935279225223, 169903712808960, 33), (2, 9547803335439303, 163277644624496640, 33)] (sk_cons near481 (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 (sk_cons near486 sk_nil)))))) 3 333499353 5519221440 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near488 : Good 3 96381313017 1595378598720 19 NB :=
  (chkN_sound [] sk_nil 3 96381313017 1595378598720 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near489 : Good 3 7915128243 130160140800 21 NB :=
  (chkN_sound [] sk_nil 3 7915128243 130160140800 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near490 : Good 3 150387436617 2473060653120 21 NB :=
  (chkN_sound [] sk_nil 3 150387436617 2473060653120 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near491 : Good 3 54289864618737 892775255334720 21 NB :=
  (chkN_sound [] sk_nil 3 54289864618737 892775255334720 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near492 : Good 3 610453833 9941789760 25 NB :=
  (chkN_sound [] sk_nil 3 610453833 9941789760 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near493 : Good 3 322930077657 5259638253120 25 NB :=
  (chkN_sound [] sk_nil 3 322930077657 5259638253120 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near494 : Good 3 170830011080553 2782349067370560 25 NB :=
  (chkN_sound [] sk_nil 3 170830011080553 2782349067370560 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near495 : Good 3 3929090254852719 63994028567500800 25 NB :=
  (chkN_sound [] sk_nil 3 3929090254852719 63994028567500800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near496 : Good 4 1153977 17977920 17 NB :=
  (good_split (chkN_sound [(3, 333499353, 5519221440, 19), (3, 96381313017, 1595378598720, 19), (3, 7915128243, 130160140800, 21), (3, 150387436617, 2473060653120, 21), (3, 54289864618737, 892775255334720, 21), (3, 610453833, 9941789760, 25), (3, 322930077657, 5259638253120, 25), (3, 170830011080553, 2782349067370560, 25), (3, 3929090254852719, 63994028567500800, 25)] (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 (sk_cons near492 (sk_cons near493 (sk_cons near494 (sk_cons near495 sk_nil))))))))) 4 1153977 17977920 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1153977 17977920 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near497 : Good 3 7670485119 124720151040 25 NB :=
  (chkN_sound [] sk_nil 3 7670485119 124720151040 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near498 : Good 3 176421157737 2873760146880 25 NB :=
  (chkN_sound [] sk_nil 3 176421157737 2873760146880 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near499 : Good 3 4057686627951 66101680051200 25 NB :=
  (chkN_sound [] sk_nil 3 4057686627951 66101680051200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near500 : Good 3 93326792442873 1520343837850560 25 NB :=
  (chkN_sound [] sk_nil 3 93326792442873 1520343837850560 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near501 : Good 4 333499353 5196672960 17 NB :=
  (good_split (chkN_sound [(3, 96381313017, 1595378598720, 19), (3, 7670485119, 124720151040, 25), (3, 176421157737, 2873760146880, 25), (3, 4057686627951, 66101680051200, 25), (3, 93326792442873, 1520343837850560, 25)] (sk_cons near488 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 sk_nil))))) 4 333499353 5196672960 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 333499353 5196672960 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near502 : Good 4 96381313017 1501839539520 17 NB :=
  (chkN_sound [] sk_nil 4 96381313017 1501839539520 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near503 : Good 4 27854199461913 434031627975360 17 NB :=
  (chkN_sound [] sk_nil 4 27854199461913 434031627975360 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near504 : Good 3 14187129 231912000 21 NB :=
  (chkN_sound [] sk_nil 3 14187129 231912000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near505 : Good 3 5121553569 83952144000 21 NB :=
  (chkN_sound [] sk_nil 3 5121553569 83952144000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near506 : Good 3 97309517811 1595102331600 21 NB :=
  (chkN_sound [] sk_nil 3 97309517811 1595102331600 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near507 : Good 4 746691 11595600 17 NB :=
  (chkN_sound [(3, 14187129, 231912000, 21), (3, 5121553569, 83952144000, 21), (3, 97309517811, 1595102331600, 21)] (sk_cons near504 (sk_cons near505 (sk_cons near506 sk_nil))) 4 746691 11595600 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near508 : Good 2 1026594716871603 17762901324053800 25 NB :=
  (chkN_sound [] sk_nil 2 1026594716871603 17762901324053800 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near509 : Good 2 23611678488046869 408546791168443200 25 NB :=
  (chkN_sound [] sk_nil 2 23611678488046869 408546791168443200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near510 : Good 2 106386293607 1821456174000 31 NB :=
  (chkN_sound [] sk_nil 2 106386293607 1821456174000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near511 : Good 2 3085202514603 52882944251800 31 NB :=
  (chkN_sound [] sk_nil 2 3085202514603 52882944251800 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near512 : Good 2 89470872923487 1533666098508000 31 NB :=
  (chkN_sound [] sk_nil 2 89470872923487 1533666098508000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near513 : Good 2 2594655314781123 44476377571937800 31 NB :=
  (chkN_sound [] sk_nil 2 2594655314781123 44476377571937800 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near514 : Good 2 75245004128652567 1289815010301402000 31 NB :=
  (chkN_sound [] sk_nil 2 75245004128652567 1289815010301402000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near515 : Good 2 113723279373 1942886585600 33 NB :=
  (chkN_sound [] sk_nil 2 113723279373 1942886585600 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near516 : Good 2 3525421660563 60290199359400 33 NB :=
  (chkN_sound [] sk_nil 2 3525421660563 60290199359400 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near517 : Good 2 109288071477453 1869056895347200 33 NB :=
  (chkN_sound [] sk_nil 2 109288071477453 1869056895347200 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near518 : Good 3 3668492883 60715205800 19 NB :=
  (good_split (chkN_sound [(2, 1026594716871603, 17762901324053800, 25), (2, 23611678488046869, 408546791168443200, 25), (2, 106386293607, 1821456174000, 31), (2, 3085202514603, 52882944251800, 31), (2, 89470872923487, 1533666098508000, 31), (2, 2594655314781123, 44476377571937800, 31), (2, 75245004128652567, 1289815010301402000, 31), (2, 113723279373, 1942886585600, 33), (2, 3525421660563, 60290199359400, 33), (2, 109288071477453, 1869056895347200, 33)] (sk_cons near508 (sk_cons near509 (sk_cons near510 (sk_cons near511 (sk_cons near512 (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 (sk_cons near517 sk_nil)))))))))) 3 3668492883 60715205800 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3668492883 60715205800 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near519 : Good 3 1060194443187 17550254325400 19 NB :=
  (chkN_sound [] sk_nil 3 1060194443187 17550254325400 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near520 : Good 3 241181193 3955388000 21 NB :=
  (chkN_sound [] sk_nil 3 241181193 3955388000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near521 : Good 3 4582442667 75350141400 21 NB :=
  (chkN_sound [] sk_nil 3 4582442667 75350141400 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near522 : Good 3 87066410673 1431850456000 21 NB :=
  (chkN_sound [] sk_nil 3 87066410673 1431850456000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near523 : Good 3 1654261802787 27205356433400 21 NB :=
  (chkN_sound [] sk_nil 3 1654261802787 27205356433400 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near524 : Good 3 31430974252953 516901970004000 21 NB :=
  (chkN_sound [] sk_nil 3 31430974252953 516901970004000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near525 : Good 3 597188510806107 9821137627845400 21 NB :=
  (chkN_sound [] sk_nil 3 597188510806107 9821137627845400 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near526 : Good 3 6714992163 109366478200 25 NB :=
  (chkN_sound [] sk_nil 3 6714992163 109366478200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near527 : Good 3 154444819749 2515626768000 25 NB :=
  (chkN_sound [] sk_nil 3 154444819749 2515626768000 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near528 : Good 3 81701309647221 1330771306737600 25 NB :=
  (chkN_sound [] sk_nil 3 81701309647221 1330771306737600 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near529 : Good 3 1879130121886083 30607740252734200 25 NB :=
  (chkN_sound [] sk_nil 3 1879130121886083 30607740252734200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near530 : Good 4 12693747 197769400 17 NB :=
  (good_split (chkN_sound [(3, 3668492883, 60715205800, 19), (3, 1060194443187, 17550254325400, 19), (3, 241181193, 3955388000, 21), (3, 4582442667, 75350141400, 21), (3, 87066410673, 1431850456000, 21), (3, 1654261802787, 27205356433400, 21), (3, 31430974252953, 516901970004000, 21), (3, 597188510806107, 9821137627845400, 21), (3, 6714992163, 109366478200, 25), (3, 154444819749, 2515626768000, 25), (3, 81701309647221, 1330771306737600, 25), (3, 1879130121886083, 30607740252734200, 25)] (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 (sk_cons near522 (sk_cons near523 (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 sk_nil)))))))))))) 4 12693747 197769400 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 12693747 197769400 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near531 : Good 4 215793699 3362724000 17 NB :=
  (chkN_sound [] sk_nil 4 215793699 3362724000 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near532 : Good 3 1324325930763 21780608788200 21 NB :=
  (chkN_sound [] sk_nil 3 1324325930763 21780608788200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near533 : Good 3 25162192684497 413888733928000 21 NB :=
  (chkN_sound [] sk_nil 3 25162192684497 413888733928000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near534 : Good 3 478081661005443 7863943111584200 21 NB :=
  (chkN_sound [] sk_nil 3 478081661005443 7863943111584200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near535 : Good 3 1940632735107 31613324566600 25 NB :=
  (chkN_sound [] sk_nil 3 1940632735107 31613324566600 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near536 : Good 4 3668492883 57166952200 17 NB :=
  (chkN_sound [(3, 1060194443187, 17550254325400, 19), (3, 1324325930763, 21780608788200, 21), (3, 25162192684497, 413888733928000, 21), (3, 478081661005443, 7863943111584200, 21), (3, 1940632735107, 31613324566600, 25)] (sk_cons near519 (sk_cons near532 (sk_cons near533 (sk_cons near534 (sk_cons near535 sk_nil))))) 4 3668492883 57166952200 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near537 : Good 4 1060194443187 16521260781400 17 NB :=
  (chkN_sound [] sk_nil 4 1060194443187 16521260781400 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near538 : Good 4 18023305534179 280861433928000 17 NB :=
  (chkN_sound [] sk_nil 4 18023305534179 280861433928000 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near539 : Good 4 306396194081043 4774644377420200 17 NB :=
  (chkN_sound [] sk_nil 4 306396194081043 4774644377420200 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near540 : Good 4 139631217 2175475680 17 NB :=
  (chkN_sound [] sk_nil 4 139631217 2175475680 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near541 : Good 4 40353421713 628840023840 17 NB :=
  (chkN_sound [] sk_nil 4 40353421713 628840023840 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near542 : Good 4 11662138875057 181734894442080 17 NB :=
  (chkN_sound [] sk_nil 4 11662138875057 181734894442080 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near543 : Good 4 90349611 1403076240 17 NB :=
  (chkN_sound [] sk_nil 4 90349611 1403076240 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near544 : Good 3 443887638843 7346585141320 19 NB :=
  (chkN_sound [] sk_nil 3 443887638843 7346585141320 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near545 : Good 3 29182924353 478604895200 21 NB :=
  (chkN_sound [] sk_nil 3 29182924353 478604895200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near546 : Good 3 10535035691433 173254972062400 21 NB :=
  (chkN_sound [] sk_nil 3 10535035691433 173254972062400 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near547 : Good 3 812514051723 13233425352280 25 NB :=
  (chkN_sound [] sk_nil 3 812514051723 13233425352280 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near548 : Good 4 1535943387 23930244760 17 NB :=
  (good_split (chkN_sound [(3, 443887638843, 7346585141320, 19), (3, 29182924353, 478604895200, 21), (3, 10535035691433, 173254972062400, 21), (3, 812514051723, 13233425352280, 25)] (sk_cons near544 (sk_cons near545 (sk_cons near546 (sk_cons near547 sk_nil)))) 4 1535943387 23930244760 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1535943387 23930244760 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near549 : Good 4 26111037579 406892109600 17 NB :=
  (chkN_sound [] sk_nil 4 26111037579 406892109600 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near550 : Good 4 443887638843 6917243811880 17 NB :=
  (chkN_sound [] sk_nil 4 443887638843 6917243811880 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near551 : Good 4 128283527625627 1999084864709560 17 NB :=
  (chkN_sound [] sk_nil 4 128283527625627 1999084864709560 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near552 : Good 4 16895377257 263232704640 17 NB :=
  (chkN_sound [] sk_nil 4 16895377257 263232704640 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near553 : Good 4 4882764027273 76089685480320 17 NB :=
  (chkN_sound [] sk_nil 4 4882764027273 76089685480320 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near554 : Good 4 10932302931 169772233680 17 NB :=
  (chkN_sound [] sk_nil 4 10932302931 169772233680 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near555 : Good 4 185849149827 2895559763320 17 NB :=
  (chkN_sound [] sk_nil 4 185849149827 2895559763320 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near556 : Good 4 3159435547059 49233947767200 17 NB :=
  (chkN_sound [] sk_nil 4 3159435547059 49233947767200 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near557 : Good 4 53710404300003 836986543833160 17 NB :=
  (chkN_sound [] sk_nil 4 53710404300003 836986543833160 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near558 : Good 4 2044340648097 31851157408800 17 NB :=
  (chkN_sound [] sk_nil 4 2044340648097 31851157408800 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near559 : Good 4 590814447300033 9206851985714400 17 NB :=
  (chkN_sound [] sk_nil 4 590814447300033 9206851985714400 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near560 : Good 4 1322808654651 20542440283920 17 NB :=
  (chkN_sound [] sk_nil 4 1322808654651 20542440283920 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near561 : Good 4 22487747129067 350362731509080 17 NB :=
  (chkN_sound [] sk_nil 4 22487747129067 350362731509080 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near562 : Good 4 382291701194139 5957307682336800 17 NB :=
  (chkN_sound [] sk_nil 4 382291701194139 5957307682336800 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near563 : Good 4 247365218419737 3853990046612160 17 NB :=
  (chkN_sound [] sk_nil 4 247365218419737 3853990046612160 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near564 : Good 4 160059847212771 2485635274362960 17 NB :=
  (chkN_sound [] sk_nil 4 160059847212771 2485635274362960 17 NB (by decide +kernel) rfl (by decide))

/- Interval lift bounds for the same exponent pairs. -/
private theorem lift0 : LGh 4 143 2184 17 0 :=
  lchk_sound [] lsk_nil 4 143 2184 17 0 (by decide +kernel) rfl (by decide)

private theorem lift1 : LGh 4 1859 28548 17 0 :=
  lchk_sound [] lsk_nil 4 1859 28548 17 0 (by decide +kernel) rfl (by decide)

private theorem lift2 : LGh 4 24167 371280 17 0 :=
  lchk_sound [] lsk_nil 4 24167 371280 17 0 (by decide +kernel) rfl (by decide)

private theorem lift3 : LGh 4 314171 4826796 17 0 :=
  lchk_sound [] lsk_nil 4 314171 4826796 17 0 (by decide +kernel) rfl (by decide)

private theorem lift4 : LGh 4 4084223 62748504 17 0 :=
  lchk_sound [] lsk_nil 4 4084223 62748504 17 0 (by decide +kernel) rfl (by decide)

private theorem lift5 : LGh 4 53094899 815730708 17 0 :=
  lchk_sound [] lsk_nil 4 53094899 815730708 17 0 (by decide +kernel) rfl (by decide)

private theorem lift6 : LGh 4 690233687 10604499360 17 0 :=
  lchk_sound [] lsk_nil 4 690233687 10604499360 17 0 (by decide +kernel) rfl (by decide)

private theorem lift7 : LGh 4 8973037931 137858491836 17 0 :=
  lchk_sound [] lsk_nil 4 8973037931 137858491836 17 0 (by decide +kernel) rfl (by decide)

private theorem lift8 : LGh 4 116649493103 1792160394024 17 0 :=
  lchk_sound [] lsk_nil 4 116649493103 1792160394024 17 0 (by decide +kernel) rfl (by decide)

private theorem lift9 : LGh 4 1516443410339 23298085122468 17 0 :=
  lchk_sound [] lsk_nil 4 1516443410339 23298085122468 17 0 (by decide +kernel) rfl (by decide)

private theorem lift10 : LGh 4 19713764334407 302875106592240 17 0 :=
  lchk_sound [] lsk_nil 4 19713764334407 302875106592240 17 0 (by decide +kernel) rfl (by decide)

private theorem lift11 : LGh 4 256278936347291 3937376385699276 17 0 :=
  lchk_sound [] lsk_nil 4 256278936347291 3937376385699276 17 0 (by decide +kernel) rfl (by decide)

private theorem lift12 : LGh 4 1573 24206 17 0 :=
  lchk_sound [] lsk_nil 4 1573 24206 17 0 (by decide +kernel) rfl (by decide)

private theorem lift13 : LGh 4 20449 316407 17 0 :=
  lchk_sound [] lsk_nil 4 20449 316407 17 0 (by decide +kernel) rfl (by decide)

private theorem lift14 : LGh 4 265837 4115020 17 0 :=
  lchk_sound [] lsk_nil 4 265837 4115020 17 0 (by decide +kernel) rfl (by decide)

private theorem lift15 : LGh 4 3455881 53496989 17 0 :=
  lchk_sound [] lsk_nil 4 3455881 53496989 17 0 (by decide +kernel) rfl (by decide)

private theorem lift16 : LGh 4 44926453 695462586 17 0 :=
  lchk_sound [] lsk_nil 4 44926453 695462586 17 0 (by decide +kernel) rfl (by decide)

private theorem lift17 : LGh 4 584043889 9041015347 17 0 :=
  lchk_sound [] lsk_nil 4 584043889 9041015347 17 0 (by decide +kernel) rfl (by decide)

private theorem lift18 : LGh 4 7592570557 117533201240 17 0 :=
  lchk_sound [] lsk_nil 4 7592570557 117533201240 17 0 (by decide +kernel) rfl (by decide)

private theorem lift19 : LGh 4 98703417241 1527931617849 17 0 :=
  lchk_sound [] lsk_nil 4 98703417241 1527931617849 17 0 (by decide +kernel) rfl (by decide)

private theorem lift20 : LGh 4 1283144424133 19863111033766 17 0 :=
  lchk_sound [] lsk_nil 4 1283144424133 19863111033766 17 0 (by decide +kernel) rfl (by decide)

private theorem lift21 : LGh 4 16680877513729 258220443440687 17 0 :=
  lchk_sound [] lsk_nil 4 16680877513729 258220443440687 17 0 (by decide +kernel) rfl (by decide)

private theorem lift22 : LGh 4 216851407678477 3356865764730660 17 0 :=
  lchk_sound [] lsk_nil 4 216851407678477 3356865764730660 17 0 (by decide +kernel) rfl (by decide)

private theorem lift23 : LGh 4 17303 266448 17 0 :=
  lchk_sound [] lsk_nil 4 17303 266448 17 0 (by decide +kernel) rfl (by decide)

private theorem lift24 : LGh 4 224939 3482856 17 0 :=
  lchk_sound [] lsk_nil 4 224939 3482856 17 0 (by decide +kernel) rfl (by decide)

private theorem lift25 : LGh 4 2924207 45296160 17 0 :=
  lchk_sound [] lsk_nil 4 2924207 45296160 17 0 (by decide +kernel) rfl (by decide)

private theorem lift26 : LGh 4 38014691 588869112 17 0 :=
  lchk_sound [] lsk_nil 4 38014691 588869112 17 0 (by decide +kernel) rfl (by decide)

private theorem lift27 : LGh 4 494190983 7655317488 17 0 :=
  lchk_sound [] lsk_nil 4 494190983 7655317488 17 0 (by decide +kernel) rfl (by decide)

private theorem lift28 : LGh 4 6424482779 99519146376 17 0 :=
  lchk_sound [] lsk_nil 4 6424482779 99519146376 17 0 (by decide +kernel) rfl (by decide)

private theorem lift29 : LGh 4 83518276127 1293748921920 17 0 :=
  lchk_sound [] lsk_nil 4 83518276127 1293748921920 17 0 (by decide +kernel) rfl (by decide)

private theorem lift30 : LGh 4 1085737589651 16818736003992 17 0 :=
  lchk_sound [] lsk_nil 4 1085737589651 16818736003992 17 0 (by decide +kernel) rfl (by decide)

private theorem lift31 : LGh 4 14114588665463 218643568070928 17 0 :=
  lchk_sound [] lsk_nil 4 14114588665463 218643568070928 17 0 (by decide +kernel) rfl (by decide)

private theorem lift32 : LGh 4 183489652651019 2842366384941096 17 0 :=
  lchk_sound [] lsk_nil 4 183489652651019 2842366384941096 17 0 (by decide +kernel) rfl (by decide)

private theorem lift33 : LGh 4 190333 2931110 17 0 :=
  lchk_sound [] lsk_nil 4 190333 2931110 17 0 (by decide +kernel) rfl (by decide)

private theorem lift34 : LGh 4 2474329 38313795 17 0 :=
  lchk_sound [] lsk_nil 4 2474329 38313795 17 0 (by decide +kernel) rfl (by decide)

private theorem lift35 : LGh 4 32166277 498288700 17 0 :=
  lchk_sound [] lsk_nil 4 32166277 498288700 17 0 (by decide +kernel) rfl (by decide)

private theorem lift36 : LGh 4 418161601 6477962465 17 0 :=
  lchk_sound [] lsk_nil 4 418161601 6477962465 17 0 (by decide +kernel) rfl (by decide)

private theorem lift37 : LGh 4 5436100813 84213721410 17 0 :=
  lchk_sound [] lsk_nil 4 5436100813 84213721410 17 0 (by decide +kernel) rfl (by decide)

private theorem lift38 : LGh 4 70669310569 1094778587695 17 0 :=
  lchk_sound [] lsk_nil 4 70669310569 1094778587695 17 0 (by decide +kernel) rfl (by decide)

private theorem lift39 : LGh 4 918701037397 14232121849400 17 0 :=
  lchk_sound [] lsk_nil 4 918701037397 14232121849400 17 0 (by decide +kernel) rfl (by decide)

private theorem lift40 : LGh 4 11943113486161 185017584251565 17 0 :=
  lchk_sound [] lsk_nil 4 11943113486161 185017584251565 17 0 (by decide +kernel) rfl (by decide)

private theorem lift41 : LGh 4 155260475320093 2405228595479710 17 0 :=
  lchk_sound [] lsk_nil 4 155260475320093 2405228595479710 17 0 (by decide +kernel) rfl (by decide)

private theorem lift42 : LGh 4 2093663 32242392 17 0 :=
  lchk_sound [] lsk_nil 4 2093663 32242392 17 0 (by decide +kernel) rfl (by decide)

private theorem lift43 : LGh 4 27217619 421454124 17 0 :=
  lchk_sound [] lsk_nil 4 27217619 421454124 17 0 (by decide +kernel) rfl (by decide)

private theorem lift44 : LGh 4 353829047 5481206640 17 0 :=
  lchk_sound [] lsk_nil 4 353829047 5481206640 17 0 (by decide +kernel) rfl (by decide)

private theorem lift45 : LGh 4 4599777611 71257989348 17 0 :=
  lchk_sound [] lsk_nil 4 4599777611 71257989348 17 0 (by decide +kernel) rfl (by decide)

private theorem lift46 : LGh 4 59797108943 926356164552 17 0 :=
  lchk_sound [] lsk_nil 4 59797108943 926356164552 17 0 (by decide +kernel) rfl (by decide)

private theorem lift47 : LGh 4 777362416259 12042632442204 17 0 :=
  lchk_sound [] lsk_nil 4 777362416259 12042632442204 17 0 (by decide +kernel) rfl (by decide)

private theorem lift48 : LGh 4 10105711411367 156554224051680 17 0 :=
  lchk_sound [] lsk_nil 4 10105711411367 156554224051680 17 0 (by decide +kernel) rfl (by decide)

private theorem lift49 : LGh 4 131374248347771 2035204914974868 17 0 :=
  lchk_sound [] lsk_nil 4 131374248347771 2035204914974868 17 0 (by decide +kernel) rfl (by decide)

private theorem lift50 : LGh 4 23030293 354666494 17 0 :=
  lchk_sound [] lsk_nil 4 23030293 354666494 17 0 (by decide +kernel) rfl (by decide)

private theorem lift51 : LGh 4 299393809 4635997743 17 0 :=
  lchk_sound [] lsk_nil 4 299393809 4635997743 17 0 (by decide +kernel) rfl (by decide)

private theorem lift52 : LGh 4 3892119517 60293303980 17 0 :=
  lchk_sound [] lsk_nil 4 3892119517 60293303980 17 0 (by decide +kernel) rfl (by decide)

private theorem lift53 : LGh 4 50597553721 783838285061 17 0 :=
  lchk_sound [] lsk_nil 4 50597553721 783838285061 17 0 (by decide +kernel) rfl (by decide)

private theorem lift54 : LGh 4 657768198373 10189923039114 17 0 :=
  lchk_sound [] lsk_nil 4 657768198373 10189923039114 17 0 (by decide +kernel) rfl (by decide)

private theorem lift55 : LGh 4 8550986578849 132469024841803 17 0 :=
  lchk_sound [] lsk_nil 4 8550986578849 132469024841803 17 0 (by decide +kernel) rfl (by decide)

private theorem lift56 : LGh 4 111162825525037 1722097348276760 17 0 :=
  lchk_sound [] lsk_nil 4 111162825525037 1722097348276760 17 0 (by decide +kernel) rfl (by decide)

private theorem lift57 : LGh 4 253333223 3901331616 17 0 :=
  lchk_sound [] lsk_nil 4 253333223 3901331616 17 0 (by decide +kernel) rfl (by decide)

private theorem lift58 : LGh 4 3293331899 50995977552 17 0 :=
  lchk_sound [] lsk_nil 4 3293331899 50995977552 17 0 (by decide +kernel) rfl (by decide)

private theorem lift59 : LGh 4 42813314687 663226374720 17 0 :=
  lchk_sound [] lsk_nil 4 42813314687 663226374720 17 0 (by decide +kernel) rfl (by decide)

private theorem lift60 : LGh 4 556573090931 8622221537904 17 0 :=
  lchk_sound [] lsk_nil 4 556573090931 8622221537904 17 0 (by decide +kernel) rfl (by decide)

private theorem lift61 : LGh 4 7235450182103 112089158659296 17 0 :=
  lchk_sound [] lsk_nil 4 7235450182103 112089158659296 17 0 (by decide +kernel) rfl (by decide)

private theorem lift62 : LGh 4 94060852367339 1457159341237392 17 0 :=
  lchk_sound [] lsk_nil 4 94060852367339 1457159341237392 17 0 (by decide +kernel) rfl (by decide)

private theorem lift63 : LGh 4 1222791080775407 18943071714752640 17 0 :=
  lchk_sound [] lsk_nil 4 1222791080775407 18943071714752640 17 0 (by decide +kernel) rfl (by decide)

private theorem lift64 : LGh 4 2786665453 42914647958 17 0 :=
  lchk_sound [] lsk_nil 4 2786665453 42914647958 17 0 (by decide +kernel) rfl (by decide)

private theorem lift65 : LGh 4 36226650889 560955755451 17 0 :=
  lchk_sound [] lsk_nil 4 36226650889 560955755451 17 0 (by decide +kernel) rfl (by decide)

private theorem lift66 : LGh 4 470946461557 7295490152860 17 0 :=
  lchk_sound [] lsk_nil 4 470946461557 7295490152860 17 0 (by decide +kernel) rfl (by decide)

private theorem lift67 : LGh 4 6122304000241 94844437319177 17 0 :=
  lchk_sound [] lsk_nil 4 6122304000241 94844437319177 17 0 (by decide +kernel) rfl (by decide)

private theorem lift68 : LGh 4 79589952003133 1232980750481298 17 0 :=
  lchk_sound [] lsk_nil 4 79589952003133 1232980750481298 17 0 (by decide +kernel) rfl (by decide)

private theorem lift69 : LGh 4 1034669376040729 16028752821588871 17 0 :=
  lchk_sound [] lsk_nil 4 1034669376040729 16028752821588871 17 0 (by decide +kernel) rfl (by decide)

private theorem lift70 : LGh 4 30653319983 472061127720 17 0 :=
  lchk_sound [] lsk_nil 4 30653319983 472061127720 17 0 (by decide +kernel) rfl (by decide)

private theorem lift71 : LGh 4 398493159779 6170513312340 17 0 :=
  lchk_sound [] lsk_nil 4 398493159779 6170513312340 17 0 (by decide +kernel) rfl (by decide)

private theorem lift72 : LGh 4 5180411077127 80250391712400 17 0 :=
  lchk_sound [] lsk_nil 4 5180411077127 80250391712400 17 0 (by decide +kernel) rfl (by decide)

private theorem lift73 : LGh 4 67345344002651 1043288810913180 17 0 :=
  lchk_sound [] lsk_nil 4 67345344002651 1043288810913180 17 0 (by decide +kernel) rfl (by decide)

private theorem lift74 : LGh 4 875489472034463 13562788260523320 17 0 :=
  lchk_sound [] lsk_nil 4 875489472034463 13562788260523320 17 0 (by decide +kernel) rfl (by decide)

private theorem lift75 : LGh 4 337186519813 5192672405102 17 0 :=
  lchk_sound [] lsk_nil 4 337186519813 5192672405102 17 0 (by decide +kernel) rfl (by decide)

private theorem lift76 : LGh 4 4383424757569 67875646438119 17 0 :=
  lchk_sound [] lsk_nil 4 4383424757569 67875646438119 17 0 (by decide +kernel) rfl (by decide)

private theorem lift77 : LGh 4 56984521848397 882754308867340 17 0 :=
  lchk_sound [] lsk_nil 4 56984521848397 882754308867340 17 0 (by decide +kernel) rfl (by decide)

private theorem lift78 : LGh 4 740798784029161 11476176920447213 17 0 :=
  lchk_sound [] lsk_nil 4 740798784029161 11476176920447213 17 0 (by decide +kernel) rfl (by decide)

private theorem lift79 : LGh 4 3709051717943 57119396456304 17 0 :=
  lchk_sound [] lsk_nil 4 3709051717943 57119396456304 17 0 (by decide +kernel) rfl (by decide)

private theorem lift80 : LGh 4 48217672333259 746632110821688 17 0 :=
  lchk_sound [] lsk_nil 4 48217672333259 746632110821688 17 0 (by decide +kernel) rfl (by decide)

private theorem lift81 : LGh 4 626829740332367 9710297397571680 17 0 :=
  lchk_sound [] lsk_nil 4 626829740332367 9710297397571680 17 0 (by decide +kernel) rfl (by decide)

private theorem lift82 : LGh 4 40799568897373 628313361019526 17 0 :=
  lchk_sound [] lsk_nil 4 40799568897373 628313361019526 17 0 (by decide +kernel) rfl (by decide)

private theorem lift83 : LGh 4 530394395665849 8212953219040947 17 0 :=
  lchk_sound [] lsk_nil 4 530394395665849 8212953219040947 17 0 (by decide +kernel) rfl (by decide)

private theorem lift84 : LGh 4 448795257871103 6911446971214968 17 0 :=
  lchk_sound [] lsk_nil 4 448795257871103 6911446971214968 17 0 (by decide +kernel) rfl (by decide)

private theorem lift85 : LGh 4 429 6720 17 0 :=
  lchk_sound [] lsk_nil 4 429 6720 17 0 (by decide +kernel) rfl (by decide)

private theorem lift86 : LGh 4 5577 87840 17 0 :=
  lchk_sound [] lsk_nil 4 5577 87840 17 0 (by decide +kernel) rfl (by decide)

private theorem lift87 : LGh 4 72501 1142400 17 0 :=
  lchk_sound [] lsk_nil 4 72501 1142400 17 0 (by decide +kernel) rfl (by decide)

private theorem lift88 : LGh 4 942513 14851680 17 0 :=
  lchk_sound [] lsk_nil 4 942513 14851680 17 0 (by decide +kernel) rfl (by decide)

private theorem lift89 : LGh 4 12252669 193072320 17 0 :=
  lchk_sound [] lsk_nil 4 12252669 193072320 17 0 (by decide +kernel) rfl (by decide)

private theorem lift90 : LGh 4 159284697 2509940640 17 0 :=
  lchk_sound [] lsk_nil 4 159284697 2509940640 17 0 (by decide +kernel) rfl (by decide)

private theorem lift91 : LGh 4 2070701061 32629228800 17 0 :=
  lchk_sound [] lsk_nil 4 2070701061 32629228800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift92 : LGh 4 26919113793 424179974880 17 0 :=
  lchk_sound [] lsk_nil 4 26919113793 424179974880 17 0 (by decide +kernel) rfl (by decide)

private theorem lift93 : LGh 4 349948479309 5514339673920 17 0 :=
  lchk_sound [] lsk_nil 4 349948479309 5514339673920 17 0 (by decide +kernel) rfl (by decide)

private theorem lift94 : LGh 4 4549330231017 71686415761440 17 0 :=
  lchk_sound [] lsk_nil 4 4549330231017 71686415761440 17 0 (by decide +kernel) rfl (by decide)

private theorem lift95 : LGh 4 59141293003221 931923404899200 17 0 :=
  lchk_sound [] lsk_nil 4 59141293003221 931923404899200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift96 : LGh 4 768836809041873 12115004263690080 17 0 :=
  lchk_sound [] lsk_nil 4 768836809041873 12115004263690080 17 0 (by decide +kernel) rfl (by decide)

private theorem lift97 : LGh 4 4719 74480 17 0 :=
  lchk_sound [] lsk_nil 4 4719 74480 17 0 (by decide +kernel) rfl (by decide)

private theorem lift98 : LGh 4 61347 973560 17 0 :=
  lchk_sound [] lsk_nil 4 61347 973560 17 0 (by decide +kernel) rfl (by decide)

private theorem lift99 : LGh 4 797511 12661600 17 0 :=
  lchk_sound [] lsk_nil 4 797511 12661600 17 0 (by decide +kernel) rfl (by decide)

private theorem lift100 : LGh 4 10367643 164606120 17 0 :=
  lchk_sound [] lsk_nil 4 10367643 164606120 17 0 (by decide +kernel) rfl (by decide)

private theorem lift101 : LGh 4 134779359 2139884880 17 0 :=
  lchk_sound [] lsk_nil 4 134779359 2139884880 17 0 (by decide +kernel) rfl (by decide)

private theorem lift102 : LGh 4 1752131667 27818508760 17 0 :=
  lchk_sound [] lsk_nil 4 1752131667 27818508760 17 0 (by decide +kernel) rfl (by decide)

private theorem lift103 : LGh 4 22777711671 361640619200 17 0 :=
  lchk_sound [] lsk_nil 4 22777711671 361640619200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift104 : LGh 4 296110251723 4701328054920 17 0 :=
  lchk_sound [] lsk_nil 4 296110251723 4701328054920 17 0 (by decide +kernel) rfl (by decide)

private theorem lift105 : LGh 4 3849433272399 61117264719280 17 0 :=
  lchk_sound [] lsk_nil 4 3849433272399 61117264719280 17 0 (by decide +kernel) rfl (by decide)

private theorem lift106 : LGh 4 50042632541187 794524441355960 17 0 :=
  lchk_sound [] lsk_nil 4 50042632541187 794524441355960 17 0 (by decide +kernel) rfl (by decide)

private theorem lift107 : LGh 4 650554223035431 10328817737632800 17 0 :=
  lchk_sound [] lsk_nil 4 650554223035431 10328817737632800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift108 : LGh 4 51909 819840 17 0 :=
  lchk_sound [] lsk_nil 4 51909 819840 17 0 (by decide +kernel) rfl (by decide)

private theorem lift109 : LGh 4 674817 10716480 17 0 :=
  lchk_sound [] lsk_nil 4 674817 10716480 17 0 (by decide +kernel) rfl (by decide)

private theorem lift110 : LGh 4 8772621 139372800 17 0 :=
  lchk_sound [] lsk_nil 4 8772621 139372800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift111 : LGh 4 114044073 1811904960 17 0 :=
  lchk_sound [] lsk_nil 4 114044073 1811904960 17 0 (by decide +kernel) rfl (by decide)

private theorem lift112 : LGh 4 1482572949 23554823040 17 0 :=
  lchk_sound [] lsk_nil 4 1482572949 23554823040 17 0 (by decide +kernel) rfl (by decide)

private theorem lift113 : LGh 4 19273448337 306212758080 17 0 :=
  lchk_sound [] lsk_nil 4 19273448337 306212758080 17 0 (by decide +kernel) rfl (by decide)

private theorem lift114 : LGh 4 250554828381 3980765913600 17 0 :=
  lchk_sound [] lsk_nil 4 250554828381 3980765913600 17 0 (by decide +kernel) rfl (by decide)

private theorem lift115 : LGh 4 3257212768953 51749956935360 17 0 :=
  lchk_sound [] lsk_nil 4 3257212768953 51749956935360 17 0 (by decide +kernel) rfl (by decide)

private theorem lift116 : LGh 4 42343765996389 672749440218240 17 0 :=
  lchk_sound [] lsk_nil 4 42343765996389 672749440218240 17 0 (by decide +kernel) rfl (by decide)

private theorem lift117 : LGh 4 550468957953057 8745742722895680 17 0 :=
  lchk_sound [] lsk_nil 4 550468957953057 8745742722895680 17 0 (by decide +kernel) rfl (by decide)

private theorem lift118 : LGh 4 570999 9018800 17 0 :=
  lchk_sound [] lsk_nil 4 570999 9018800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift119 : LGh 4 7422987 117888600 17 0 :=
  lchk_sound [] lsk_nil 4 7422987 117888600 17 0 (by decide +kernel) rfl (by decide)

private theorem lift120 : LGh 4 96498831 1533196000 17 0 :=
  lchk_sound [] lsk_nil 4 96498831 1533196000 17 0 (by decide +kernel) rfl (by decide)

private theorem lift121 : LGh 4 1254484803 19932192200 17 0 :=
  lchk_sound [] lsk_nil 4 1254484803 19932192200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift122 : LGh 4 16308302439 259119142800 17 0 :=
  lchk_sound [] lsk_nil 4 16308302439 259119142800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift123 : LGh 4 212007931707 3368549500600 17 0 :=
  lchk_sound [] lsk_nil 4 212007931707 3368549500600 17 0 (by decide +kernel) rfl (by decide)

private theorem lift124 : LGh 4 2756103112191 43791144152000 17 0 :=
  lchk_sound [] lsk_nil 4 2756103112191 43791144152000 17 0 (by decide +kernel) rfl (by decide)

private theorem lift125 : LGh 4 35829340458483 569284874620200 17 0 :=
  lchk_sound [] lsk_nil 4 35829340458483 569284874620200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift126 : LGh 4 465781425960279 7400703370706800 17 0 :=
  lchk_sound [] lsk_nil 4 465781425960279 7400703370706800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift127 : LGh 4 6280989 99207360 17 0 :=
  lchk_sound [] lsk_nil 4 6280989 99207360 17 0 (by decide +kernel) rfl (by decide)

private theorem lift128 : LGh 4 81652857 1296781920 17 0 :=
  lchk_sound [] lsk_nil 4 81652857 1296781920 17 0 (by decide +kernel) rfl (by decide)

private theorem lift129 : LGh 4 1061487141 16865251200 17 0 :=
  lchk_sound [] lsk_nil 4 1061487141 16865251200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift130 : LGh 4 13799332833 219255351840 17 0 :=
  lchk_sound [] lsk_nil 4 13799332833 219255351840 17 0 (by decide +kernel) rfl (by decide)

private theorem lift131 : LGh 4 179391326829 2850326660160 17 0 :=
  lchk_sound [] lsk_nil 4 179391326829 2850326660160 17 0 (by decide +kernel) rfl (by decide)

private theorem lift132 : LGh 4 2332087248777 37054253668320 17 0 :=
  lchk_sound [] lsk_nil 4 2332087248777 37054253668320 17 0 (by decide +kernel) rfl (by decide)

private theorem lift133 : LGh 4 30317134234101 481705304774400 17 0 :=
  lchk_sound [] lsk_nil 4 30317134234101 481705304774400 17 0 (by decide +kernel) rfl (by decide)

private theorem lift134 : LGh 4 394122745043313 6262168969153440 17 0 :=
  lchk_sound [] lsk_nil 4 394122745043313 6262168969153440 17 0 (by decide +kernel) rfl (by decide)

private theorem lift135 : LGh 4 69090879 1091281520 17 0 :=
  lchk_sound [] lsk_nil 4 69090879 1091281520 17 0 (by decide +kernel) rfl (by decide)

private theorem lift136 : LGh 4 898181427 14264608440 17 0 :=
  lchk_sound [] lsk_nil 4 898181427 14264608440 17 0 (by decide +kernel) rfl (by decide)

private theorem lift137 : LGh 4 11676358551 185517858400 17 0 :=
  lchk_sound [] lsk_nil 4 11676358551 185517858400 17 0 (by decide +kernel) rfl (by decide)

private theorem lift138 : LGh 4 151792661163 2411810107880 17 0 :=
  lchk_sound [] lsk_nil 4 151792661163 2411810107880 17 0 (by decide +kernel) rfl (by decide)

private theorem lift139 : LGh 4 1973304595119 31353609351120 17 0 :=
  lchk_sound [] lsk_nil 4 1973304595119 31353609351120 17 0 (by decide +kernel) rfl (by decide)

private theorem lift140 : LGh 4 25652959736547 407596999513240 17 0 :=
  lchk_sound [] lsk_nil 4 25652959736547 407596999513240 17 0 (by decide +kernel) rfl (by decide)

private theorem lift141 : LGh 4 333488476575111 5298761071620800 17 0 :=
  lchk_sound [] lsk_nil 4 333488476575111 5298761071620800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift142 : LGh 4 759999669 12004097280 17 0 :=
  lchk_sound [] lsk_nil 4 759999669 12004097280 17 0 (by decide +kernel) rfl (by decide)

private theorem lift143 : LGh 4 9879995697 156910700160 17 0 :=
  lchk_sound [] lsk_nil 4 9879995697 156910700160 17 0 (by decide +kernel) rfl (by decide)

private theorem lift144 : LGh 4 128439944061 2040696537600 17 0 :=
  lchk_sound [] lsk_nil 4 128439944061 2040696537600 17 0 (by decide +kernel) rfl (by decide)

private theorem lift145 : LGh 4 1669719272793 26529912424320 17 0 :=
  lchk_sound [] lsk_nil 4 1669719272793 26529912424320 17 0 (by decide +kernel) rfl (by decide)

private theorem lift146 : LGh 4 21706350546309 344889718951680 17 0 :=
  lchk_sound [] lsk_nil 4 21706350546309 344889718951680 17 0 (by decide +kernel) rfl (by decide)

private theorem lift147 : LGh 4 282182557102017 4483567203807360 17 0 :=
  lchk_sound [] lsk_nil 4 282182557102017 4483567203807360 17 0 (by decide +kernel) rfl (by decide)

private theorem lift148 : LGh 4 8359996359 132045070640 17 0 :=
  lchk_sound [] lsk_nil 4 8359996359 132045070640 17 0 (by decide +kernel) rfl (by decide)

private theorem lift149 : LGh 4 108679952667 1726017709080 17 0 :=
  lchk_sound [] lsk_nil 4 108679952667 1726017709080 17 0 (by decide +kernel) rfl (by decide)

private theorem lift150 : LGh 4 1412839384671 22447662008800 17 0 :=
  lchk_sound [] lsk_nil 4 1412839384671 22447662008800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift151 : LGh 4 18366912000723 291829037905160 17 0 :=
  lchk_sound [] lsk_nil 4 18366912000723 291829037905160 17 0 (by decide +kernel) rfl (by decide)

private theorem lift152 : LGh 4 238769856009399 3793786924557840 17 0 :=
  lchk_sound [] lsk_nil 4 238769856009399 3793786924557840 17 0 (by decide +kernel) rfl (by decide)

private theorem lift153 : LGh 4 91959959949 1452495777600 17 0 :=
  lchk_sound [] lsk_nil 4 91959959949 1452495777600 17 0 (by decide +kernel) rfl (by decide)

private theorem lift154 : LGh 4 1195479479337 18986194807200 17 0 :=
  lchk_sound [] lsk_nil 4 1195479479337 18986194807200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift155 : LGh 4 15541233231381 246924282192000 17 0 :=
  lchk_sound [] lsk_nil 4 15541233231381 246924282192000 17 0 (by decide +kernel) rfl (by decide)

private theorem lift156 : LGh 4 202036032007953 3210119418194400 17 0 :=
  lchk_sound [] lsk_nil 4 202036032007953 3210119418194400 17 0 (by decide +kernel) rfl (by decide)

private theorem lift157 : LGh 4 1011559559439 15977453554160 17 0 :=
  lchk_sound [] lsk_nil 4 1011559559439 15977453554160 17 0 (by decide +kernel) rfl (by decide)

private theorem lift158 : LGh 4 13150274272707 208848142886520 17 0 :=
  lchk_sound [] lsk_nil 4 13150274272707 208848142886520 17 0 (by decide +kernel) rfl (by decide)

private theorem lift159 : LGh 4 170953565545191 2716167104207200 17 0 :=
  lchk_sound [] lsk_nil 4 170953565545191 2716167104207200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift160 : LGh 4 11127155153829 175751989096320 17 0 :=
  lchk_sound [] lsk_nil 4 11127155153829 175751989096320 17 0 (by decide +kernel) rfl (by decide)

private theorem lift161 : LGh 4 144653016999777 2297329571759040 17 0 :=
  lchk_sound [] lsk_nil 4 144653016999777 2297329571759040 17 0 (by decide +kernel) rfl (by decide)

private theorem lift162 : LGh 4 122398706692119 1933271880060080 17 0 :=
  lchk_sound [] lsk_nil 4 122398706692119 1933271880060080 17 0 (by decide +kernel) rfl (by decide)

private theorem lift163 : LGh 4 561 8640 17 0 :=
  lchk_sound [] lsk_nil 4 561 8640 17 0 (by decide +kernel) rfl (by decide)

private theorem lift164 : LGh 4 9537 147360 17 0 :=
  lchk_sound [] lsk_nil 4 9537 147360 17 0 (by decide +kernel) rfl (by decide)

private theorem lift165 : LGh 4 162129 2505600 17 0 :=
  lchk_sound [] lsk_nil 4 162129 2505600 17 0 (by decide +kernel) rfl (by decide)

private theorem lift166 : LGh 4 2756193 42595680 17 0 :=
  lchk_sound [] lsk_nil 4 2756193 42595680 17 0 (by decide +kernel) rfl (by decide)

private theorem lift167 : LGh 4 46855281 724127040 17 0 :=
  lchk_sound [] lsk_nil 4 46855281 724127040 17 0 (by decide +kernel) rfl (by decide)

private theorem lift168 : LGh 4 796539777 12310160160 17 0 :=
  lchk_sound [] lsk_nil 4 796539777 12310160160 17 0 (by decide +kernel) rfl (by decide)

private theorem lift169 : LGh 4 13541176209 209272723200 17 0 :=
  lchk_sound [] lsk_nil 4 13541176209 209272723200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift170 : LGh 4 230199995553 3557636294880 17 0 :=
  lchk_sound [] lsk_nil 4 230199995553 3557636294880 17 0 (by decide +kernel) rfl (by decide)

private theorem lift171 : LGh 4 3913399924401 60479817013440 17 0 :=
  lchk_sound [] lsk_nil 4 3913399924401 60479817013440 17 0 (by decide +kernel) rfl (by decide)

private theorem lift172 : LGh 4 66527798714817 1028156889228960 17 0 :=
  lchk_sound [] lsk_nil 4 66527798714817 1028156889228960 17 0 (by decide +kernel) rfl (by decide)

private theorem lift173 : LGh 4 1130972578151889 17478667116892800 17 0 :=
  lchk_sound [] lsk_nil 4 1130972578151889 17478667116892800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift174 : LGh 4 6171 95760 17 0 :=
  lchk_sound [] lsk_nil 4 6171 95760 17 0 (by decide +kernel) rfl (by decide)

private theorem lift175 : LGh 4 104907 1633240 17 0 :=
  lchk_sound [] lsk_nil 4 104907 1633240 17 0 (by decide +kernel) rfl (by decide)

private theorem lift176 : LGh 4 1783419 27770400 17 0 :=
  lchk_sound [] lsk_nil 4 1783419 27770400 17 0 (by decide +kernel) rfl (by decide)

private theorem lift177 : LGh 4 30318123 472102120 17 0 :=
  lchk_sound [] lsk_nil 4 30318123 472102120 17 0 (by decide +kernel) rfl (by decide)

private theorem lift178 : LGh 4 515408091 8025741360 17 0 :=
  lchk_sound [] lsk_nil 4 515408091 8025741360 17 0 (by decide +kernel) rfl (by decide)

private theorem lift179 : LGh 4 8761937547 136437608440 17 0 :=
  lchk_sound [] lsk_nil 4 8761937547 136437608440 17 0 (by decide +kernel) rfl (by decide)

private theorem lift180 : LGh 4 148952938299 2319439348800 17 0 :=
  lchk_sound [] lsk_nil 4 148952938299 2319439348800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift181 : LGh 4 2532199951083 39430468934920 17 0 :=
  lchk_sound [] lsk_nil 4 2532199951083 39430468934920 17 0 (by decide +kernel) rfl (by decide)

private theorem lift182 : LGh 4 43047399168411 670317971898960 17 0 :=
  lchk_sound [] lsk_nil 4 43047399168411 670317971898960 17 0 (by decide +kernel) rfl (by decide)

private theorem lift183 : LGh 4 731805785862987 11395405522287640 17 0 :=
  lchk_sound [] lsk_nil 4 731805785862987 11395405522287640 17 0 (by decide +kernel) rfl (by decide)

private theorem lift184 : LGh 4 67881 1054080 17 0 :=
  lchk_sound [] lsk_nil 4 67881 1054080 17 0 (by decide +kernel) rfl (by decide)

private theorem lift185 : LGh 4 1153977 17977920 17 0 :=
  lchk_sound [] lsk_nil 4 1153977 17977920 17 0 (by decide +kernel) rfl (by decide)

private theorem lift186 : LGh 4 19617609 305683200 17 0 :=
  lchk_sound [] lsk_nil 4 19617609 305683200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift187 : LGh 4 333499353 5196672960 17 0 :=
  lchk_sound [] lsk_nil 4 333499353 5196672960 17 0 (by decide +kernel) rfl (by decide)

private theorem lift188 : LGh 4 5669489001 88343498880 17 0 :=
  lchk_sound [] lsk_nil 4 5669489001 88343498880 17 0 (by decide +kernel) rfl (by decide)

private theorem lift189 : LGh 4 96381313017 1501839539520 17 0 :=
  lchk_sound [] lsk_nil 4 96381313017 1501839539520 17 0 (by decide +kernel) rfl (by decide)

private theorem lift190 : LGh 4 1638482321289 25531272230400 17 0 :=
  lchk_sound [] lsk_nil 4 1638482321289 25531272230400 17 0 (by decide +kernel) rfl (by decide)

private theorem lift191 : LGh 4 27854199461913 434031627975360 17 0 :=
  lchk_sound [] lsk_nil 4 27854199461913 434031627975360 17 0 (by decide +kernel) rfl (by decide)

private theorem lift192 : LGh 4 473521390852521 7378537675639680 17 0 :=
  lchk_sound [] lsk_nil 4 473521390852521 7378537675639680 17 0 (by decide +kernel) rfl (by decide)

private theorem lift193 : LGh 4 746691 11595600 17 0 :=
  lchk_sound [] lsk_nil 4 746691 11595600 17 0 (by decide +kernel) rfl (by decide)

private theorem lift194 : LGh 4 12693747 197769400 17 0 :=
  lchk_sound [] lsk_nil 4 12693747 197769400 17 0 (by decide +kernel) rfl (by decide)

private theorem lift195 : LGh 4 215793699 3362724000 17 0 :=
  lchk_sound [] lsk_nil 4 215793699 3362724000 17 0 (by decide +kernel) rfl (by decide)

private theorem lift196 : LGh 4 3668492883 57166952200 17 0 :=
  lchk_sound [] lsk_nil 4 3668492883 57166952200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift197 : LGh 4 62364379011 971838831600 17 0 :=
  lchk_sound [] lsk_nil 4 62364379011 971838831600 17 0 (by decide +kernel) rfl (by decide)

private theorem lift198 : LGh 4 1060194443187 16521260781400 17 0 :=
  lchk_sound [] lsk_nil 4 1060194443187 16521260781400 17 0 (by decide +kernel) rfl (by decide)

private theorem lift199 : LGh 4 18023305534179 280861433928000 17 0 :=
  lchk_sound [] lsk_nil 4 18023305534179 280861433928000 17 0 (by decide +kernel) rfl (by decide)

private theorem lift200 : LGh 4 306396194081043 4774644377420200 17 0 :=
  lchk_sound [] lsk_nil 4 306396194081043 4774644377420200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift201 : LGh 4 8213601 127552320 17 0 :=
  lchk_sound [] lsk_nil 4 8213601 127552320 17 0 (by decide +kernel) rfl (by decide)

private theorem lift202 : LGh 4 139631217 2175475680 17 0 :=
  lchk_sound [] lsk_nil 4 139631217 2175475680 17 0 (by decide +kernel) rfl (by decide)

private theorem lift203 : LGh 4 2373730689 36990172800 17 0 :=
  lchk_sound [] lsk_nil 4 2373730689 36990172800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift204 : LGh 4 40353421713 628840023840 17 0 :=
  lchk_sound [] lsk_nil 4 40353421713 628840023840 17 0 (by decide +kernel) rfl (by decide)

private theorem lift205 : LGh 4 686008169121 10690287491520 17 0 :=
  lchk_sound [] lsk_nil 4 686008169121 10690287491520 17 0 (by decide +kernel) rfl (by decide)

private theorem lift206 : LGh 4 11662138875057 181734894442080 17 0 :=
  lchk_sound [] lsk_nil 4 11662138875057 181734894442080 17 0 (by decide +kernel) rfl (by decide)

private theorem lift207 : LGh 4 198256360875969 3089493212601600 17 0 :=
  lchk_sound [] lsk_nil 4 198256360875969 3089493212601600 17 0 (by decide +kernel) rfl (by decide)

private theorem lift208 : LGh 4 90349611 1403076240 17 0 :=
  lchk_sound [] lsk_nil 4 90349611 1403076240 17 0 (by decide +kernel) rfl (by decide)

private theorem lift209 : LGh 4 1535943387 23930244760 17 0 :=
  lchk_sound [] lsk_nil 4 1535943387 23930244760 17 0 (by decide +kernel) rfl (by decide)

private theorem lift210 : LGh 4 26111037579 406892109600 17 0 :=
  lchk_sound [] lsk_nil 4 26111037579 406892109600 17 0 (by decide +kernel) rfl (by decide)

private theorem lift211 : LGh 4 443887638843 6917243811880 17 0 :=
  lchk_sound [] lsk_nil 4 443887638843 6917243811880 17 0 (by decide +kernel) rfl (by decide)

private theorem lift212 : LGh 4 7546089860331 117593222750640 17 0 :=
  lchk_sound [] lsk_nil 4 7546089860331 117593222750640 17 0 (by decide +kernel) rfl (by decide)

private theorem lift213 : LGh 4 128283527625627 1999084864709560 17 0 :=
  lchk_sound [] lsk_nil 4 128283527625627 1999084864709560 17 0 (by decide +kernel) rfl (by decide)

private theorem lift214 : LGh 4 993845721 15433839360 17 0 :=
  lchk_sound [] lsk_nil 4 993845721 15433839360 17 0 (by decide +kernel) rfl (by decide)

private theorem lift215 : LGh 4 16895377257 263232704640 17 0 :=
  lchk_sound [] lsk_nil 4 16895377257 263232704640 17 0 (by decide +kernel) rfl (by decide)

private theorem lift216 : LGh 4 287221413369 4475813414400 17 0 :=
  lchk_sound [] lsk_nil 4 287221413369 4475813414400 17 0 (by decide +kernel) rfl (by decide)

private theorem lift217 : LGh 4 4882764027273 76089685480320 17 0 :=
  lchk_sound [] lsk_nil 4 4882764027273 76089685480320 17 0 (by decide +kernel) rfl (by decide)

private theorem lift218 : LGh 4 83006988463641 1293525510600960 17 0 :=
  lchk_sound [] lsk_nil 4 83006988463641 1293525510600960 17 0 (by decide +kernel) rfl (by decide)

private theorem lift219 : LGh 4 10932302931 169772233680 17 0 :=
  lchk_sound [] lsk_nil 4 10932302931 169772233680 17 0 (by decide +kernel) rfl (by decide)

private theorem lift220 : LGh 4 185849149827 2895559763320 17 0 :=
  lchk_sound [] lsk_nil 4 185849149827 2895559763320 17 0 (by decide +kernel) rfl (by decide)

private theorem lift221 : LGh 4 3159435547059 49233947767200 17 0 :=
  lchk_sound [] lsk_nil 4 3159435547059 49233947767200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift222 : LGh 4 53710404300003 836986543833160 17 0 :=
  lchk_sound [] lsk_nil 4 53710404300003 836986543833160 17 0 (by decide +kernel) rfl (by decide)

private theorem lift223 : LGh 4 913076873100051 14228780676954480 17 0 :=
  lchk_sound [] lsk_nil 4 913076873100051 14228780676954480 17 0 (by decide +kernel) rfl (by decide)

private theorem lift224 : LGh 4 120255332241 1867494571200 17 0 :=
  lchk_sound [] lsk_nil 4 120255332241 1867494571200 17 0 (by decide +kernel) rfl (by decide)

private theorem lift225 : LGh 4 2044340648097 31851157408800 17 0 :=
  lchk_sound [] lsk_nil 4 2044340648097 31851157408800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift226 : LGh 4 34753791017649 541573425648000 17 0 :=
  lchk_sound [] lsk_nil 4 34753791017649 541573425648000 17 0 (by decide +kernel) rfl (by decide)

private theorem lift227 : LGh 4 590814447300033 9206851985714400 17 0 :=
  lchk_sound [] lsk_nil 4 590814447300033 9206851985714400 17 0 (by decide +kernel) rfl (by decide)

private theorem lift228 : LGh 4 1322808654651 20542440283920 17 0 :=
  lchk_sound [] lsk_nil 4 1322808654651 20542440283920 17 0 (by decide +kernel) rfl (by decide)

private theorem lift229 : LGh 4 22487747129067 350362731509080 17 0 :=
  lchk_sound [] lsk_nil 4 22487747129067 350362731509080 17 0 (by decide +kernel) rfl (by decide)

private theorem lift230 : LGh 4 382291701194139 5957307682336800 17 0 :=
  lchk_sound [] lsk_nil 4 382291701194139 5957307682336800 17 0 (by decide +kernel) rfl (by decide)

private theorem lift231 : LGh 4 14550895201161 225966843123840 17 0 :=
  lchk_sound [] lsk_nil 4 14550895201161 225966843123840 17 0 (by decide +kernel) rfl (by decide)

private theorem lift232 : LGh 4 247365218419737 3853990046612160 17 0 :=
  lchk_sound [] lsk_nil 4 247365218419737 3853990046612160 17 0 (by decide +kernel) rfl (by decide)

private theorem lift233 : LGh 4 160059847212771 2485635274362960 17 0 :=
  lchk_sound [] lsk_nil 4 160059847212771 2485635274362960 17 0 (by decide +kernel) rfl (by decide)

private theorem seeds_2_13_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 1 b < NB) : Seed 2 13 1 b := by
  have hmax : b ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 1 13))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 143) (s := 2184) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift0
  · exact seed_of_checks (u := 1859) (s := 28548) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift1
  · exact seed_of_checks (u := 24167) (s := 371280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift2
  · exact seed_of_checks (u := 314171) (s := 4826796) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift3
  · exact seed_of_checks (u := 4084223) (s := 62748504) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift4
  · exact seed_of_checks (u := 53094899) (s := 815730708) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift5
  · exact seed_of_checks (u := 690233687) (s := 10604499360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift6
  · exact seed_of_checks (u := 8973037931) (s := 137858491836) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift7
  · exact seed_of_checks (u := 116649493103) (s := 1792160394024) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift8
  · exact seed_of_checks (u := 1516443410339) (s := 23298085122468) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift9
  · exact seed_of_checks (u := 19713764334407) (s := 302875106592240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift10
  · exact seed_of_checks (u := 256278936347291) (s := 3937376385699276) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift11

private theorem seeds_2_13_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 2 b < NB) : Seed 2 13 2 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 2 12))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1573) (s := 24206) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift12
  · exact seed_of_checks (u := 20449) (s := 316407) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift13
  · exact seed_of_checks (u := 265837) (s := 4115020) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift14
  · exact seed_of_checks (u := 3455881) (s := 53496989) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift15
  · exact seed_of_checks (u := 44926453) (s := 695462586) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift16
  · exact seed_of_checks (u := 584043889) (s := 9041015347) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift17
  · exact seed_of_checks (u := 7592570557) (s := 117533201240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift18
  · exact seed_of_checks (u := 98703417241) (s := 1527931617849) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift19
  · exact seed_of_checks (u := 1283144424133) (s := 19863111033766) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift20
  · exact seed_of_checks (u := 16680877513729) (s := 258220443440687) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift21
  · exact seed_of_checks (u := 216851407678477) (s := 3356865764730660) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift22

private theorem seeds_2_13_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 3 b < NB) : Seed 2 13 3 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 3 11))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 17303) (s := 266448) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift23
  · exact seed_of_checks (u := 224939) (s := 3482856) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift24
  · exact seed_of_checks (u := 2924207) (s := 45296160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift25
  · exact seed_of_checks (u := 38014691) (s := 588869112) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift26
  · exact seed_of_checks (u := 494190983) (s := 7655317488) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift27
  · exact seed_of_checks (u := 6424482779) (s := 99519146376) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift28
  · exact seed_of_checks (u := 83518276127) (s := 1293748921920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift29
  · exact seed_of_checks (u := 1085737589651) (s := 16818736003992) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift30
  · exact seed_of_checks (u := 14114588665463) (s := 218643568070928) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift31
  · exact seed_of_checks (u := 183489652651019) (s := 2842366384941096) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift32

private theorem seeds_2_13_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 4 b < NB) : Seed 2 13 4 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 4 10))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 190333) (s := 2931110) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift33
  · exact seed_of_checks (u := 2474329) (s := 38313795) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift34
  · exact seed_of_checks (u := 32166277) (s := 498288700) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift35
  · exact seed_of_checks (u := 418161601) (s := 6477962465) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift36
  · exact seed_of_checks (u := 5436100813) (s := 84213721410) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift37
  · exact seed_of_checks (u := 70669310569) (s := 1094778587695) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift38
  · exact seed_of_checks (u := 918701037397) (s := 14232121849400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift39
  · exact seed_of_checks (u := 11943113486161) (s := 185017584251565) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift40
  · exact seed_of_checks (u := 155260475320093) (s := 2405228595479710) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift41

private theorem seeds_2_13_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 5 b < NB) : Seed 2 13 5 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 5 9))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2093663) (s := 32242392) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift42
  · exact seed_of_checks (u := 27217619) (s := 421454124) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift43
  · exact seed_of_checks (u := 353829047) (s := 5481206640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift44
  · exact seed_of_checks (u := 4599777611) (s := 71257989348) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift45
  · exact seed_of_checks (u := 59797108943) (s := 926356164552) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift46
  · exact seed_of_checks (u := 777362416259) (s := 12042632442204) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift47
  · exact seed_of_checks (u := 10105711411367) (s := 156554224051680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift48
  · exact seed_of_checks (u := 131374248347771) (s := 2035204914974868) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift49

private theorem seeds_2_13_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 6 b < NB) : Seed 2 13 6 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 6 8))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 23030293) (s := 354666494) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift50
  · exact seed_of_checks (u := 299393809) (s := 4635997743) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift51
  · exact seed_of_checks (u := 3892119517) (s := 60293303980) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift52
  · exact seed_of_checks (u := 50597553721) (s := 783838285061) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift53
  · exact seed_of_checks (u := 657768198373) (s := 10189923039114) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift54
  · exact seed_of_checks (u := 8550986578849) (s := 132469024841803) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift55
  · exact seed_of_checks (u := 111162825525037) (s := 1722097348276760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift56

private theorem seeds_2_13_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 7 b < NB) : Seed 2 13 7 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 7 8))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 253333223) (s := 3901331616) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift57
  · exact seed_of_checks (u := 3293331899) (s := 50995977552) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift58
  · exact seed_of_checks (u := 42813314687) (s := 663226374720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift59
  · exact seed_of_checks (u := 556573090931) (s := 8622221537904) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift60
  · exact seed_of_checks (u := 7235450182103) (s := 112089158659296) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift61
  · exact seed_of_checks (u := 94060852367339) (s := 1457159341237392) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift62
  · exact seed_of_checks (u := 1222791080775407) (s := 18943071714752640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift63

private theorem seeds_2_13_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 8 b < NB) : Seed 2 13 8 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 8 7))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2786665453) (s := 42914647958) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift64
  · exact seed_of_checks (u := 36226650889) (s := 560955755451) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift65
  · exact seed_of_checks (u := 470946461557) (s := 7295490152860) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift66
  · exact seed_of_checks (u := 6122304000241) (s := 94844437319177) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift67
  · exact seed_of_checks (u := 79589952003133) (s := 1232980750481298) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift68
  · exact seed_of_checks (u := 1034669376040729) (s := 16028752821588871) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift69

private theorem seeds_2_13_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 9 b < NB) : Seed 2 13 9 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 9 6))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 30653319983) (s := 472061127720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift70
  · exact seed_of_checks (u := 398493159779) (s := 6170513312340) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift71
  · exact seed_of_checks (u := 5180411077127) (s := 80250391712400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift72
  · exact seed_of_checks (u := 67345344002651) (s := 1043288810913180) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift73
  · exact seed_of_checks (u := 875489472034463) (s := 13562788260523320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift74

private theorem seeds_2_13_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 10 b < NB) : Seed 2 13 10 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 10 5))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 337186519813) (s := 5192672405102) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift75
  · exact seed_of_checks (u := 4383424757569) (s := 67875646438119) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift76
  · exact seed_of_checks (u := 56984521848397) (s := 882754308867340) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift77
  · exact seed_of_checks (u := 740798784029161) (s := 11476176920447213) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift78

private theorem seeds_2_13_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 11 b < NB) : Seed 2 13 11 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 11 4))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3709051717943) (s := 57119396456304) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift79
  · exact seed_of_checks (u := 48217672333259) (s := 746632110821688) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift80
  · exact seed_of_checks (u := 626829740332367) (s := 9710297397571680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift81

private theorem seeds_2_13_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 12 b < NB) : Seed 2 13 12 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 12 3))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 40799568897373) (s := 628313361019526) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift82
  · exact seed_of_checks (u := 530394395665849) (s := 8212953219040947) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift83

private theorem seeds_2_13_13 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 13 b < NB) : Seed 2 13 13 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 13 2))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 448795257871103) (s := 6911446971214968) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift84

private theorem seeds_2_13 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 2 13 a b < NB) : Seed 2 13 a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 14 1))
      (lt_of_le_of_lt (size_mono (by decide) hbig hb) h)
  interval_cases a
  · exact seeds_2_13_1 hb h
  · exact seeds_2_13_2 hb h
  · exact seeds_2_13_3 hb h
  · exact seeds_2_13_4 hb h
  · exact seeds_2_13_5 hb h
  · exact seeds_2_13_6 hb h
  · exact seeds_2_13_7 hb h
  · exact seeds_2_13_8 hb h
  · exact seeds_2_13_9 hb h
  · exact seeds_2_13_10 hb h
  · exact seeds_2_13_11 hb h
  · exact seeds_2_13_12 hb h
  · exact seeds_2_13_13 hb h

private theorem seeds_3_13_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 1 b < NB) : Seed 3 13 1 b := by
  have hmax : b ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 1 13))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 429) (s := 6720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near33 lift85
  · exact seed_of_checks (u := 5577) (s := 87840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near43 lift86
  · exact seed_of_checks (u := 72501) (s := 1142400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near51 lift87
  · exact seed_of_checks (u := 942513) (s := 14851680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near76 lift88
  · exact seed_of_checks (u := 12252669) (s := 193072320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near78 lift89
  · exact seed_of_checks (u := 159284697) (s := 2509940640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near87 lift90
  · exact seed_of_checks (u := 2070701061) (s := 32629228800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near88 lift91
  · exact seed_of_checks (u := 26919113793) (s := 424179974880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift92
  · exact seed_of_checks (u := 349948479309) (s := 5514339673920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift93
  · exact seed_of_checks (u := 4549330231017) (s := 71686415761440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near89 lift94
  · exact seed_of_checks (u := 59141293003221) (s := 931923404899200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near90 lift95
  · exact seed_of_checks (u := 768836809041873) (s := 12115004263690080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near91 lift96

private theorem seeds_3_13_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 2 b < NB) : Seed 3 13 2 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 2 12))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4719) (s := 74480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near136 lift97
  · exact seed_of_checks (u := 61347) (s := 973560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near153 lift98
  · exact seed_of_checks (u := 797511) (s := 12661600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near161 lift99
  · exact seed_of_checks (u := 10367643) (s := 164606120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near186 lift100
  · exact seed_of_checks (u := 134779359) (s := 2139884880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near188 lift101
  · exact seed_of_checks (u := 1752131667) (s := 27818508760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near200 lift102
  · exact seed_of_checks (u := 22777711671) (s := 361640619200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near201 lift103
  · exact seed_of_checks (u := 296110251723) (s := 4701328054920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near202 lift104
  · exact seed_of_checks (u := 3849433272399) (s := 61117264719280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift105
  · exact seed_of_checks (u := 50042632541187) (s := 794524441355960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near203 lift106
  · exact seed_of_checks (u := 650554223035431) (s := 10328817737632800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near204 lift107

private theorem seeds_3_13_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 3 b < NB) : Seed 3 13 3 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 3 11))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 51909) (s := 819840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near234 lift108
  · exact seed_of_checks (u := 674817) (s := 10716480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near246 lift109
  · exact seed_of_checks (u := 8772621) (s := 139372800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near251 lift110
  · exact seed_of_checks (u := 114044073) (s := 1811904960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near269 lift111
  · exact seed_of_checks (u := 1482572949) (s := 23554823040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near271 lift112
  · exact seed_of_checks (u := 19273448337) (s := 306212758080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near273 lift113
  · exact seed_of_checks (u := 250554828381) (s := 3980765913600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near274 lift114
  · exact seed_of_checks (u := 3257212768953) (s := 51749956935360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift115
  · exact seed_of_checks (u := 42343765996389) (s := 672749440218240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift116
  · exact seed_of_checks (u := 550468957953057) (s := 8745742722895680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near275 lift117

private theorem seeds_3_13_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 4 b < NB) : Seed 3 13 4 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 4 10))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 570999) (s := 9018800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near312 lift118
  · exact seed_of_checks (u := 7422987) (s := 117888600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near336 lift119
  · exact seed_of_checks (u := 96498831) (s := 1533196000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near342 lift120
  · exact seed_of_checks (u := 1254484803) (s := 19932192200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near361 lift121
  · exact seed_of_checks (u := 16308302439) (s := 259119142800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near363 lift122
  · exact seed_of_checks (u := 212007931707) (s := 3368549500600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near368 lift123
  · exact seed_of_checks (u := 2756103112191) (s := 43791144152000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near369 lift124
  · exact seed_of_checks (u := 35829340458483) (s := 569284874620200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near370 lift125
  · exact seed_of_checks (u := 465781425960279) (s := 7400703370706800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift126

private theorem seeds_3_13_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 5 b < NB) : Seed 3 13 5 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 5 9))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 6280989) (s := 99207360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near371 lift127
  · exact seed_of_checks (u := 81652857) (s := 1296781920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift128
  · exact seed_of_checks (u := 1061487141) (s := 16865251200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near372 lift129
  · exact seed_of_checks (u := 13799332833) (s := 219255351840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near373 lift130
  · exact seed_of_checks (u := 179391326829) (s := 2850326660160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift131
  · exact seed_of_checks (u := 2332087248777) (s := 37054253668320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near374 lift132
  · exact seed_of_checks (u := 30317134234101) (s := 481705304774400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near375 lift133
  · exact seed_of_checks (u := 394122745043313) (s := 6262168969153440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift134

private theorem seeds_3_13_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 6 b < NB) : Seed 3 13 6 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 6 8))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 69090879) (s := 1091281520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near397 lift135
  · exact seed_of_checks (u := 898181427) (s := 14264608440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near411 lift136
  · exact seed_of_checks (u := 11676358551) (s := 185517858400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near413 lift137
  · exact seed_of_checks (u := 151792661163) (s := 2411810107880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near418 lift138
  · exact seed_of_checks (u := 1973304595119) (s := 31353609351120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near419 lift139
  · exact seed_of_checks (u := 25652959736547) (s := 407596999513240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near420 lift140
  · exact seed_of_checks (u := 333488476575111) (s := 5298761071620800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near421 lift141

private theorem seeds_3_13_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 7 b < NB) : Seed 3 13 7 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 7 7))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 759999669) (s := 12004097280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near426 lift142
  · exact seed_of_checks (u := 9879995697) (s := 156910700160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near427 lift143
  · exact seed_of_checks (u := 128439944061) (s := 2040696537600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near428 lift144
  · exact seed_of_checks (u := 1669719272793) (s := 26529912424320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near429 lift145
  · exact seed_of_checks (u := 21706350546309) (s := 344889718951680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near430 lift146
  · exact seed_of_checks (u := 282182557102017) (s := 4483567203807360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near431 lift147

private theorem seeds_3_13_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 8 b < NB) : Seed 3 13 8 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 8 6))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 8359996359) (s := 132045070640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near433 lift148
  · exact seed_of_checks (u := 108679952667) (s := 1726017709080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near434 lift149
  · exact seed_of_checks (u := 1412839384671) (s := 22447662008800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near435 lift150
  · exact seed_of_checks (u := 18366912000723) (s := 291829037905160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near436 lift151
  · exact seed_of_checks (u := 238769856009399) (s := 3793786924557840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near437 lift152

private theorem seeds_3_13_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 9 b < NB) : Seed 3 13 9 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 9 5))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 91959959949) (s := 1452495777600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near438 lift153
  · exact seed_of_checks (u := 1195479479337) (s := 18986194807200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near439 lift154
  · exact seed_of_checks (u := 15541233231381) (s := 246924282192000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near440 lift155
  · exact seed_of_checks (u := 202036032007953) (s := 3210119418194400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near441 lift156

private theorem seeds_3_13_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 10 b < NB) : Seed 3 13 10 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 10 4))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1011559559439) (s := 15977453554160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near442 lift157
  · exact seed_of_checks (u := 13150274272707) (s := 208848142886520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near443 lift158
  · exact seed_of_checks (u := 170953565545191) (s := 2716167104207200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near444 lift159

private theorem seeds_3_13_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 11 b < NB) : Seed 3 13 11 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 11 3))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 11127155153829) (s := 175751989096320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift160
  · exact seed_of_checks (u := 144653016999777) (s := 2297329571759040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift161

private theorem seeds_3_13_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 12 b < NB) : Seed 3 13 12 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 12 2))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 122398706692119) (s := 1933271880060080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near445 lift162

private theorem seeds_3_13 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 3 13 a b < NB) : Seed 3 13 a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 13 1))
      (lt_of_le_of_lt (size_mono (by decide) hbig hb) h)
  interval_cases a
  · exact seeds_3_13_1 hb h
  · exact seeds_3_13_2 hb h
  · exact seeds_3_13_3 hb h
  · exact seeds_3_13_4 hb h
  · exact seeds_3_13_5 hb h
  · exact seeds_3_13_6 hb h
  · exact seeds_3_13_7 hb h
  · exact seeds_3_13_8 hb h
  · exact seeds_3_13_9 hb h
  · exact seeds_3_13_10 hb h
  · exact seeds_3_13_11 hb h
  · exact seeds_3_13_12 hb h

private theorem seeds_3_17_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 17 1 b < NB) : Seed 3 17 1 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 1 12))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 561) (s := 8640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift163
  · exact seed_of_checks (u := 9537) (s := 147360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near453 lift164
  · exact seed_of_checks (u := 162129) (s := 2505600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift165
  · exact seed_of_checks (u := 2756193) (s := 42595680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near455 lift166
  · exact seed_of_checks (u := 46855281) (s := 724127040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift167
  · exact seed_of_checks (u := 796539777) (s := 12310160160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near456 lift168
  · exact seed_of_checks (u := 13541176209) (s := 209272723200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift169
  · exact seed_of_checks (u := 230199995553) (s := 3557636294880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near457 lift170
  · exact seed_of_checks (u := 3913399924401) (s := 60479817013440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift171
  · exact seed_of_checks (u := 66527798714817) (s := 1028156889228960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near458 lift172
  · exact seed_of_checks (u := 1130972578151889) (s := 17478667116892800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift173

private theorem seeds_3_17_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 17 2 b < NB) : Seed 3 17 2 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 2 11))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 6171) (s := 95760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near459 lift174
  · exact seed_of_checks (u := 104907) (s := 1633240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near473 lift175
  · exact seed_of_checks (u := 1783419) (s := 27770400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near474 lift176
  · exact seed_of_checks (u := 30318123) (s := 472102120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near476 lift177
  · exact seed_of_checks (u := 515408091) (s := 8025741360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift178
  · exact seed_of_checks (u := 8761937547) (s := 136437608440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near477 lift179
  · exact seed_of_checks (u := 148952938299) (s := 2319439348800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near478 lift180
  · exact seed_of_checks (u := 2532199951083) (s := 39430468934920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near479 lift181
  · exact seed_of_checks (u := 43047399168411) (s := 670317971898960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift182
  · exact seed_of_checks (u := 731805785862987) (s := 11395405522287640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near480 lift183

private theorem seeds_3_17_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 17 3 b < NB) : Seed 3 17 3 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 3 10))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 67881) (s := 1054080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift184
  · exact seed_of_checks (u := 1153977) (s := 17977920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near496 lift185
  · exact seed_of_checks (u := 19617609) (s := 305683200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift186
  · exact seed_of_checks (u := 333499353) (s := 5196672960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near501 lift187
  · exact seed_of_checks (u := 5669489001) (s := 88343498880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift188
  · exact seed_of_checks (u := 96381313017) (s := 1501839539520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near502 lift189
  · exact seed_of_checks (u := 1638482321289) (s := 25531272230400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift190
  · exact seed_of_checks (u := 27854199461913) (s := 434031627975360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near503 lift191
  · exact seed_of_checks (u := 473521390852521) (s := 7378537675639680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift192

private theorem seeds_3_17_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 17 4 b < NB) : Seed 3 17 4 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 4 9))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 746691) (s := 11595600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near507 lift193
  · exact seed_of_checks (u := 12693747) (s := 197769400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near530 lift194
  · exact seed_of_checks (u := 215793699) (s := 3362724000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near531 lift195
  · exact seed_of_checks (u := 3668492883) (s := 57166952200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near536 lift196
  · exact seed_of_checks (u := 62364379011) (s := 971838831600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift197
  · exact seed_of_checks (u := 1060194443187) (s := 16521260781400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near537 lift198
  · exact seed_of_checks (u := 18023305534179) (s := 280861433928000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near538 lift199
  · exact seed_of_checks (u := 306396194081043) (s := 4774644377420200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near539 lift200

private theorem seeds_3_17_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 17 5 b < NB) : Seed 3 17 5 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 5 8))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 8213601) (s := 127552320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift201
  · exact seed_of_checks (u := 139631217) (s := 2175475680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near540 lift202
  · exact seed_of_checks (u := 2373730689) (s := 36990172800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift203
  · exact seed_of_checks (u := 40353421713) (s := 628840023840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near541 lift204
  · exact seed_of_checks (u := 686008169121) (s := 10690287491520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift205
  · exact seed_of_checks (u := 11662138875057) (s := 181734894442080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near542 lift206
  · exact seed_of_checks (u := 198256360875969) (s := 3089493212601600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift207

private theorem seeds_3_17_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 17 6 b < NB) : Seed 3 17 6 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 6 7))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 90349611) (s := 1403076240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near543 lift208
  · exact seed_of_checks (u := 1535943387) (s := 23930244760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near548 lift209
  · exact seed_of_checks (u := 26111037579) (s := 406892109600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near549 lift210
  · exact seed_of_checks (u := 443887638843) (s := 6917243811880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near550 lift211
  · exact seed_of_checks (u := 7546089860331) (s := 117593222750640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift212
  · exact seed_of_checks (u := 128283527625627) (s := 1999084864709560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near551 lift213

private theorem seeds_3_17_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 17 7 b < NB) : Seed 3 17 7 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 7 6))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 993845721) (s := 15433839360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift214
  · exact seed_of_checks (u := 16895377257) (s := 263232704640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near552 lift215
  · exact seed_of_checks (u := 287221413369) (s := 4475813414400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift216
  · exact seed_of_checks (u := 4882764027273) (s := 76089685480320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near553 lift217
  · exact seed_of_checks (u := 83006988463641) (s := 1293525510600960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift218

private theorem seeds_3_17_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 17 8 b < NB) : Seed 3 17 8 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 8 6))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 10932302931) (s := 169772233680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near554 lift219
  · exact seed_of_checks (u := 185849149827) (s := 2895559763320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near555 lift220
  · exact seed_of_checks (u := 3159435547059) (s := 49233947767200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near556 lift221
  · exact seed_of_checks (u := 53710404300003) (s := 836986543833160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near557 lift222
  · exact seed_of_checks (u := 913076873100051) (s := 14228780676954480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift223

private theorem seeds_3_17_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 17 9 b < NB) : Seed 3 17 9 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 9 5))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 120255332241) (s := 1867494571200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift224
  · exact seed_of_checks (u := 2044340648097) (s := 31851157408800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near558 lift225
  · exact seed_of_checks (u := 34753791017649) (s := 541573425648000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift226
  · exact seed_of_checks (u := 590814447300033) (s := 9206851985714400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near559 lift227

private theorem seeds_3_17_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 17 10 b < NB) : Seed 3 17 10 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 10 4))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1322808654651) (s := 20542440283920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near560 lift228
  · exact seed_of_checks (u := 22487747129067) (s := 350362731509080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near561 lift229
  · exact seed_of_checks (u := 382291701194139) (s := 5957307682336800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near562 lift230

private theorem seeds_3_17_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 17 11 b < NB) : Seed 3 17 11 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 11 3))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 14550895201161) (s := 225966843123840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) lift231
  · exact seed_of_checks (u := 247365218419737) (s := 3853990046612160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near563 lift232

private theorem seeds_3_17_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 17 12 b < NB) : Seed 3 17 12 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 12 2))
      (lt_of_le_of_lt (size_mono (by decide) le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 160059847212771) (s := 2485635274362960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near564 lift233

private theorem seeds_3_17 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 3 17 a b < NB) : Seed 3 17 a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 17 13 1))
      (lt_of_le_of_lt (size_mono (by decide) hbig hb) h)
  interval_cases a
  · exact seeds_3_17_1 hb h
  · exact seeds_3_17_2 hb h
  · exact seeds_3_17_3 hb h
  · exact seeds_3_17_4 hb h
  · exact seeds_3_17_5 hb h
  · exact seeds_3_17_6 hb h
  · exact seeds_3_17_7 hb h
  · exact seeds_3_17_8 hb h
  · exact seeds_3_17_9 hb h
  · exact seeds_3_17_10 hb h
  · exact seeds_3_17_11 hb h
  · exact seeds_3_17_12 hb h

private lemma all_seeds : AllSeeds := by
  intro e p r a b h ha hb hn
  rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
  · exact seeds_2_13 ha hb hn
  · exact seeds_3_13 ha hb hn
  · exact seeds_3_17 ha hb hn

end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H3_R1.H2 := by
  intro h n hn ho ha hd h3 hc he _ h5 h7 hx
  have h11 : 11 ∣ n := by simpa only [List.mem_singleton, exists_eq_left] using hx
  exact Eleven.finish (Eleven.close_all h Eleven.all_seeds) hn ho ha hd h3 hc he h5 h7 h11
