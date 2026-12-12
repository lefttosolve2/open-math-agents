import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-
The size bound restricts the exponent of 11 to [1,11]. The proper divisors
of 237699 = 3^2·7^4·11 cover [46,199211]. Lift this interval using explicit
residue representatives modulo 11, then certify the four remaining lifts
under σ(m) ≥ 16·(m/9). Prune exceptional excesses 2,5,6,26 by divisibility
by gcd(σ(m),2m) at partial products, and check exact last-prime windows.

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

private def Ds : List ℕ := [2, 5, 6, 26]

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
  rcases hD with rfl | rfl | rfl | rfl <;> decide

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
    !(Nat.beq (q % 11) 0)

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

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (hlo13 : 13 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 11 → q % p ≠ 0 := by
    intro p hp hp13 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  have h11 := hne 11 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7, beqF h11]; rfl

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
    (hnext : ∀ q u' s', q % 2 = 1 → 13 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 13 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, hlo13, h => by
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
        rw [if_pos (wheelB_of hq hlo13)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq hu (hnext q · · hodd hlo13) 80 1 q (1 + q) (pow_one q).symm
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
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 13 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, hlo13 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd hlo13 h D hD ys hlen hhd hsol
    intro q u' s' hq hq13 hn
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq13 : 13 ≤ q) (hnd : ¬ q ∣ M) (h3 : 3 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 51 * q + 46 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq13 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (5 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 4) (by omega) (by omega)
      refine ⟨T, hT.trans (Nat.properDivisors_subset_divisors), by omega, ?_⟩
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    · intro t ht1 ht2
      obtain ⟨T, hT, hs⟩ := hcov t ht1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨q ^ (k + 1), rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')), hs⟩
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3' := three_le_prop h3 hM
      nlinarith

private def baseL : List ℕ := [79233, 33957, 26411, 21609, 11319, 7203, 4851, 3773, 3087, 2401, 1617, 1029, 693, 539, 441, 343, 231, 147, 99, 77, 63, 49, 33, 21, 11, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (237699 % d) 0 && Nat.blt d 237699) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 46 && Nat.ble 199211 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 46 ≤ t → t ≤ 199211 → ∃ T ⊆ (237699 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (237699 : ℕ).properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have := List.all_eq_true.mp h2 d hd
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at this
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.dvd_of_mod_eq_zero this.1, this.2⟩
  intro t ht1 ht2
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T, hT, hs⟩ := hV iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, hs⟩

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 237699 % d = 0 ∧ d < 237699) {N : ℕ}
    (hN : 237699 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (237699 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 237699 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp [Ds] at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 11, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 11, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11, 33}, small_sub (by decide) hN hN0, by decide⟩

private lemma sig21609 : ∑ d ∈ Nat.divisors 21609, d = 36413 := by
  rw [show (21609 : ℕ) = 3 ^ 2 * 7 ^ 4 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma base_sum : ∑ d ∈ (237699 : ℕ).properDivisors, d = 199257 := by
  have h := propsum (N := 21609 * 11 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig21609,
    show sigmaPE 11 1 = 12 by rfl, show 21609 * 11 ^ 1 = 237699 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 36413 * 12 = 199257 + 237699))

private lemma cov_base : Cov 237699 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma sub21609 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 21609) : R ⊆ Nat.divisors 21609 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private lemma res11 : ∀ c, c < 11 →
    ∃ R ⊆ Nat.divisors 21609, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 11 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub21609 (by decide), by decide⟩
  · exact ⟨{1}, sub21609 (by decide), by decide⟩
  · exact ⟨{3, 21}, sub21609 (by decide), by decide⟩
  · exact ⟨{3}, sub21609 (by decide), by decide⟩
  · exact ⟨{147}, sub21609 (by decide), by decide⟩
  · exact ⟨{49}, sub21609 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub21609 (by decide), by decide⟩
  · exact ⟨{7}, sub21609 (by decide), by decide⟩
  · exact ⟨{63}, sub21609 (by decide), by decide⟩
  · exact ⟨{9}, sub21609 (by decide), by decide⟩
  · exact ⟨{21}, sub21609 (by decide), by decide⟩

private lemma cov11 : ∀ k, Cov (21609 * 11 ^ (k + 1))
  | 0 => by
    rw [show 21609 * 11 ^ (0 + 1) = 237699 by decide]
    exact cov_base
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov11 k) res11 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨11^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 237699) (N := 21609 * 11 ^ (k+1)) ⟨11 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at h
      rw [sig21609]
      omega

/- ### Lift checker: every coverage lift step has room -/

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
  | u, s, (q, e) :: ys => 9 * u + 51 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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

private lemma invBound {u s q e : ℕ} (h : 16 * u ≤ s) : 16 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 16 * (u * q ^ e) = (16 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 16 * u ≤ s → okL u = false →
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

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 9 * u - 46) / 51 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    9 * u + 51 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 9 * u - 46) / 51 < q := by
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
    (hq : q.Prime) (hinv : 16 * u ≤ s)
    (hnext : ∀ u' s', 16 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (9 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 16 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  16 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 16 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 13 ≤ q → 16 * u' ≤ s' → next u' s' (q + 2) = true →
      LG k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 13 ≤ q → lqLoop (k' + 1) u s hi next f q = true →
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
    ∀ (k u s lo hi : ℕ), lchk sk k u s lo hi = true → lo % 2 = 1 → 13 ≤ lo → LGh k u s lo hi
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

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (9 * u0).divisors, d = S0)
    (hcov0 : Cov (9 * u0)) (h237699 : 237699 ∣ 9 * u0)
    (nd0 : ∀ q, q.Prime → 13 ≤ q → ¬ q ∣ 9 * u0)
    (hroot : Good 4 u0 S0 13 NB) (hlift : LG 4 u0 S0 13)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 13 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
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
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 13 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
  have hb2 : 91 * 13 * 15 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 13 * 15 * 17 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 13 * 15 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 9 * u0 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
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
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h237699 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 13 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 9 * u := fun u => ⟨3 * u, by ring⟩
  have L1 : 51 * q1 + 46 ≤ ∑ d ∈ (9 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 9 * u0 * q1 ^ e1 = 9 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 51 * q2 + 46 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 9 * (u0 * q1 ^ e1) * q2 ^ e2 = 9 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 51 * q3 + 46 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 51 * q4 + 46 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 26094952477979 469536185243892 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 26094952477979 469536185243892 45 1765 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 26094952477979 469536185243892 1765 NB (by decide +kernel) rfl (by decide)))

private theorem near1 : Good 2 16860808811 302766375444 49 NB :=
  (chkN_sound [] sk_nil 2 16860808811 302766375444 49 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 105682244422139 1888313103414660 63 NB :=
  (chkN_sound [] sk_nil 2 105682244422139 1888313103414660 63 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 38476838939 685885900596 73 NB :=
  (chkN_sound [] sk_nil 2 38476838939 685885900596 73 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 557192867 9926766408 75 NB :=
  (chkN_sound [] sk_nil 2 557192867 9926766408 75 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 2969280788243 52909664954640 75 NB :=
  (chkN_sound [] sk_nil 2 2969280788243 52909664954640 75 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 216757497541739 3862405675834212 75 NB :=
  (chkN_sound [] sk_nil 2 216757497541739 3862405675834212 75 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 602989541 10731639360 81 NB :=
  (chkN_sound [] sk_nil 2 602989541 10731639360 81 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 3763257725381 66986892885120 81 NB :=
  (chkN_sound [] sk_nil 2 3763257725381 66986892885120 81 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 297297360305099 5291964672069972 81 NB :=
  (chkN_sound [] sk_nil 2 297297360305099 5291964672069972 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near10 : Good 3 7632779 134145492 19 NB :=
  (good_split (chkN_sound [(2, 26094952477979, 469536185243892, 45), (2, 16860808811, 302766375444, 49), (2, 105682244422139, 1888313103414660, 63), (2, 38476838939, 685885900596, 73), (2, 557192867, 9926766408, 75), (2, 2969280788243, 52909664954640, 75), (2, 216757497541739, 3862405675834212, 75), (2, 602989541, 10731639360, 81), (2, 3763257725381, 66986892885120, 81), (2, 297297360305099, 5291964672069972, 81)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 7632779 134145492 19 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7632779 134145492 81 NB (by decide +kernel) rfl (by decide)))

private theorem near11 : Good 2 4872773746379 87517234277772 49 NB :=
  (chkN_sound [] sk_nil 2 4872773746379 87517234277772 49 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 161028738563 2869417517304 75 NB :=
  (chkN_sound [] sk_nil 2 161028738563 2869417517304 75 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 858122147802227 15293995367230320 75 NB :=
  (chkN_sound [] sk_nil 2 858122147802227 15293995367230320 75 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 174263977349 3102072991680 81 NB :=
  (chkN_sound [] sk_nil 2 174263977349 3102072991680 81 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 15196259999459 270384437137308 85 NB :=
  (chkN_sound [] sk_nil 2 15196259999459 270384437137308 85 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 17472721070651 310633834204356 91 NB :=
  (chkN_sound [] sk_nil 2 17472721070651 310633834204356 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near17 : Good 3 2205873131 38775912396 19 NB :=
  (good_split (chkN_sound [(2, 4872773746379, 87517234277772, 49), (2, 161028738563, 2869417517304, 75), (2, 858122147802227, 15293995367230320, 75), (2, 174263977349, 3102072991680, 81), (2, 15196259999459, 270384437137308, 85), (2, 17472721070651, 310633834204356, 91)] (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 sk_nil)))))) 3 2205873131 38775912396 19 101 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2205873131 38775912396 101 NB (by decide +kernel) rfl (by decide)))

private theorem near18 : Good 2 65662225490477 1165449640955808 105 NB :=
  (chkN_sound [] sk_nil 2 65662225490477 1165449640955808 105 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 3 637497334859 11206246547652 19 NB :=
  (chkN_sound [(2, 65662225490477, 1165449640955808, 105)] (sk_cons near18 sk_nil) 3 637497334859 11206246547652 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 2 15556079 279651840 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 15556079 279651840 33 1089 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 15556079 279651840 1089 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near21 : Good 2 14949391919 269025070080 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 14949391919 269025070080 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14949391919 269025070080 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14949391919 269025070080 3473 4773 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14949391919 269025070080 4773 5737 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14949391919 269025070080 5737 6681 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14949391919 269025070080 6681 7681 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14949391919 269025070080 7681 NB (by decide +kernel) rfl (by decide))))))))

private theorem near22 : Good 2 2383645059071969 42549524248754640 43 NB :=
  (chkN_sound [] sk_nil 2 2383645059071969 42549524248754640 43 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 1715585111009 30588676563120 45 NB :=
  (chkN_sound [] sk_nil 2 1715585111009 30588676563120 45 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 1108496081 19724193840 49 NB :=
  (chkN_sound [] sk_nil 2 1108496081 19724193840 49 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 5409107265030161 96248700967214640 49 NB :=
  (chkN_sound [] sk_nil 2 5409107265030161 96248700967214640 49 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 11122275893782361 197421954160838160 55 NB :=
  (chkN_sound [] sk_nil 2 11122275893782361 197421954160838160 55 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 1746797129 30945223920 61 NB :=
  (chkN_sound [] sk_nil 2 1746797129 30945223920 61 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 30610349 541825440 63 NB :=
  (chkN_sound [] sk_nil 2 30610349 541825440 63 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 113901108629 2016674287680 63 NB :=
  (chkN_sound [] sk_nil 2 113901108629 2016674287680 63 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 6947967626369 123017140287600 63 NB :=
  (chkN_sound [] sk_nil 2 6947967626369 123017140287600 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near31 : Good 3 501809 8739120 21 NB :=
  (good_split (chkN_sound [(2, 15556079, 279651840, 33), (2, 14949391919, 269025070080, 33), (2, 2383645059071969, 42549524248754640, 43), (2, 1715585111009, 30588676563120, 45), (2, 1108496081, 19724193840, 49), (2, 5409107265030161, 96248700967214640, 49), (2, 11122275893782361, 197421954160838160, 55), (2, 1746797129, 30945223920, 61), (2, 30610349, 541825440, 63), (2, 113901108629, 2016674287680, 63), (2, 6947967626369, 123017140287600, 63)] (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 sk_nil))))))))))) 3 501809 8739120 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 501809 8739120 63 NB (by decide +kernel) rfl (by decide)))

private theorem near32 : Good 2 630593763569 11202171059040 61 NB :=
  (chkN_sound [] sk_nil 2 630593763569 11202171059040 61 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 11050335989 196140809280 63 NB :=
  (chkN_sound [] sk_nil 2 11050335989 196140809280 63 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 41118300215069 730036092140160 63 NB :=
  (chkN_sound [] sk_nil 2 41118300215069 730036092140160 63 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 2508216313119209 44532204784111200 63 NB :=
  (chkN_sound [] sk_nil 2 2508216313119209 44532204784111200 63 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 12137254283 215122177920 69 NB :=
  (chkN_sound [] sk_nil 2 12137254283 215122177920 69 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 54484134476387 965898578860800 69 NB :=
  (chkN_sound [] sk_nil 2 54484134476387 965898578860800 69 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 3650437009917929 64715207947235040 69 NB :=
  (chkN_sound [] sk_nil 2 3650437009917929 64715207947235040 69 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 913192520009 16175289642720 73 NB :=
  (chkN_sound [] sk_nil 2 913192520009 16175289642720 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near40 : Good 3 181153049 3163561440 21 NB :=
  (good_split (chkN_sound [(2, 630593763569, 11202171059040, 61), (2, 11050335989, 196140809280, 63), (2, 41118300215069, 730036092140160, 63), (2, 2508216313119209, 44532204784111200, 63), (2, 12137254283, 215122177920, 69), (2, 54484134476387, 965898578860800, 69), (2, 3650437009917929, 64715207947235040, 69), (2, 913192520009, 16175289642720, 73)] (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 sk_nil)))))))) 3 181153049 3163561440 21 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 181153049 3163561440 73 NB (by decide +kernel) rfl (by decide)))

private theorem near41 : Good 2 1035198555051353 18352206409761120 69 NB :=
  (chkN_sound [] sk_nil 2 1035198555051353 18352206409761120 69 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 17350657880171 307332737367708 73 NB :=
  (chkN_sound [] sk_nil 2 17350657880171 307332737367708 73 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 251259278963 4447999719384 75 NB :=
  (chkN_sound [] sk_nil 2 251259278963 4447999719384 75 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 1338960697593827 23707838504316720 75 NB :=
  (chkN_sound [] sk_nil 2 1338960697593827 23707838504316720 75 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 271910726549 4808648345280 81 NB :=
  (chkN_sound [] sk_nil 2 271910726549 4808648345280 81 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 1696994844392309 30015582971237760 81 NB :=
  (chkN_sound [] sk_nil 2 1696994844392309 30015582971237760 81 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 27263352721451 481526023675476 91 NB :=
  (chkN_sound [] sk_nil 2 27263352721451 481526023675476 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near48 : Good 3 3441907931 60108104316 21 NB :=
  (good_split (chkN_sound [(2, 1035198555051353, 18352206409761120, 69), (2, 17350657880171, 307332737367708, 73), (2, 251259278963, 4447999719384, 75), (2, 1338960697593827, 23707838504316720, 75), (2, 271910726549, 4808648345280, 81), (2, 1696994844392309, 30015582971237760, 81), (2, 27263352721451, 481526023675476, 91)] (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 sk_nil))))))) 3 3441907931 60108104316 21 97 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3441907931 60108104316 97 NB (by decide +kernel) rfl (by decide)))

private theorem near49 : Good 3 1242528763091 21699034397196 21 NB :=
  (chkN_sound [] sk_nil 3 1242528763091 21699034397196 21 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 374370277615103 6655156961490960 39 NB :=
  (chkN_sound [] sk_nil 2 374370277615103 6655156961490960 39 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 12424070374331 220261917876468 43 NB :=
  (chkN_sound [] sk_nil 2 12424070374331 220261917876468 43 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 20884862299250411 370265653074283980 43 NB :=
  (chkN_sound [] sk_nil 2 20884862299250411 370265653074283980 43 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 25267950160519451 447452690199147516 45 NB :=
  (chkN_sound [] sk_nil 2 25267950160519451 447452690199147516 45 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 16326455358059 288526493701212 49 NB :=
  (chkN_sound [] sk_nil 2 16326455358059 288526493701212 49 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 25727655546131 452668282762956 61 NB :=
  (chkN_sound [] sk_nil 2 25727655546131 452668282762956 61 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 450843719711 7925849627592 63 NB :=
  (chkN_sound [] sk_nil 2 450843719711 7925849627592 63 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 1677589481044631 29500012313897424 63 NB :=
  (chkN_sound [] sk_nil 2 1677589481044631 29500012313897424 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near58 : Good 3 7390880651 127836284316 25 NB :=
  (good_split (chkN_sound [(2, 374370277615103, 6655156961490960, 39), (2, 12424070374331, 220261917876468, 43), (2, 20884862299250411, 370265653074283980, 43), (2, 25267950160519451, 447452690199147516, 45), (2, 16326455358059, 288526493701212, 49), (2, 25727655546131, 452668282762956, 61), (2, 450843719711, 7925849627592, 63), (2, 1677589481044631, 29500012313897424, 63)] (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 sk_nil)))))))) 3 7390880651 127836284316 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7390880651 127836284316 63 NB (by decide +kernel) rfl (by decide)))

private theorem near59 : Good 3 3909775864379 67625404890108 25 NB :=
  (chkN_sound [] sk_nil 3 3909775864379 67625404890108 25 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 3 22211651 380588676 31 NB :=
  (chkN_sound [] sk_nil 3 22211651 380588676 31 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 3 18679998491 320088185196 31 NB :=
  (chkN_sound [] sk_nil 3 18679998491 320088185196 31 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 3 818741 13982592 33 NB :=
  (chkN_sound [] sk_nil 3 818741 13982592 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near63 : Good 4 26411 436956 13 NB :=
  (good_split (chkN_sound [(3, 7632779, 134145492, 19), (3, 2205873131, 38775912396, 19), (3, 637497334859, 11206246547652, 19), (3, 501809, 8739120, 21), (3, 181153049, 3163561440, 21), (3, 3441907931, 60108104316, 21), (3, 1242528763091, 21699034397196, 21), (3, 7390880651, 127836284316, 25), (3, 3909775864379, 67625404890108, 25), (3, 22211651, 380588676, 31), (3, 18679998491, 320088185196, 31)] (sk_cons near10 (sk_cons near17 (sk_cons near19 (sk_cons near31 (sk_cons near40 (sk_cons near48 (sk_cons near49 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 sk_nil))))))))))) 4 26411 436956 13 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 818741, 13982592, 33)] (sk_cons near62 sk_nil) 4 26411 436956 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near64 : Good 2 4655697511619 83678079872712 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 4655697511619 83678079872712 73 1305 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4655697511619 83678079872712 1305 NB (by decide +kernel) rfl (by decide)))

private theorem near65 : Good 2 67420336907 1211065501776 75 NB :=
  (chkN_sound [] sk_nil 2 67420336907 1211065501776 75 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 72961734461 1309260001920 81 NB :=
  (chkN_sound [] sk_nil 2 72961734461 1309260001920 81 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 6362447958251 114118374917352 85 NB :=
  (chkN_sound [] sk_nil 2 6362447958251 114118374917352 85 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 9421299408059 168616322497272 103 NB :=
  (chkN_sound [] sk_nil 2 9421299408059 168616322497272 103 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 95127324677 1702038002496 105 NB :=
  (chkN_sound [] sk_nil 2 95127324677 1702038002496 105 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 1009205787498293 18058623206482560 105 NB :=
  (chkN_sound [] sk_nil 2 1009205787498293 18058623206482560 105 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 11793017561171 210839957559192 115 NB :=
  (chkN_sound [] sk_nil 2 11793017561171 210839957559192 115 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 117292914893 2094816003072 129 NB :=
  (chkN_sound [] sk_nil 2 117292914893 2094816003072 129 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 1891817424309197 33789382129551360 129 NB :=
  (chkN_sound [] sk_nil 2 1891817424309197 33789382129551360 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near74 : Good 3 923566259 16365750024 19 NB :=
  (good_split (chkN_sound [(2, 4655697511619, 83678079872712, 73), (2, 67420336907, 1211065501776, 75), (2, 72961734461, 1309260001920, 81), (2, 6362447958251, 114118374917352, 85), (2, 9421299408059, 168616322497272, 103), (2, 95127324677, 1702038002496, 105), (2, 1009205787498293, 18058623206482560, 105), (2, 11793017561171, 210839957559192, 115), (2, 117292914893, 2094816003072, 129), (2, 1891817424309197, 33789382129551360, 129)] (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 sk_nil)))))))))) 3 923566259 16365750024 19 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 923566259 16365750024 129 NB (by decide +kernel) rfl (by decide)))

private theorem near75 : Good 2 19484477366123 350068937111088 75 NB :=
  (chkN_sound [] sk_nil 2 19484477366123 350068937111088 75 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 21085941259229 378452904984960 81 NB :=
  (chkN_sound [] sk_nil 2 21085941259229 378452904984960 81 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 41904971869607 747444487345296 159 NB :=
  (chkN_sound [] sk_nil 2 41904971869607 747444487345296 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near78 : Good 3 266910648851 4730661312312 19 NB :=
  (good_split (chkN_sound [(2, 19484477366123, 350068937111088, 75), (2, 21085941259229, 378452904984960, 81), (2, 41904971869607, 747444487345296, 159)] (sk_cons near75 (sk_cons near76 (sk_cons near77 sk_nil))) 3 266910648851 4730661312312 19 171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 266910648851 4730661312312 171 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near79 : Good 2 102068452409 1837015458720 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 1763 3483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 3483 5203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 5203 6923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 6923 8595 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 8595 9559 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 9559 10511 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 10511 11487 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 11487 12451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 12451 13403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 13403 14367 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 14367 15321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 15321 16297 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 102068452409 1837015458720 16297 NB (by decide +kernel) rfl (by decide)))))))))))))))

private theorem near80 : Good 2 134128025801 2406351648480 49 NB :=
  (chkN_sound [] sk_nil 2 134128025801 2406351648480 49 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 211362452609 3775317318240 61 NB :=
  (chkN_sound [] sk_nil 2 211362452609 3775317318240 61 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 4068165563 72499739520 69 NB :=
  (chkN_sound [] sk_nil 2 4068165563 72499739520 69 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 18261995212307 325523830444800 69 NB :=
  (chkN_sound [] sk_nil 2 18261995212307 325523830444800 69 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 306083919449 5451340708320 73 NB :=
  (chkN_sound [] sk_nil 2 306083919449 5451340708320 73 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 4432478897 78896775360 75 NB :=
  (chkN_sound [] sk_nil 2 4432478897 78896775360 75 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 23620680042113 420519812668800 75 NB :=
  (chkN_sound [] sk_nil 2 23620680042113 420519812668800 75 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 1724309643074249 30697947390995040 75 NB :=
  (chkN_sound [] sk_nil 2 1724309643074249 30697947390995040 75 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 4796792231 85293811200 81 NB :=
  (chkN_sound [] sk_nil 2 4796792231 85293811200 81 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 29936780313671 532403969510400 81 NB :=
  (chkN_sound [] sk_nil 2 29936780313671 532403969510400 81 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 2365005644780009 42059914657494240 81 NB :=
  (chkN_sound [] sk_nil 2 2365005644780009 42059914657494240 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near91 : Good 3 60718889 1066172640 21 NB :=
  (good_split (chkN_sound [(2, 102068452409, 1837015458720, 43), (2, 134128025801, 2406351648480, 49), (2, 211362452609, 3775317318240, 61), (2, 4068165563, 72499739520, 69), (2, 18261995212307, 325523830444800, 69), (2, 306083919449, 5451340708320, 73), (2, 4432478897, 78896775360, 75), (2, 23620680042113, 420519812668800, 75), (2, 1724309643074249, 30697947390995040, 75), (2, 4796792231, 85293811200, 81), (2, 29936780313671, 532403969510400, 81), (2, 2365005644780009, 42059914657494240, 81)] (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 sk_nil)))))))))))) 3 60718889 1066172640 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 60718889 1066172640 81 NB (by decide +kernel) rfl (by decide)))

private theorem near92 : Good 2 48420217314161 871099296749760 49 NB :=
  (chkN_sound [] sk_nil 2 48420217314161 871099296749760 49 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 1731641995391 30876359654400 81 NB :=
  (chkN_sound [] sk_nil 2 1731641995391 30876359654400 81 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 173624509436609 3091881464892480 91 NB :=
  (chkN_sound [] sk_nil 2 173624509436609 3091881464892480 91 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 223601012594729 3976489168991040 103 NB :=
  (chkN_sound [] sk_nil 2 223601012594729 3976489168991040 103 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 2257710449687 40139267550720 105 NB :=
  (chkN_sound [] sk_nil 2 2257710449687 40139267550720 105 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 2783778903983 49402175447040 129 NB :=
  (chkN_sound [] sk_nil 2 2783778903983 49402175447040 129 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 3 21919518929 385954495680 21 NB :=
  (chkN_sound [(2, 48420217314161, 871099296749760, 49), (2, 1731641995391, 30876359654400, 81), (2, 173624509436609, 3091881464892480, 91), (2, 223601012594729, 3976489168991040, 103), (2, 2257710449687, 40139267550720, 105), (2, 2783778903983, 49402175447040, 129)] (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 sk_nil)))))) 3 21919518929 385954495680 21 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 3298865679295571 58746174888408072 91 NB :=
  (chkN_sound [] sk_nil 2 3298865679295571 58746174888408072 91 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 4248419239299851 75553843449665256 103 NB :=
  (chkN_sound [] sk_nil 2 4248419239299851 75553843449665256 103 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 42896498544053 762651627561408 105 NB :=
  (chkN_sound [] sk_nil 2 42896498544053 762651627561408 105 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 52891799175677 938648156998656 129 NB :=
  (chkN_sound [] sk_nil 2 52891799175677 938648156998656 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near103 : Good 3 416470859651 7333188726552 21 NB :=
  (good_split (chkN_sound [(2, 3298865679295571, 58746174888408072, 91), (2, 4248419239299851, 75553843449665256, 103), (2, 42896498544053, 762651627561408, 105), (2, 52891799175677, 938648156998656, 129)] (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 sk_nil)))) 3 416470859651 7333188726552 21 135 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 416470859651 7333188726552 135 NB (by decide +kernel) rfl (by decide)))

private theorem near104 : Good 3 894296558771 15596026686552 25 NB :=
  (chkN_sound [] sk_nil 3 894296558771 15596026686552 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near105 : Good 3 2687609771 46431818472 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 2687609771 46431818472 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2687609771 46431818472 63 NB (by decide +kernel) rfl (by decide)))

private theorem near106 : Good 3 99067661 1705876224 33 NB :=
  (chkN_sound [] sk_nil 3 99067661 1705876224 33 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 3 118242047 2025728016 39 NB :=
  (chkN_sound [] sk_nil 3 118242047 2025728016 39 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 3 161873362343 2775247381920 39 NB :=
  (chkN_sound [] sk_nil 3 161873362343 2775247381920 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near109 : Good 4 3195731 53308632 13 NB :=
  (good_split (chkN_sound [(3, 923566259, 16365750024, 19), (3, 266910648851, 4730661312312, 19), (3, 60718889, 1066172640, 21), (3, 21919518929, 385954495680, 21), (3, 416470859651, 7333188726552, 21), (3, 894296558771, 15596026686552, 25), (3, 2687609771, 46431818472, 31), (3, 99067661, 1705876224, 33), (3, 118242047, 2025728016, 39), (3, 161873362343, 2775247381920, 39)] (sk_cons near74 (sk_cons near78 (sk_cons near91 (sk_cons near98 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 sk_nil)))))))))) 4 3195731 53308632 13 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3195731 53308632 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near110 : Good 2 51212672627809 920516035758215 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 51212672627809 920516035758215 73 1157 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 51212672627809 920516035758215 1157 NB (by decide +kernel) rfl (by decide)))

private theorem near111 : Good 2 741623705977 13322547750070 75 NB :=
  (chkN_sound [] sk_nil 2 741623705977 13322547750070 75 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 54138530536321 972726020184165 75 NB :=
  (chkN_sound [] sk_nil 2 54138530536321 972726020184165 75 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 802579079071 14402754324400 81 NB :=
  (chkN_sound [] sk_nil 2 802579079071 14402754324400 81 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 80471251712929 1442255811159605 91 NB :=
  (chkN_sound [] sk_nil 2 80471251712929 1442255811159605 91 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 103634293488649 1854894722553665 103 NB :=
  (chkN_sound [] sk_nil 2 103634293488649 1854894722553665 103 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 1046400571447 18723580621720 105 NB :=
  (chkN_sound [] sk_nil 2 1046400571447 18723580621720 105 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 107779258859041 1928708838466215 105 NB :=
  (chkN_sound [] sk_nil 2 107779258859041 1928708838466215 105 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 1147992859937 20523924912270 115 NB :=
  (chkN_sound [] sk_nil 2 1147992859937 20523924912270 115 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 129723193172881 2319383549515565 115 NB :=
  (chkN_sound [] sk_nil 2 129723193172881 2319383549515565 115 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 1534043556199 27365233216360 153 NB :=
  (chkN_sound [] sk_nil 2 1534043556199 27365233216360 153 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 1594998929293 28445439790690 159 NB :=
  (chkN_sound [] sk_nil 2 1594998929293 28445439790690 159 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 250414831899001 4466114081567385 159 NB :=
  (chkN_sound [] sk_nil 2 250414831899001 4466114081567385 159 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 1655954302387 29525646365020 165 NB :=
  (chkN_sound [] sk_nil 2 1655954302387 29525646365020 165 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 283330733369761 5051225975996135 169 NB :=
  (chkN_sound [] sk_nil 2 283330733369761 5051225975996135 169 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 1757546590877 31325990655570 175 NB :=
  (chkN_sound [] sk_nil 2 1757546590877 31325990655570 175 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 304055560221721 5419576417842665 175 NB :=
  (chkN_sound [] sk_nil 2 304055560221721 5419576417842665 175 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 332826496322089 5930874196358865 183 NB :=
  (chkN_sound [] sk_nil 2 332826496322089 5930874196358865 183 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near128 : Good 3 10159228849 180034429055 19 NB :=
  (good_split (chkN_sound [(2, 51212672627809, 920516035758215, 73), (2, 741623705977, 13322547750070, 75), (2, 54138530536321, 972726020184165, 75), (2, 802579079071, 14402754324400, 81), (2, 80471251712929, 1442255811159605, 91), (2, 103634293488649, 1854894722553665, 103), (2, 1046400571447, 18723580621720, 105), (2, 107779258859041, 1928708838466215, 105), (2, 1147992859937, 20523924912270, 115), (2, 129723193172881, 2319383549515565, 115)] (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 sk_nil)))))))))) 3 10159228849 180034429055 19 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 1534043556199, 27365233216360, 153), (2, 1594998929293, 28445439790690, 159), (2, 250414831899001, 4466114081567385, 159), (2, 1655954302387, 29525646365020, 165), (2, 283330733369761, 5051225975996135, 169), (2, 1757546590877, 31325990655570, 175), (2, 304055560221721, 5419576417842665, 175), (2, 332826496322089, 5930874196358865, 183)] (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 sk_nil)))))))) 3 10159228849 180034429055 115 NB (by decide +kernel) rfl (by decide)))

private theorem near129 : Good 2 214329251027353 3850997426348410 75 NB :=
  (chkN_sound [] sk_nil 2 214329251027353 3850997426348410 75 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 231945353851519 4163240460917200 81 NB :=
  (chkN_sound [] sk_nil 2 231945353851519 4163240460917200 81 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 443338587741511 7910156875742680 153 NB :=
  (chkN_sound [] sk_nil 2 443338587741511 7910156875742680 153 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 460954690565677 8222399910311470 159 NB :=
  (chkN_sound [] sk_nil 2 460954690565677 8222399910311470 159 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 478570793389843 8534642944880260 165 NB :=
  (chkN_sound [] sk_nil 2 478570793389843 8534642944880260 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near134 : Good 3 2936017137361 52040505761465 19 NB :=
  (good_split (chkN_sound [(2, 214329251027353, 3850997426348410, 75), (2, 231945353851519, 4163240460917200, 81), (2, 443338587741511, 7910156875742680, 153), (2, 460954690565677, 8222399910311470, 159), (2, 478570793389843, 8534642944880260, 165)] (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 sk_nil))))) 3 2936017137361 52040505761465 19 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2936017137361 52040505761465 195 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 2 1122752976499 20208424837900 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 1122752976499 20208424837900 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1122752976499 20208424837900 1763 3483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1122752976499 20208424837900 3483 5203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1122752976499 20208424837900 5203 6923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1122752976499 20208424837900 6923 8643 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1122752976499 20208424837900 8643 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near136 : Good 2 1234961483371 22202291478900 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 1234961483371 22202291478900 45 1345 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1234961483371 22202291478900 1345 NB (by decide +kernel) rfl (by decide)))

private theorem near137 : Good 2 31391665613 562974110400 49 NB :=
  (chkN_sound [] sk_nil 2 31391665613 562974110400 49 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 1475408283811 26471511816100 49 NB :=
  (chkN_sound [] sk_nil 2 1475408283811 26471511816100 49 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 2324986978699 41531069269300 61 NB :=
  (chkN_sound [] sk_nil 2 2324986978699 41531069269300 61 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 137174231743241 2450344815516000 61 NB :=
  (chkN_sound [] sk_nil 2 137174231743241 2450344815516000 61 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 40742374519 727174892600 63 NB :=
  (chkN_sound [] sk_nil 2 40742374519 727174892600 63 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 2485284845659 44369397075900 63 NB :=
  (chkN_sound [] sk_nil 2 2485284845659 44369397075900 63 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 151602375585199 2706544950257200 63 NB :=
  (chkN_sound [] sk_nil 2 151602375585199 2706544950257200 63 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 44749821193 797546656400 69 NB :=
  (chkN_sound [] sk_nil 2 44749821193 797546656400 69 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 200881947335377 3580984487236000 69 NB :=
  (chkN_sound [] sk_nil 2 200881947335377 3580984487236000 69 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 13459090471470259 239925972373439300 69 NB :=
  (chkN_sound [] sk_nil 2 13459090471470259 239925972373439300 69 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 329304583450381 5856807328528000 81 NB :=
  (chkN_sound [] sk_nil 2 329304583450381 5856807328528000 81 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 5290497517459 93958033300300 91 NB :=
  (chkN_sound [] sk_nil 2 5290497517459 93958033300300 91 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 67458685679 1196319984600 103 NB :=
  (chkN_sound [] sk_nil 2 67458685679 1196319984600 103 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 6813327253579 120840047071900 103 NB :=
  (chkN_sound [] sk_nil 2 6813327253579 120840047071900 103 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 688146052611479 12204856482889200 103 NB :=
  (chkN_sound [] sk_nil 2 688146052611479 12204856482889200 103 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 68794501237 1219777239200 105 NB :=
  (chkN_sound [] sk_nil 2 68794501237 1219777239200 105 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 7085833627411 125648784264900 105 NB :=
  (chkN_sound [] sk_nil 2 7085833627411 125648784264900 105 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 729840863623333 12941836507912000 105 NB :=
  (chkN_sound [] sk_nil 2 729840863623333 12941836507912000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 3 667907779 11728627300 21 NB :=
  (good_split (chkN_sound [(2, 1122752976499, 20208424837900, 43), (2, 1234961483371, 22202291478900, 45), (2, 31391665613, 562974110400, 49), (2, 1475408283811, 26471511816100, 49), (2, 2324986978699, 41531069269300, 61), (2, 137174231743241, 2450344815516000, 61), (2, 40742374519, 727174892600, 63), (2, 2485284845659, 44369397075900, 63), (2, 151602375585199, 2706544950257200, 63), (2, 44749821193, 797546656400, 69), (2, 200881947335377, 3580984487236000, 69), (2, 13459090471470259, 239925972373439300, 69)] (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 sk_nil)))))))))))) 3 667907779 11728627300 21 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 329304583450381, 5856807328528000, 81), (2, 5290497517459, 93958033300300, 91), (2, 67458685679, 1196319984600, 103), (2, 6813327253579, 120840047071900, 103), (2, 688146052611479, 12204856482889200, 103), (2, 68794501237, 1219777239200, 105), (2, 7085833627411, 125648784264900, 105), (2, 729840863623333, 12941836507912000, 105)] (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 sk_nil)))))))) 3 667907779 11728627300 69 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near156 : Good 2 28032757392409 504282300096705 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 28032757392409 504282300096705 49 1709 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28032757392409 504282300096705 1709 NB (by decide +kernel) rfl (by decide)))

private theorem near157 : Good 2 63971539164841 1142399379882345 73 NB :=
  (chkN_sound [] sk_nil 2 63971539164841 1142399379882345 73 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 926388089473 16533845904810 75 NB :=
  (chkN_sound [] sk_nil 2 926388089473 16533845904810 75 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 4936722128801617 88125398672637300 75 NB :=
  (chkN_sound [] sk_nil 2 4936722128801617 88125398672637300 75 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 1002529576279 17874428005200 81 NB :=
  (chkN_sound [] sk_nil 2 1002529576279 17874428005200 81 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 6256787085557239 111572179608458400 81 NB :=
  (chkN_sound [] sk_nil 2 6256787085557239 111572179608458400 81 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 100519452831721 1789900534370715 91 NB :=
  (chkN_sound [] sk_nil 2 100519452831721 1789900534370715 91 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 129453217818001 2302002896719695 103 NB :=
  (chkN_sound [] sk_nil 2 129453217818001 2302002896719695 103 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 1307095523503 23236756406760 105 NB :=
  (chkN_sound [] sk_nil 2 1307095523503 23236756406760 105 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 162041774170969 2878453199887395 115 NB :=
  (chkN_sound [] sk_nil 2 162041774170969 2878453199887395 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near166 : Good 3 12690247801 223430350065 21 NB :=
  (good_split (chkN_sound [(2, 28032757392409, 504282300096705, 49), (2, 63971539164841, 1142399379882345, 73), (2, 926388089473, 16533845904810, 75), (2, 4936722128801617, 88125398672637300, 75), (2, 1002529576279, 17874428005200, 81), (2, 6256787085557239, 111572179608458400, 81), (2, 100519452831721, 1789900534370715, 91), (2, 129453217818001, 2302002896719695, 103), (2, 1307095523503, 23236756406760, 105), (2, 162041774170969, 2878453199887395, 115)] (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 sk_nil)))))))))) 3 12690247801 223430350065 21 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12690247801 223430350065 115 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near167 : Good 2 11332391286293 203796627964800 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 11332391286293 203796627964800 49 1469 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11332391286293 203796627964800 1469 NB (by decide +kernel) rfl (by decide)))

private theorem near168 : Good 2 14707997201359 263237311121200 63 NB :=
  (chkN_sound [] sk_nil 2 14707997201359 263237311121200 63 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 897187829282899 16061721741475800 63 NB :=
  (chkN_sound [] sk_nil 2 897187829282899 16061721741475800 63 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 16154685450673 288711889616800 69 NB :=
  (chkN_sound [] sk_nil 2 16154685450673 288711889616800 69 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 1215459244131979 21708586641333800 73 NB :=
  (chkN_sound [] sk_nil 2 1215459244131979 21708586641333800 73 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 17601373699987 314186468112400 75 NB :=
  (chkN_sound [] sk_nil 2 17601373699987 314186468112400 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near173 : Good 3 241114708219 4245763082600 21 NB :=
  (good_split (chkN_sound [(2, 11332391286293, 203796627964800, 49), (2, 14707997201359, 263237311121200, 63), (2, 897187829282899, 16061721741475800, 63), (2, 16154685450673, 288711889616800, 69), (2, 1215459244131979, 21708586641333800, 73), (2, 17601373699987, 314186468112400, 75)] (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 sk_nil)))))) 3 241114708219 4245763082600 21 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 241114708219 4245763082600 79 NB (by decide +kernel) rfl (by decide)))

private theorem near174 : Good 2 279451946825821 5001545270047430 63 NB :=
  (chkN_sound [] sk_nil 2 279451946825821 5001545270047430 63 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 334426100299753 5969586290056610 75 NB :=
  (chkN_sound [] sk_nil 2 334426100299753 5969586290056610 75 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 361913177036719 6453606800061200 81 NB :=
  (chkN_sound [] sk_nil 2 361913177036719 6453606800061200 81 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 462699125072261 8228348670078030 103 NB :=
  (chkN_sound [] sk_nil 2 462699125072261 8228348670078030 103 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 471861483984583 8389688840079560 105 NB :=
  (chkN_sound [] sk_nil 2 471861483984583 8389688840079560 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near179 : Good 3 4581179456161 80670085000765 21 NB :=
  (good_split (chkN_sound [(2, 279451946825821, 5001545270047430, 63), (2, 334426100299753, 5969586290056610, 75), (2, 361913177036719, 6453606800061200, 81), (2, 462699125072261, 8228348670078030, 103), (2, 471861483984583, 8389688840079560, 105)] (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 sk_nil))))) 3 4581179456161 80670085000765 21 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4581179456161 80670085000765 109 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near180 : Good 2 25064118233 450379288320 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 25064118233 450379288320 33 1041 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25064118233 450379288320 1041 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 2 24086617621913 433264875363840 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 24086617621913 433264875363840 33 1635 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24086617621913 433264875363840 1635 NB (by decide +kernel) rfl (by decide)))

private theorem near182 : Good 2 2764168789648343 49263063604904760 45 NB :=
  (chkN_sound [] sk_nil 2 2764168789648343 49263063604904760 45 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 1786020554087 31765814179320 49 NB :=
  (chkN_sound [] sk_nil 2 1786020554087 31765814179320 49 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 2814457921583 49837283123160 61 NB :=
  (chkN_sound [] sk_nil 2 2814457921583 49837283123160 61 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 49319716523 872609871120 63 NB :=
  (chkN_sound [] sk_nil 2 49319716523 872609871120 63 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 11194638576107063 198119104433179800 63 NB :=
  (chkN_sound [] sk_nil 2 11194638576107063 198119104433179800 63 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 54170836181 957055987680 69 NB :=
  (chkN_sound [] sk_nil 2 54170836181 957055987680 69 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 243172883616509 4297181384683200 69 NB :=
  (chkN_sound [] sk_nil 2 243172883616509 4297181384683200 69 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 16292583202306103 287911166848127160 69 NB :=
  (chkN_sound [] sk_nil 2 16292583202306103 287911166848127160 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near190 : Good 3 808519943 14074352760 25 NB :=
  (good_split (chkN_sound [(2, 25064118233, 450379288320, 33), (2, 24086617621913, 433264875363840, 33), (2, 2764168789648343, 49263063604904760, 45), (2, 1786020554087, 31765814179320, 49), (2, 2814457921583, 49837283123160, 61), (2, 49319716523, 872609871120, 63), (2, 11194638576107063, 198119104433179800, 63), (2, 54170836181, 957055987680, 69), (2, 243172883616509, 4297181384683200, 69), (2, 16292583202306103, 287911166848127160, 69)] (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 sk_nil)))))))))) 3 808519943 14074352760 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 808519943 14074352760 69 NB (by decide +kernel) rfl (by decide)))

private theorem near191 : Good 2 31222614638831 551996115247200 75 NB :=
  (chkN_sound [] sk_nil 2 31222614638831 551996115247200 75 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 33788856937913 596752557024000 81 NB :=
  (chkN_sound [] sk_nil 2 33788856937913 596752557024000 81 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 2946473866395983 52014444751604400 85 NB :=
  (chkN_sound [] sk_nil 2 2946473866395983 52014444751604400 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near194 : Good 3 427707049847 7459406962800 25 NB :=
  (good_split (chkN_sound [(2, 31222614638831, 551996115247200, 75), (2, 33788856937913, 596752557024000, 81), (2, 2946473866395983, 52014444751604400, 85)] (sk_cons near191 (sk_cons near192 (sk_cons near193 sk_nil))) 3 427707049847 7459406962800 25 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 427707049847 7459406962800 87 NB (by decide +kernel) rfl (by decide)))

private theorem near195 : Good 3 9837262146481 171566946575765 25 NB :=
  (chkN_sound [] sk_nil 3 9837262146481 171566946575765 25 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 2251938959501 39707267724150 49 NB :=
  (chkN_sound [] sk_nil 2 2251938959501 39707267724150 49 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 3548664335909 62296603903950 61 NB :=
  (chkN_sound [] sk_nil 2 3548664335909 62296603903950 61 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 62185729529 1090762338900 63 NB :=
  (chkN_sound [] sk_nil 2 62185729529 1090762338900 63 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 14114979074221949 247648880541474750 63 NB :=
  (chkN_sound [] sk_nil 2 14114979074221949 247648880541474750 63 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 68302358663 1196319984600 69 NB :=
  (chkN_sound [] sk_nil 2 68302358663 1196319984600 69 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 306609288038207 5371476730854000 69 NB :=
  (chkN_sound [] sk_nil 2 306609288038207 5371476730854000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near202 : Good 3 1019438189 17592940950 31 NB :=
  (good_split (chkN_sound [(2, 2251938959501, 39707267724150, 49), (2, 3548664335909, 62296603903950, 61), (2, 62185729529, 1090762338900, 63), (2, 14114979074221949, 247648880541474750, 63), (2, 68302358663, 1196319984600, 69), (2, 306609288038207, 5371476730854000, 69)] (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 sk_nil)))))) 3 1019438189 17592940950 31 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1019438189 17592940950 71 NB (by decide +kernel) rfl (by decide)))

private theorem near203 : Good 2 49696592275561 880076901690545 43 NB :=
  (chkN_sound [] sk_nil 2 49696592275561 880076901690545 43 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 54663295132369 966909793906095 45 NB :=
  (chkN_sound [] sk_nil 2 54663295132369 966909793906095 45 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 1389494251607 24517522507920 49 NB :=
  (chkN_sound [] sk_nil 2 1389494251607 24517522507920 49 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 65306229825529 1152834339591155 49 NB :=
  (chkN_sound [] sk_nil 2 65306229825529 1152834339591155 49 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 3069392801799863 54183724742503200 49 NB :=
  (chkN_sound [] sk_nil 2 3069392801799863 54183724742503200 49 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 1744258741379 30646903134900 61 NB :=
  (chkN_sound [] sk_nil 2 1744258741379 30646903134900 61 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 102911265741361 1808678066678015 61 NB :=
  (chkN_sound [] sk_nil 2 102911265741361 1808678066678015 61 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 1803386156341 31668466572730 63 NB :=
  (chkN_sound [] sk_nil 2 1803386156341 31668466572730 63 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 110006555536801 1932287242655445 63 NB :=
  (chkN_sound [] sk_nil 2 110006555536801 1932287242655445 63 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 6710399887744861 117870032583701060 63 NB :=
  (chkN_sound [] sk_nil 2 6710399887744861 117870032583701060 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near213 : Good 3 29563707481 510781718915 31 NB :=
  (good_split (chkN_sound [(2, 49696592275561, 880076901690545, 43), (2, 54663295132369, 966909793906095, 45), (2, 1389494251607, 24517522507920, 49), (2, 65306229825529, 1152834339591155, 49), (2, 3069392801799863, 54183724742503200, 49), (2, 1744258741379, 30646903134900, 61), (2, 102911265741361, 1808678066678015, 61), (2, 1803386156341, 31668466572730, 63), (2, 110006555536801, 1932287242655445, 63), (2, 6710399887744861, 117870032583701060, 63)] (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 sk_nil)))))))))) 3 29563707481 510781718915 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 29563707481 510781718915 63 NB (by decide +kernel) rfl (by decide)))

private theorem near214 : Good 3 857347516949 14813256279900 31 NB :=
  (chkN_sound [] sk_nil 3 857347516949 14813256279900 31 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 113140519448033 1990676454374400 49 NB :=
  (chkN_sound [] sk_nil 2 113140519448033 1990676454374400 49 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 64294911989 1125948220800 61 NB :=
  (chkN_sound [] sk_nil 2 64294911989 1125948220800 61 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 3793399807351 66449710830880 61 NB :=
  (chkN_sound [] sk_nil 2 3793399807351 66449710830880 61 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 223810588633709 3920551704825600 61 NB :=
  (chkN_sound [] sk_nil 2 223810588633709 3920551704825600 61 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 4054938432391 70991035321440 63 NB :=
  (chkN_sound [] sk_nil 2 4054938432391 70991035321440 63 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 3 1089744271 18765803680 33 NB :=
  (chkN_sound [(2, 113140519448033, 1990676454374400, 49), (2, 64294911989, 1125948220800, 61), (2, 3793399807351, 66449710830880, 61), (2, 223810588633709, 3920551704825600, 61), (2, 4054938432391, 70991035321440, 63)] (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 sk_nil))))) 3 1089744271 18765803680 33 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 3 1300662517 22284391870 39 NB :=
  (chkN_sound [] sk_nil 3 1300662517 22284391870 39 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 3 59092261921 1010421241895 43 NB :=
  (chkN_sound [] sk_nil 3 59092261921 1010421241895 43 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 3 64997972809 1110114573945 45 NB :=
  (chkN_sound [] sk_nil 3 64997972809 1110114573945 45 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 3 120181251723841 2052627650204365 45 NB :=
  (chkN_sound [] sk_nil 3 120181251723841 2052627650204365 45 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 3 77653067569 1323575590805 49 NB :=
  (chkN_sound [] sk_nil 3 77653067569 1323575590805 49 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 3 3649694175743 62208639199200 49 NB :=
  (chkN_sound [] sk_nil 3 3649694175743 62208639199200 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near227 : Good 4 35153041 586431365 13 NB :=
  (good_split (chkN_sound [(3, 10159228849, 180034429055, 19), (3, 2936017137361, 52040505761465, 19), (3, 667907779, 11728627300, 21), (3, 12690247801, 223430350065, 21), (3, 241114708219, 4245763082600, 21), (3, 4581179456161, 80670085000765, 21), (3, 808519943, 14074352760, 25), (3, 427707049847, 7459406962800, 25), (3, 9837262146481, 171566946575765, 25), (3, 1019438189, 17592940950, 31), (3, 29563707481, 510781718915, 31), (3, 857347516949, 14813256279900, 31)] (sk_cons near128 (sk_cons near134 (sk_cons near155 (sk_cons near166 (sk_cons near173 (sk_cons near179 (sk_cons near190 (sk_cons near194 (sk_cons near195 (sk_cons near202 (sk_cons near213 (sk_cons near214 sk_nil)))))))))))) 4 35153041 586431365 13 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 1089744271, 18765803680, 33), (3, 1300662517, 22284391870, 39), (3, 59092261921, 1010421241895, 43), (3, 64997972809, 1110114573945, 45), (3, 120181251723841, 2052627650204365, 45), (3, 77653067569, 1323575590805, 49), (3, 3649694175743, 62208639199200, 49)] (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 sk_nil))))))) 4 35153041 586431365 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 35153041 586431365 49 NB (by decide +kernel) rfl (by decide))))

private theorem near228 : Good 2 89736468423217 1612038204524878 75 NB :=
  (chkN_sound [] sk_nil 2 89736468423217 1612038204524878 75 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 97112068567591 1742744004891760 81 NB :=
  (chkN_sound [] sk_nil 2 97112068567591 1742744004891760 81 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 185619270300079 3311213609294344 153 NB :=
  (chkN_sound [] sk_nil 2 185619270300079 3311213609294344 153 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 192994870444453 3441919409661226 159 NB :=
  (chkN_sound [] sk_nil 2 192994870444453 3441919409661226 159 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 200370470588827 3572625210028108 165 NB :=
  (chkN_sound [] sk_nil 2 200370470588827 3572625210028108 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near233 : Good 3 1229266690729 21784300061147 19 NB :=
  (good_split (chkN_sound [(2, 89736468423217, 1612038204524878, 75), (2, 97112068567591, 1742744004891760, 81), (2, 185619270300079, 3311213609294344, 153), (2, 192994870444453, 3441919409661226, 159), (2, 200370470588827, 3572625210028108, 165)] (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 sk_nil))))) 3 1229266690729 21784300061147 19 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1229266690729 21784300061147 169 NB (by decide +kernel) rfl (by decide)))

private theorem near234 : Good 2 135853110156379 2445234462889660 43 NB :=
  (chkN_sound [] sk_nil 2 135853110156379 2445234462889660 43 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 178524402341131 3203072653941940 49 NB :=
  (chkN_sound [] sk_nil 2 178524402341131 3203072653941940 49 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 4929827316799 87988703830040 63 NB :=
  (chkN_sound [] sk_nil 2 4929827316799 87988703830040 63 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 300719466324739 5368730106274860 63 NB :=
  (chkN_sound [] sk_nil 2 300719466324739 5368730106274860 63 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 5414728364353 96503739684560 69 NB :=
  (chkN_sound [] sk_nil 2 5414728364353 96503739684560 69 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 407397696786619 7256229720693460 73 NB :=
  (chkN_sound [] sk_nil 2 407397696786619 7256229720693460 73 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 5899629411907 105018775539080 75 NB :=
  (chkN_sound [] sk_nil 2 5899629411907 105018775539080 75 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 430672947069211 7667789786995260 75 NB :=
  (chkN_sound [] sk_nil 2 430672947069211 7667789786995260 75 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 6384530459461 113533811393600 81 NB :=
  (chkN_sound [] sk_nil 2 6384530459461 113533811393600 81 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 640150199612539 11368992038426620 91 NB :=
  (chkN_sound [] sk_nil 2 640150199612539 11368992038426620 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near244 : Good 3 80816841259 1419172642420 21 NB :=
  (good_split (chkN_sound [(2, 135853110156379, 2445234462889660, 43), (2, 178524402341131, 3203072653941940, 49), (2, 4929827316799, 87988703830040, 63), (2, 300719466324739, 5368730106274860, 63), (2, 5414728364353, 96503739684560, 69), (2, 407397696786619, 7256229720693460, 73), (2, 5899629411907, 105018775539080, 75), (2, 430672947069211, 7667789786995260, 75), (2, 6384530459461, 113533811393600, 81), (2, 640150199612539, 11368992038426620, 91)] (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 sk_nil)))))))))) 3 80816841259 1419172642420 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 80816841259 1419172642420 91 NB (by decide +kernel) rfl (by decide)))

private theorem near245 : Good 3 1535519983921 27035238838101 21 NB :=
  (chkN_sound [] sk_nil 3 1535519983921 27035238838101 21 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 2946662849144399 52401530648716080 103 NB :=
  (chkN_sound [] sk_nil 2 2946662849144399 52401530648716080 103 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 3005012608533397 53429011641828160 105 NB :=
  (chkN_sound [] sk_nil 2 3005012608533397 53429011641828160 105 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 3 29174879694499 513740496556040 21 NB :=
  (chkN_sound [(2, 2946662849144399, 52401530648716080, 103), (2, 3005012608533397, 53429011641828160, 105)] (sk_cons near246 (sk_cons near247 sk_nil)) 3 29174879694499 513740496556040 21 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 3032758306193 54496229468928 33 NB :=
  (chkN_sound [] sk_nil 2 3032758306193 54496229468928 33 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 493165632952223 8707475664832152 73 NB :=
  (chkN_sound [] sk_nil 2 493165632952223 8707475664832152 73 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 7141656656519 126022530646896 75 NB :=
  (chkN_sound [] sk_nil 2 7141656656519 126022530646896 75 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 7728642135137 136240573672320 81 NB :=
  (chkN_sound [] sk_nil 2 7728642135137 136240573672320 81 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 3 97830913103 1703007170904 25 NB :=
  (chkN_sound [(2, 3032758306193, 54496229468928, 33), (2, 493165632952223, 8707475664832152, 73), (2, 7141656656519, 126022530646896, 75), (2, 7728642135137, 136240573672320, 81)] (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 sk_nil)))) 3 97830913103 1703007170904 25 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 3 123352020869 2128758963630 31 NB :=
  (chkN_sound [] sk_nil 3 123352020869 2128758963630 31 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 3 3577208605201 61804968577391 31 NB :=
  (chkN_sound [] sk_nil 3 3577208605201 61804968577391 31 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 3 131859056791 2270676227872 33 NB :=
  (chkN_sound [] sk_nil 3 131859056791 2270676227872 33 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 3 126716553576151 2184390531212864 33 NB :=
  (chkN_sound [] sk_nil 3 126716553576151 2184390531212864 33 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 3 157380164557 2696428020598 39 NB :=
  (chkN_sound [] sk_nil 3 157380164557 2696428020598 39 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 3 215453445278533 3694106388219260 39 NB :=
  (chkN_sound [] sk_nil 3 215453445278533 3694106388219260 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near260 : Good 4 4253517961 70958632121 13 NB :=
  (good_split (chkN_sound [(3, 1229266690729, 21784300061147, 19), (3, 80816841259, 1419172642420, 21), (3, 1535519983921, 27035238838101, 21), (3, 29174879694499, 513740496556040, 21), (3, 97830913103, 1703007170904, 25), (3, 123352020869, 2128758963630, 31), (3, 3577208605201, 61804968577391, 31), (3, 131859056791, 2270676227872, 33), (3, 126716553576151, 2184390531212864, 33), (3, 157380164557, 2696428020598, 39), (3, 215453445278533, 3694106388219260, 39)] (sk_cons near233 (sk_cons near244 (sk_cons near245 (sk_cons near248 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 sk_nil))))))))))) 4 4253517961 70958632121 13 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4253517961 70958632121 39 NB (by decide +kernel) rfl (by decide)))

private theorem near261 : Good 3 13521933598019 239627311851408 19 NB :=
  (chkN_sound [] sk_nil 3 13521933598019 239627311851408 19 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 3 888985253849 15610899794880 21 NB :=
  (chkN_sound [] sk_nil 3 888985253849 15610899794880 21 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 4 46788697571 780544989744 13 NB :=
  (chkN_sound [(3, 13521933598019, 239627311851408, 19), (3, 888985253849, 15610899794880, 21)] (sk_cons near261 (sk_cons near262 sk_nil)) 4 46788697571 780544989744 13 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 4 5661432406091 94445944195980 13 NB :=
  (chkN_sound [] sk_nil 4 5661432406091 94445944195980 13 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 4 62275756467001 1038905386192193 13 NB :=
  (chkN_sound [] sk_nil 4 62275756467001 1038905386192193 13 NB (by decide +kernel) rfl (by decide))



private lemma lsk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) (t : ∀ y ∈ l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0) :
    ∀ y ∈ x :: l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0 := List.forall_mem_cons.2 ⟨h, t⟩


private theorem cover0 : LGh 2 34677643 623973168 103 0 :=
  lchk_sound [] lsk_nil
    2 34677643 623973168 103 0 (by decide +kernel) rfl (by decide)

private theorem cover1 : LGh 2 35364329 636207936 105 0 :=
  lchk_sound [] lsk_nil
    2 35364329 636207936 105 0 (by decide +kernel) rfl (by decide)

private theorem cover2 : LGh 2 36737701 660677472 109 0 :=
  lchk_sound [] lsk_nil
    2 36737701 660677472 109 0 (by decide +kernel) rfl (by decide)

private theorem cover3 : LGh 2 38797759 697381776 115 0 :=
  lchk_sound [] lsk_nil
    2 38797759 697381776 115 0 (by decide +kernel) rfl (by decide)

private theorem cover4 : LGh 2 37424387 672912240 111 0 :=
  lchk_sound [] lsk_nil
    2 37424387 672912240 111 0 (by decide +kernel) rfl (by decide)

private theorem cover5 : LGh 2 43604561 783025152 129 0 :=
  lchk_sound [] lsk_nil
    2 43604561 783025152 129 0 (by decide +kernel) rfl (by decide)

private theorem cover6 : LGh 2 44977933 807494688 133 0 :=
  lchk_sound [] lsk_nil
    2 44977933 807494688 133 0 (by decide +kernel) rfl (by decide)

private theorem cover7 : LGh 2 47037991 844198992 139 0 :=
  lchk_sound [] lsk_nil
    2 47037991 844198992 139 0 (by decide +kernel) rfl (by decide)

private theorem cover8 : LGh 2 47724677 856433760 141 0 :=
  lchk_sound [] lsk_nil
    2 47724677 856433760 141 0 (by decide +kernel) rfl (by decide)

private theorem cover9 : LGh 2 51158107 917607600 151 0 :=
  lchk_sound [] lsk_nil
    2 51158107 917607600 151 0 (by decide +kernel) rfl (by decide)

private theorem cover10 : LGh 2 51844793 929842368 153 0 :=
  lchk_sound [] lsk_nil
    2 51844793 929842368 153 0 (by decide +kernel) rfl (by decide)

private theorem cover11 : LGh 3 343343 6117384 15 0 :=
  lchk_sound [(2, 34677643, 623973168, 103), (2, 35364329, 636207936, 105), (2, 36737701, 660677472, 109), (2, 38797759, 697381776, 115), (2, 37424387, 672912240, 111), (2, 43604561, 783025152, 129), (2, 44977933, 807494688, 133), (2, 47037991, 844198992, 139), (2, 47724677, 856433760, 141), (2, 51158107, 917607600, 151), (2, 51844793, 929842368, 153)] (lsk_cons cover0 (lsk_cons cover1 (lsk_cons cover2 (lsk_cons cover3 (lsk_cons cover4 (lsk_cons cover5 (lsk_cons cover6 (lsk_cons cover7 (lsk_cons cover8 (lsk_cons cover9 (lsk_cons cover10 lsk_nil)))))))))))
    3 343343 6117384 15 0 (by decide +kernel) rfl (by decide)

private theorem cover12 : LGh 3 448987 7865208 19 0 :=
  lchk_sound [] lsk_nil
    3 448987 7865208 19 0 (by decide +kernel) rfl (by decide)

private theorem cover13 : LGh 3 501809 8739120 21 0 :=
  lchk_sound [] lsk_nil
    3 501809 8739120 21 0 (by decide +kernel) rfl (by decide)

private theorem cover14 : LGh 4 26411 436956 13 0 :=
  lchk_sound [(3, 343343, 6117384, 15), (3, 448987, 7865208, 19), (3, 501809, 8739120, 21)] (lsk_cons cover11 (lsk_cons cover12 (lsk_cons cover13 lsk_nil)))
    4 26411 436956 13 0 (by decide +kernel) rfl (by decide)

private theorem cover15 : LGh 4 290521 4842929 13 0 :=
  lchk_sound [] lsk_nil
    4 290521 4842929 13 0 (by decide +kernel) rfl (by decide)

private theorem cover16 : LGh 4 3195731 53308632 13 0 :=
  lchk_sound [] lsk_nil
    4 3195731 53308632 13 0 (by decide +kernel) rfl (by decide)

private theorem cover17 : LGh 4 35153041 586431365 13 0 :=
  lchk_sound [] lsk_nil
    4 35153041 586431365 13 0 (by decide +kernel) rfl (by decide)

private theorem cover18 : LGh 4 386683451 6450781428 13 0 :=
  lchk_sound [] lsk_nil
    4 386683451 6450781428 13 0 (by decide +kernel) rfl (by decide)

private theorem cover19 : LGh 4 4253517961 70958632121 13 0 :=
  lchk_sound [] lsk_nil
    4 4253517961 70958632121 13 0 (by decide +kernel) rfl (by decide)

private theorem cover20 : LGh 4 46788697571 780544989744 13 0 :=
  lchk_sound [] lsk_nil
    4 46788697571 780544989744 13 0 (by decide +kernel) rfl (by decide)

private theorem cover21 : LGh 4 514675673281 8585994923597 13 0 :=
  lchk_sound [] lsk_nil
    4 514675673281 8585994923597 13 0 (by decide +kernel) rfl (by decide)

private theorem cover22 : LGh 4 5661432406091 94445944195980 13 0 :=
  lchk_sound [] lsk_nil
    4 5661432406091 94445944195980 13 0 (by decide +kernel) rfl (by decide)

private theorem cover23 : LGh 4 62275756467001 1038905386192193 13 0 :=
  lchk_sound [] lsk_nil
    4 62275756467001 1038905386192193 13 0 (by decide +kernel) rfl (by decide)

private theorem cover24 : LGh 4 685033321137011 11427959248150536 13 0 :=
  lchk_sound [] lsk_nil
    4 685033321137011 11427959248150536 13 0 (by decide +kernel) rfl (by decide)

private def Seed (b : ℕ) : Prop :=
  let u := 2401 * 11 ^ b
  let s := 36413 * sigmaPE 11 b
  Good 4 u s 13 NB ∧ LG 4 u s 13

private lemma seed_of_checks {b u s : ℕ} (hu : 2401 * 11 ^ b = u)
    (hs : 36413 * sigmaPE 11 b = s) (hinv : 16 * u ≤ s)
    (hg : Good 4 u s 13 NB) (hl : LGh 4 u s 13 0) : Seed b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact hl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma seeds {b : ℕ} (hb : 1 ≤ b) (h : 9 * (2401 * 11 ^ b) * 13 ^ 4 < NB) : Seed b := by
  have hb11 : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (2401 * 11 ^ 12) * 13 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 26411) (s := 436956) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near63 cover14
  · exact seed_of_checks (u := 290521) (s := 4842929) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover15
  · exact seed_of_checks (u := 3195731) (s := 53308632) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near109 cover16
  · exact seed_of_checks (u := 35153041) (s := 586431365) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near227 cover17
  · exact seed_of_checks (u := 386683451) (s := 6450781428) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover18
  · exact seed_of_checks (u := 4253517961) (s := 70958632121) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near260 cover19
  · exact seed_of_checks (u := 46788697571) (s := 780544989744) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near263 cover20
  · exact seed_of_checks (u := 514675673281) (s := 8585994923597) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover21
  · exact seed_of_checks (u := 5661432406091) (s := 94445944195980) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near264 cover22
  · exact seed_of_checks (u := 62275756467001) (s := 1038905386192193) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near265 cover23
  · exact seed_of_checks (u := 685033321137011) (s := 11427959248150536) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover24

private lemma nd_zero {q b : ℕ} (hq : q.Prime) (hlo : 13 ≤ q) : ¬ q ∣ 9 * (2401 * 11 ^ b) := by
  rw [show 9 * (2401 * 11 ^ b) = 3 ^ 2 * 7 ^ 4 * 11 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h1 | h1
    · exact not_dvd_pow hq (by decide) (by omega) h1
    · exact not_dvd_pow hq (by decide) (by omega) h1
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma core {b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 13 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 9 * ((2401 * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (9 * ((2401 * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (9 * ((2401 * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 2401 * 11 ^ b := by
    have h := pow_ge_self (q := 11) (by decide) hb
    omega
  have hbase : 237699 ∣ 9 * (2401 * 11 ^ b) := by
    rw [show 9 * (2401 * 11 ^ b) = 21609 * 11 ^ b by ring]
    exact Nat.mul_dvd_mul_left 21609 (Nat.pow_dvd_pow 11 hb)
  have hcov : Cov (9 * (2401 * 11 ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [← mul_assoc]
    exact cov11 j
  have hsig : ∑ d ∈ (9 * (2401 * 11 ^ b)).divisors, d = 36413 * sigmaPE 11 b := by
    rw [show 9 * (2401 * 11 ^ b) = 21609 * 11 ^ b by ring, sig_mul_pow (by decide) (by decide), sig21609]
  have small : 9 * (2401 * 11 ^ b) * 13 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 9 * (2401 * 11 ^ b) * 13 ^ 4 =
      9 * (2401 * 11 ^ b * 13 * 13 * 13 * 13) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds hb small
  exact core_gen hu0 hsig hcov hbase (fun q hq h => nd_zero hq h) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, _, hae⟩
  rcases h11 with ⟨_, rfl, hb, _⟩
  have ha : a = 4 := (hae rfl).symm
  have he3 : e3 = 2 := (he3_eq rfl).symm
  subst e3 a
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h13, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 9 * (2401 * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact Eleven.core hb hq1 hq2 hq3 hq4 h13 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

