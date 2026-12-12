import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-
The size bound restricts the exponent of 11 to [1,9]. The proper divisors
of 8251551 = 3^7·7^3·11 cover [46,7492403]. Lift this interval using explicit
residue representatives modulo 11, then certify the four remaining lifts
under σ(m) ≥ 4000·(m/2187). Prune exceptional excesses 2,5,6,26 by divisibility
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
  | u, s, _, [] => s = 2 * (2187 * u) + D ∧ 2187 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (2187 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (2187 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (2187 * (u * T)) + D ∧ 2187 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (2187 * (u * q ^ e * T)) + D := hW
        _ = 2 * (2187 * (u * (q ^ e * T))) + D := by ring
    · calc 2187 * (u * (q ^ e * T)) = 2187 * (u * q ^ e * T) := by ring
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
    2 * (2187 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 2187 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (2187 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (2187 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (2187 * u) * (q - 1) ^ ys.length)
          = 2 * (2187 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 2187 * u * q ^ ys.length ≤ 2187 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 2187 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (2187 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (2187 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (2187 * (u * T)) := by
    rw [show 2 * (2187 * (u * T)) = 2 * (2187 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (2187 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (2187 * u))) 0) && Nat.blt s (2 * (2187 * u))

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
  let m := 2187 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (2187 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (2187 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (2187 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (2187 * u)) ∣ D)
    (hlt : s < 2 * (2187 * u)) : okB u s = true := by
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
    have heq' : s * sigmaPE q e = 2 * (2187 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 2187 * u * q ^ e < NB := by
      calc 2187 * u * q ^ e = 2187 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (2187 * u) - s) - 1) / (2 * (2187 * u) - s)) = true then
        (s - D + (2 * (2187 * u) - s) - 1) / (2 * (2187 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (2187 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 2187 * (u * q ^ j * T) := by
          have hp : 0 < 2187 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 2187 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 2187 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 2187 * u * q ^ j * q ^ k' ≤ 2187 * (u * q ^ e * T) := by
        calc 2187 * u * q ^ j * q ^ k' ≤ 2187 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 2187 * (u * q ^ e * T) := by ring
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq17 : 17 ≤ q) (hnd : ¬ q ∣ M) (h3 : 3 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 50 * q + 46 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (4 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 3) (by omega) (by omega)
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

private def baseL : List ℕ := [2750517, 1178793, 916839, 750141, 392931, 305613, 250047, 168399, 130977, 107163, 101871, 83349, 56133, 43659, 35721, 33957, 27783, 24057, 18711, 15309, 14553, 11907, 11319, 9261, 8019, 6237, 5103, 4851, 3969, 3773, 3087, 2673, 2187, 2079, 1701, 1617, 1323, 1029, 891, 729, 693, 567, 539, 441, 343, 297, 243, 231, 189, 147, 99, 81, 77, 63, 49, 33, 27, 21, 11, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (8251551 % d) 0 && Nat.blt d 8251551) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 46 && Nat.ble 7492403 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 46 ≤ t → t ≤ 7492403 → ∃ T ⊆ (8251551 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (8251551 : ℕ).properDivisors := by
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 8251551 % d = 0 ∧ d < 8251551) {N : ℕ}
    (hN : 8251551 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (8251551 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 8251551 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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
  · exact ⟨{27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11, 33}, small_sub (by decide) hN hN0, by decide⟩

private lemma sig750141 : ∑ d ∈ Nat.divisors 750141, d = 1312000 := by
  rw [show (750141 : ℕ) = 3 ^ 7 * 7 ^ 3 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma base_sum : ∑ d ∈ (8251551 : ℕ).properDivisors, d = 7492449 := by
  have h := propsum (N := 750141 * 11 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig750141,
    show sigmaPE 11 1 = 12 by rfl, show 750141 * 11 ^ 1 = 8251551 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 1312000 * 12 = 7492449 + 8251551))

private lemma cov_base : Cov 8251551 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma sub750141 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 750141) : R ⊆ Nat.divisors 750141 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private lemma res11 : ∀ c, c < 11 →
    ∃ R ⊆ Nat.divisors 750141, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 11 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub750141 (by decide), by decide⟩
  · exact ⟨{1}, sub750141 (by decide), by decide⟩
  · exact ⟨{189}, sub750141 (by decide), by decide⟩
  · exact ⟨{3}, sub750141 (by decide), by decide⟩
  · exact ⟨{81}, sub750141 (by decide), by decide⟩
  · exact ⟨{27}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub750141 (by decide), by decide⟩
  · exact ⟨{7}, sub750141 (by decide), by decide⟩
  · exact ⟨{63}, sub750141 (by decide), by decide⟩
  · exact ⟨{9}, sub750141 (by decide), by decide⟩
  · exact ⟨{21}, sub750141 (by decide), by decide⟩

private lemma cov11 : ∀ k, Cov (750141 * 11 ^ (k + 1))
  | 0 => by
    rw [show 750141 * 11 ^ (0 + 1) = 8251551 by decide]
    exact cov_base
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov11 k) res11 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨11^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 8251551) (N := 750141 * 11 ^ (k+1)) ⟨11 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at h
      rw [sig750141]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (78732 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 78732 * x * x ≤ 78732 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (2187 * (u * q ^ e)) < s * sigmaPE q e ∧ 2187 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 2187 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (2187 * (u * T)) < s * W ∧ 2187 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (2187 * (u * (q ^ e * T))) = 2 * (2187 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 2187 * (u * (q ^ e * T)) = 2187 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 4000 * u ≤ s) : 4000 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 4000 * (u * q ^ e) = (4000 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 4000 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 78732 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 36 * u ≤ q := by omega
      have h1 : 78732 * u * u ≤ 2187 * (u * T) := by
        calc 78732 * u * u = 2187 * u * (36 * u) := by ring
          _ ≤ 2187 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 2187 * (u * T) := by ring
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
    have e1 : 2 * (2187 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (2187 * u) * (t - 1) ^ ys.length * T
          = 2 * (2187 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 2187 * u * t ^ ys.length ≤ 2187 * u * T := Nat.mul_le_mul_left _ htT
      _ = 2187 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 2187 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    2187 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 2187 * u - 46) / 50 < q := by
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
      (if Nat.blt (s * se) (2 * (2187 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 4000 * u ≤ s)
    (hnext : ∀ u' s', 4000 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 4000 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  4000 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 4000 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 4000 * u' ≤ s' → next u' s' (q + 2) = true →
      LG k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → lqLoop (k' + 1) u s hi next f q = true →
      ∀ (q1 e1 : ℕ) (ys : List (ℕ × ℕ)), ys.length = k' → (hi = 0 ∨ q1 < hi) →
        CSol u s q ((q1, e1) :: ys) → NoFail (u * q1 ^ e1) (s * sigmaPE q1 e1) ys
  | 0, _, _, _, h => by simp [lqLoop] at h
  | f + 1, q, hodd, h17, h => by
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
        rw [if_pos (wheelB_of hq1 h17)] at h1
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, hdef, hrest⟩ := hc
          exact leLoop_sound hq1 hinv (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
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
  | 1, u, s, lo, hi, h, _, h17 => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · have h' : nodeOK 1 u s lo = true := h
      refine ⟨nodeOK_sound h' (by omega) hlen hc, ?_⟩
      have : ys = [] := by simpa using hlen
      subst this
      trivial
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hinv ys hlen hhd hc
    change (nodeOK (k + 2) u s lo && lqLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo) = true at h
    rw [Bool.and_eq_true] at h
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · refine ⟨nodeOK_sound h.1 (by omega) hlen hc, ?_⟩
      have hl : ys.length = k + 1 := by simp at hlen; omega
      refine lqLoop_sound (k' := k + 1) hinv ?_ 1000000 lo hodd h17 h.2 q e ys hl
        (hhd (q, e) (by simp)) hc
      intro q' u' s' hqo hq17 hinv' hn ys' hlen' hc'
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 2187 * u)
    (hs : ∑ d ∈ (2187 * u).divisors, d = s) :
    ∑ d ∈ (2187 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 2187 * (u * q ^ e) = 2187 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 2187 * u) : ¬ q ∣ 2187 * (u * p ^ k) := by
  rw [show 2187 * (u * p ^ k) = 2187 * u * p ^ k by ring]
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
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (2187 * u0).divisors, d = S0)
    (hcov0 : Cov (2187 * u0)) (h8251551 : 8251551 ∣ 2187 * u0)
    (nd0 : ∀ q, q.Prime → 21 ≤ q → ¬ q ∣ 2187 * u0)
    (hroot : Good 4 u0 S0 21 NB) (hlift : LG 4 u0 S0 21)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 21 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 2187 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 21 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
  have hb2 : 91 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 21 * 23 * 25 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 21 * 23 * 25 * 27 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 2187 * u0 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 2187 * u0 ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 2187 * (u0 * q1 ^ e1) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 2187 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 2187 * u0) (by omega)
  have hP1 := propsum (N := 2187 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h8251551 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 21 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 2187 * u := fun u => ⟨729 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (2187 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 2187 * u0 * q1 ^ e1 = 2187 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 2187 * (u0 * q1 ^ e1) * q2 ^ e2 = 2187 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
private theorem near0 : Good 2 431838598037 1888492957440000 411 NB :=
  (chkN_sound [] sk_nil 2 431838598037 1888492957440000 411 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 514194125291 2247767227392000 489 NB :=
  (chkN_sound [] sk_nil 2 514194125291 2247767227392000 489 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 520529165849 2275403709696000 495 NB :=
  (chkN_sound [] sk_nil 2 520529165849 2275403709696000 495 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 526864206407 2303040192000000 501 NB :=
  (chkN_sound [] sk_nil 2 526864206407 2303040192000000 501 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 609219733661 2662314461952000 579 NB :=
  (chkN_sound [] sk_nil 2 609219733661 2662314461952000 579 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 621889814777 2717587426560000 591 NB :=
  (chkN_sound [] sk_nil 2 621889814777 2717587426560000 591 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 640894936451 2800496873472000 609 NB :=
  (chkN_sound [] sk_nil 2 640894936451 2800496873472000 609 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 647229977009 2828133355776000 615 NB :=
  (chkN_sound [] sk_nil 2 647229977009 2828133355776000 615 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 653565017567 2855769838080000 621 NB :=
  (chkN_sound [] sk_nil 2 653565017567 2855769838080000 621 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 666235098683 2911042802688000 633 NB :=
  (chkN_sound [] sk_nil 2 666235098683 2911042802688000 633 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 697910301473 3049225214208000 663 NB :=
  (chkN_sound [] sk_nil 2 697910301473 3049225214208000 663 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 704245342031 3076861696512000 669 NB :=
  (chkN_sound [] sk_nil 2 704245342031 3076861696512000 669 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 710580382589 3104498178816000 675 NB :=
  (chkN_sound [] sk_nil 2 710580382589 3104498178816000 675 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 729585504263 3187407625728000 693 NB :=
  (chkN_sound [] sk_nil 2 729585504263 3187407625728000 693 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 3 1055840093 4606080384000 25 NB :=
  (good_split (chkN_sound [(2, 431838598037, 1888492957440000, 411)] (sk_cons near0 sk_nil) 3 1055840093 4606080384000 25 411 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 514194125291, 2247767227392000, 489), (2, 520529165849, 2275403709696000, 495), (2, 526864206407, 2303040192000000, 501)] (sk_cons near1 (sk_cons near2 (sk_cons near3 sk_nil))) 3 1055840093 4606080384000 411 519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 609219733661, 2662314461952000, 579), (2, 621889814777, 2717587426560000, 591), (2, 640894936451, 2800496873472000, 609), (2, 647229977009, 2828133355776000, 615), (2, 653565017567, 2855769838080000, 621), (2, 666235098683, 2911042802688000, 633), (2, 697910301473, 3049225214208000, 663), (2, 704245342031, 3076861696512000, 669), (2, 710580382589, 3104498178816000, 675), (2, 729585504263, 3187407625728000, 693)] (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 sk_nil)))))))))) 3 1055840093 4606080384000 519 693 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1055840093 4606080384000 693 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near15 : Good 2 25134069653 109855035264000 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 25134069653 109855035264000 91 1599 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25134069653 109855035264000 1599 2583 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25134069653 109855035264000 2583 NB (by decide +kernel) rfl (by decide))))

private theorem near16 : Good 2 32368721693 141285286272000 103 NB :=
  (chkN_sound [] sk_nil 2 32368721693 141285286272000 103 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 326828579 1426154496000 105 NB :=
  (chkN_sound [] sk_nil 2 326828579 1426154496000 105 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 402982811 1755267072000 129 NB :=
  (chkN_sound [] sk_nil 2 402982811 1755267072000 129 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 54453448973 237139324032000 133 NB :=
  (chkN_sound [] sk_nil 2 54453448973 237139324032000 133 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 479137043 2084379648000 153 NB :=
  (chkN_sound [] sk_nil 2 479137043 2084379648000 153 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 498175601 2166657792000 159 NB :=
  (chkN_sound [] sk_nil 2 498175601 2166657792000 159 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 517214159 2248935936000 165 NB :=
  (chkN_sound [] sk_nil 2 517214159 2248935936000 165 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 94967500397 412803161472000 175 NB :=
  (chkN_sound [] sk_nil 2 94967500397 412803161472000 175 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 612406949 2660326656000 195 NB :=
  (chkN_sound [] sk_nil 2 612406949 2660326656000 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near25 : Good 3 3173093 13713024000 31 NB :=
  (good_split (chkN_sound [(2, 25134069653, 109855035264000, 91), (2, 32368721693, 141285286272000, 103), (2, 326828579, 1426154496000, 105), (2, 402982811, 1755267072000, 129), (2, 54453448973, 237139324032000, 133), (2, 479137043, 2084379648000, 153), (2, 498175601, 2166657792000, 159), (2, 517214159, 2248935936000, 165), (2, 94967500397, 412803161472000, 175), (2, 612406949, 2660326656000, 195)] (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 sk_nil)))))))))) 3 3173093 13713024000 31 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3173093 13713024000 195 NB (by decide +kernel) rfl (by decide)))

private theorem near26 : Good 2 274862834939 1199445052416000 105 NB :=
  (chkN_sound [] sk_nil 2 274862834939 1199445052416000 105 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 515034244109 2237426347776000 195 NB :=
  (chkN_sound [] sk_nil 2 515034244109 2237426347776000 195 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 531045671387 2306625100800000 201 NB :=
  (chkN_sound [] sk_nil 2 531045671387 2306625100800000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near29 : Good 3 2668571213 11533125504000 31 NB :=
  (good_split (chkN_sound [(2, 274862834939, 1199445052416000, 105), (2, 515034244109, 2237426347776000, 195), (2, 531045671387, 2306625100800000, 201)] (sk_cons near26 (sk_cons near27 (sk_cons near28 sk_nil))) 3 2668571213 11533125504000 31 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2668571213 11533125504000 201 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near30 : Good 2 7836521 34258944000 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 7836521 34258944000 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7836521 34258944000 1789 2585 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7836521 34258944000 2585 3295 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7836521 34258944000 3295 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near31 : Good 2 35178142769 153822658560000 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 35178142769 153822658560000 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35178142769 153822658560000 1789 3413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35178142769 153822658560000 3413 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near32 : Good 2 589610483 2575970304000 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 589610483 2575970304000 73 1361 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 589610483 2575970304000 1361 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 2 8538299 37281792000 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 8538299 37281792000 75 1071 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8538299 37281792000 1071 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near34 : Good 2 45500595371 198711951360000 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 45500595371 198711951360000 75 1281 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 45500595371 198711951360000 1281 NB (by decide +kernel) rfl (by decide)))

private theorem near35 : Good 2 9240077 40304640000 81 NB :=
  (chkN_sound [] sk_nil 2 9240077 40304640000 81 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 57667320557 251581562880000 81 NB :=
  (chkN_sound [] sk_nil 2 57667320557 251581562880000 81 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 805758107 3513053184000 85 NB :=
  (chkN_sound [] sk_nil 2 805758107 3513053184000 85 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 926463923 4036005888000 91 NB :=
  (chkN_sound [] sk_nil 2 926463923 4036005888000 91 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 1193139563 5190733824000 103 NB :=
  (chkN_sound [] sk_nil 2 1193139563 5190733824000 103 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 14854301 64487424000 129 NB :=
  (chkN_sound [] sk_nil 2 14854301 64487424000 129 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 239585020829 1040182149120000 129 NB :=
  (chkN_sound [] sk_nil 2 239585020829 1040182149120000 129 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 2007202043 8712351744000 133 NB :=
  (chkN_sound [] sk_nil 2 2007202043 8712351744000 133 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 17661413 76578816000 153 NB :=
  (chkN_sound [] sk_nil 2 17661413 76578816000 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near44 : Good 3 116963 503808000 33 NB :=
  (good_split (chkN_sound [(2, 7836521, 34258944000, 69), (2, 35178142769, 153822658560000, 69), (2, 589610483, 2575970304000, 73), (2, 8538299, 37281792000, 75), (2, 45500595371, 198711951360000, 75), (2, 9240077, 40304640000, 81), (2, 57667320557, 251581562880000, 81), (2, 805758107, 3513053184000, 85), (2, 926463923, 4036005888000, 91), (2, 1193139563, 5190733824000, 103)] (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 sk_nil)))))))))) 3 116963 503808000 33 103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 14854301, 64487424000, 129), (2, 239585020829, 1040182149120000, 129), (2, 2007202043, 8712351744000, 133), (2, 17661413, 76578816000, 153)] (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 sk_nil)))) 3 116963 503808000 103 155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 116963 503808000 155 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near45 : Good 2 8205305339 35865083904000 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 8205305339 35865083904000 75 1639 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8205305339 35865083904000 1639 2615 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8205305339 35865083904000 2615 NB (by decide +kernel) rfl (by decide))))

private theorem near46 : Good 2 8879713997 38773063680000 81 NB :=
  (chkN_sound [] sk_nil 2 8879713997 38773063680000 81 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 774333540827 3379557163008000 85 NB :=
  (chkN_sound [] sk_nil 2 774333540827 3379557163008000 85 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 890331830003 3882637664256000 91 NB :=
  (chkN_sound [] sk_nil 2 890331830003 3882637664256000 91 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 11577348629 50404982784000 105 NB :=
  (chkN_sound [] sk_nil 2 11577348629 50404982784000 105 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 1435254025667 6243917242368000 115 NB :=
  (chkN_sound [] sk_nil 2 1435254025667 6243917242368000 115 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 14274983261 62036901888000 129 NB :=
  (chkN_sound [] sk_nil 2 14274983261 62036901888000 129 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 1928921163323 8381282377728000 133 NB :=
  (chkN_sound [] sk_nil 2 1928921163323 8381282377728000 133 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 16972617893 73668820992000 153 NB :=
  (chkN_sound [] sk_nil 2 16972617893 73668820992000 153 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 17647026551 76576800768000 159 NB :=
  (chkN_sound [] sk_nil 2 17647026551 76576800768000 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near55 : Good 3 112401443 484663296000 33 NB :=
  (good_split (chkN_sound [(2, 8205305339, 35865083904000, 75), (2, 8879713997, 38773063680000, 81), (2, 774333540827, 3379557163008000, 85), (2, 890331830003, 3882637664256000, 91), (2, 11577348629, 50404982784000, 105), (2, 1435254025667, 6243917242368000, 115), (2, 14274983261, 62036901888000, 129), (2, 1928921163323, 8381282377728000, 133), (2, 16972617893, 73668820992000, 153), (2, 17647026551, 76576800768000, 159)] (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 sk_nil)))))))))) 3 112401443 484663296000 33 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 112401443 484663296000 159 NB (by decide +kernel) rfl (by decide)))

private theorem near56 : Good 2 485951081 2118481152000 61 NB :=
  (chkN_sound [] sk_nil 2 485951081 2118481152000 61 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 8515661 37092864000 63 NB :=
  (chkN_sound [] sk_nil 2 8515661 37092864000 63 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 9353267 40682496000 69 NB :=
  (chkN_sound [] sk_nil 2 9353267 40682496000 69 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 2813116642721 12238515869952000 69 NB :=
  (chkN_sound [] sk_nil 2 2813116642721 12238515869952000 69 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 703728641 3058964736000 73 NB :=
  (chkN_sound [] sk_nil 2 703728641 3058964736000 73 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 3964422841841 17225842881792000 75 NB :=
  (chkN_sound [] sk_nil 2 3964422841841 17225842881792000 75 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 1105779521 4792756992000 91 NB :=
  (chkN_sound [] sk_nil 2 1105779521 4792756992000 91 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 8758879585841 37963481978112000 91 NB :=
  (chkN_sound [] sk_nil 2 8758879585841 37963481978112000 91 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 1424069801 6163996416000 103 NB :=
  (chkN_sound [] sk_nil 2 1424069801 6163996416000 103 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 14378903 62220288000 105 NB :=
  (chkN_sound [] sk_nil 2 14378903 62220288000 105 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 152545781927 660157255680000 105 NB :=
  (chkN_sound [] sk_nil 2 152545781927 660157255680000 105 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 18298843379201 79161078204672000 109 NB :=
  (chkN_sound [] sk_nil 2 18298843379201 79161078204672000 109 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 19705820433761 85232928767232000 111 NB :=
  (chkN_sound [] sk_nil 2 19705820433761 85232928767232000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 3 139601 598272000 39 NB :=
  (good_split (chkN_sound [(2, 485951081, 2118481152000, 61), (2, 8515661, 37092864000, 63), (2, 9353267, 40682496000, 69), (2, 2813116642721, 12238515869952000, 69), (2, 703728641, 3058964736000, 73), (2, 3964422841841, 17225842881792000, 75)] (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 sk_nil)))))) 3 139601 598272000 39 75 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1105779521, 4792756992000, 91), (2, 8758879585841, 37963481978112000, 91), (2, 1424069801, 6163996416000, 103), (2, 14378903, 62220288000, 105), (2, 152545781927, 660157255680000, 105), (2, 18298843379201, 79161078204672000, 109), (2, 19705820433761, 85232928767232000, 111)] (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 sk_nil))))))) 3 139601 598272000 75 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 139601 598272000 111 NB (by decide +kernel) rfl (by decide))))

private theorem near70 : Good 2 665267029889 2902319178240000 61 NB :=
  (chkN_sound [] sk_nil 2 665267029889 2902319178240000 61 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 963404509529 4190781688320000 73 NB :=
  (chkN_sound [] sk_nil 2 963404509529 4190781688320000 73 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 15097987751 65570611200000 81 NB :=
  (chkN_sound [] sk_nil 2 15097987751 65570611200000 81 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 1513812164249 6566077079040000 91 NB :=
  (chkN_sound [] sk_nil 2 1513812164249 6566077079040000 91 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 1949551557569 8444675089920000 103 NB :=
  (chkN_sound [] sk_nil 2 1949551557569 8444675089920000 103 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 19684718207 85241794560000 105 NB :=
  (chkN_sound [] sk_nil 2 19684718207 85241794560000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near76 : Good 3 191113769 819632640000 39 NB :=
  (good_split (chkN_sound [(2, 665267029889, 2902319178240000, 61), (2, 963404509529, 4190781688320000, 73), (2, 15097987751, 65570611200000, 81), (2, 1513812164249, 6566077079040000, 91), (2, 1949551557569, 8444675089920000, 103), (2, 19684718207, 85241794560000, 105)] (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 sk_nil)))))) 3 191113769 819632640000 39 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 191113769 819632640000 113 NB (by decide +kernel) rfl (by decide)))

private theorem near77 : Good 3 12899136173 55107164544000 45 NB :=
  (chkN_sound [] sk_nil 3 12899136173 55107164544000 45 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 4109261648723 17744362106880000 81 NB :=
  (chkN_sound [] sk_nil 2 4109261648723 17744362106880000 81 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 57416763173 247780032384000 85 NB :=
  (chkN_sound [] sk_nil 2 57416763173 247780032384000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near80 : Good 3 8334557 35534208000 49 NB :=
  (good_split (chkN_sound [(2, 4109261648723, 17744362106880000, 81), (2, 57416763173, 247780032384000, 85)] (sk_cons near78 (sk_cons near79 sk_nil)) 3 8334557 35534208000 49 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8334557 35534208000 85 NB (by decide +kernel) rfl (by decide)))

private theorem near81 : Good 3 13133813 55749504000 61 NB :=
  (chkN_sound [] sk_nil 3 13133813 55749504000 61 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 3 230153 976128000 63 NB :=
  (chkN_sound [] sk_nil 3 230153 976128000 63 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 3 1134778799 4806958080000 69 NB :=
  (chkN_sound [] sk_nil 3 1134778799 4806958080000 69 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 3 19019693 80499072000 73 NB :=
  (chkN_sound [] sk_nil 3 19019693 80499072000 73 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 3 275429 1165056000 75 NB :=
  (chkN_sound [] sk_nil 3 275429 1165056000 75 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 3 1467761141 6209748480000 75 NB :=
  (chkN_sound [] sk_nil 3 1467761141 6209748480000 75 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 3 298067 1259520000 81 NB :=
  (chkN_sound [] sk_nil 3 298067 1259520000 81 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 3 1860236147 7861923840000 81 NB :=
  (chkN_sound [] sk_nil 3 1860236147 7861923840000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near89 : Good 4 3773 15744000 21 NB :=
  (good_split (chkN_sound [(3, 1055840093, 4606080384000, 25), (3, 3173093, 13713024000, 31), (3, 2668571213, 11533125504000, 31), (3, 116963, 503808000, 33), (3, 112401443, 484663296000, 33), (3, 139601, 598272000, 39), (3, 191113769, 819632640000, 39), (3, 12899136173, 55107164544000, 45), (3, 8334557, 35534208000, 49), (3, 13133813, 55749504000, 61)] (sk_cons near14 (sk_cons near25 (sk_cons near29 (sk_cons near44 (sk_cons near55 (sk_cons near69 (sk_cons near76 (sk_cons near77 (sk_cons near80 (sk_cons near81 sk_nil)))))))))) 4 3773 15744000 21 61 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 230153, 976128000, 63), (3, 1134778799, 4806958080000, 69), (3, 19019693, 80499072000, 73), (3, 275429, 1165056000, 75), (3, 1467761141, 6209748480000, 75), (3, 298067, 1259520000, 81), (3, 1860236147, 7861923840000, 81)] (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 sk_nil))))))) 4 3773 15744000 61 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3773 15744000 81 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near90 : Good 2 104048892563 455052988416000 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 104048892563 455052988416000 273 1993 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 104048892563 455052988416000 1993 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near91 : Good 2 106352558081 465090921984000 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 106352558081 465090921984000 279 1999 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 106352558081 465090921984000 1999 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near92 : Good 2 108656223599 475128855552000 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 108656223599 475128855552000 285 2005 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 108656223599 475128855552000 2005 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near93 : Good 2 120174551189 525318523392000 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 120174551189 525318523392000 315 1843 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 120174551189 525318523392000 1843 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near94 : Good 2 127085547743 555432324096000 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 127085547743 555432324096000 333 1705 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 127085547743 555432324096000 1705 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near95 : Good 2 129389213261 565470257664000 339 NB :=
  (good_split (chkN_sound [] sk_nil 2 129389213261 565470257664000 339 1663 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 129389213261 565470257664000 1663 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near96 : Good 2 138603875333 605621991936000 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 138603875333 605621991936000 363 1579 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 138603875333 605621991936000 1579 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near97 : Good 2 140907540851 615659925504000 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 140907540851 615659925504000 369 1585 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 140907540851 615659925504000 1585 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near98 : Good 2 145514871887 635735792640000 381 NB :=
  (good_split (chkN_sound [] sk_nil 2 145514871887 635735792640000 381 1551 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 145514871887 635735792640000 1551 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near99 : Good 2 152425868441 665849593344000 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 152425868441 665849593344000 399 1519 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 152425868441 665849593344000 1519 NB (by decide +kernel) rfl (by decide)))

private theorem near100 : Good 2 157033199477 685925460480000 411 NB :=
  (chkN_sound [] sk_nil 2 157033199477 685925460480000 411 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 161640530513 706001327616000 423 NB :=
  (chkN_sound [] sk_nil 2 161640530513 706001327616000 423 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 175462523621 766228929024000 459 NB :=
  (chkN_sound [] sk_nil 2 175462523621 766228929024000 459 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 186980851211 816418596864000 489 NB :=
  (chkN_sound [] sk_nil 2 186980851211 816418596864000 489 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 189284516729 826456530432000 495 NB :=
  (chkN_sound [] sk_nil 2 189284516729 826456530432000 495 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 191588182247 836494464000000 501 NB :=
  (chkN_sound [] sk_nil 2 191588182247 836494464000000 501 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 200802844319 876646198272000 525 NB :=
  (chkN_sound [] sk_nil 2 200802844319 876646198272000 525 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 203106509837 886684131840000 531 NB :=
  (chkN_sound [] sk_nil 2 203106509837 886684131840000 531 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 207713840873 906759998976000 543 NB :=
  (chkN_sound [] sk_nil 2 207713840873 906759998976000 543 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 226143165017 987063467520000 591 NB :=
  (chkN_sound [] sk_nil 2 226143165017 987063467520000 591 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 242268823643 1057329002496000 633 NB :=
  (chkN_sound [] sk_nil 2 242268823643 1057329002496000 633 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 281431137449 1227973873152000 735 NB :=
  (chkN_sound [] sk_nil 2 281431137449 1227973873152000 735 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 283734802967 1238011806720000 741 NB :=
  (chkN_sound [] sk_nil 2 283734802967 1238011806720000 741 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near113 : Good 3 383944253 1672988928000 31 NB :=
  (good_split (chkN_sound [(2, 104048892563, 455052988416000, 273), (2, 106352558081, 465090921984000, 279), (2, 108656223599, 475128855552000, 285), (2, 120174551189, 525318523392000, 315), (2, 127085547743, 555432324096000, 333), (2, 129389213261, 565470257664000, 339), (2, 138603875333, 605621991936000, 363), (2, 140907540851, 615659925504000, 369), (2, 145514871887, 635735792640000, 381), (2, 152425868441, 665849593344000, 399)] (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 sk_nil)))))))))) 3 383944253 1672988928000 31 399 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 157033199477, 685925460480000, 411), (2, 161640530513, 706001327616000, 423), (2, 175462523621, 766228929024000, 459), (2, 186980851211, 816418596864000, 489), (2, 189284516729, 826456530432000, 495), (2, 191588182247, 836494464000000, 501), (2, 200802844319, 876646198272000, 525), (2, 203106509837, 886684131840000, 531), (2, 207713840873, 906759998976000, 543), (2, 226143165017, 987063467520000, 591)] (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 sk_nil)))))))))) 3 383944253 1672988928000 399 591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 242268823643, 1057329002496000, 633)] (sk_cons near110 sk_nil) 3 383944253 1672988928000 591 641 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 281431137449, 1227973873152000, 735), (2, 283734802967, 1238011806720000, 741)] (sk_cons near111 (sk_cons near112 sk_nil)) 3 383944253 1672988928000 641 741 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 383944253 1672988928000 741 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near114 : Good 2 2137030973 9342615552000 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 2137030973 9342615552000 153 1873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2137030973 9342615552000 1873 2909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2137030973 9342615552000 2909 3861 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2137030973 9342615552000 3861 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 2 2221946111 9711403008000 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 2221946111 9711403008000 159 1627 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2221946111 9711403008000 1627 2601 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2221946111 9711403008000 2601 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 2 2306861249 10080190464000 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 2306861249 10080190464000 165 1491 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2306861249 10080190464000 1491 NB (by decide +kernel) rfl (by decide)))

private theorem near117 : Good 2 394699713947 1724511608832000 169 NB :=
  (chkN_sound [] sk_nil 2 394699713947 1724511608832000 169 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 423570860867 1850268131328000 175 NB :=
  (chkN_sound [] sk_nil 2 423570860867 1850268131328000 175 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 2731436939 11924127744000 195 NB :=
  (chkN_sound [] sk_nil 2 2731436939 11924127744000 195 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 549245265107 2397548716032000 199 NB :=
  (chkN_sound [] sk_nil 2 549245265107 2397548716032000 199 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 2816352077 12292915200000 201 NB :=
  (chkN_sound [] sk_nil 2 2816352077 12292915200000 201 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 2986182353 13030490112000 213 NB :=
  (chkN_sound [] sk_nil 2 2986182353 13030490112000 213 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 3240927767 14136852480000 231 NB :=
  (chkN_sound [] sk_nil 2 3240927767 14136852480000 231 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 934759991627 4075531640832000 259 NB :=
  (chkN_sound [] sk_nil 2 934759991627 4075531640832000 259 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 1024090716803 4464233619456000 271 NB :=
  (chkN_sound [] sk_nil 2 1024090716803 4464233619456000 271 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 3835333733 16718364672000 273 NB :=
  (chkN_sound [] sk_nil 2 3835333733 16718364672000 273 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 3920248871 17087152128000 279 NB :=
  (chkN_sound [] sk_nil 2 3920248871 17087152128000 279 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 1117497368603 4870637395968000 283 NB :=
  (chkN_sound [] sk_nil 2 1117497368603 4870637395968000 283 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 4005164009 17455939584000 285 NB :=
  (chkN_sound [] sk_nil 2 4005164009 17455939584000 285 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 4090079147 17824727040000 291 NB :=
  (chkN_sound [] sk_nil 2 4090079147 17824727040000 291 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 1214979947027 5294742970368000 295 NB :=
  (chkN_sound [] sk_nil 2 1214979947027 5294742970368000 295 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 1368846177083 5964092203008000 313 NB :=
  (chkN_sound [] sk_nil 2 1368846177083 5964092203008000 313 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 4429739699 19299876864000 315 NB :=
  (chkN_sound [] sk_nil 2 4429739699 19299876864000 315 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 2076019446347 9039779586048000 385 NB :=
  (chkN_sound [] sk_nil 2 2076019446347 9039779586048000 385 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 5618551631 24462901248000 399 NB :=
  (chkN_sound [] sk_nil 2 5618551631 24462901248000 399 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 5788381907 25200476160000 411 NB :=
  (chkN_sound [] sk_nil 2 5788381907 25200476160000 411 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 2484631090403 10816597549056000 421 NB :=
  (chkN_sound [] sk_nil 2 2484631090403 10816597549056000 421 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near138 : Good 3 14152523 61464576000 33 NB :=
  (good_split (chkN_sound [(2, 2137030973, 9342615552000, 153), (2, 2221946111, 9711403008000, 159), (2, 2306861249, 10080190464000, 165), (2, 394699713947, 1724511608832000, 169), (2, 423570860867, 1850268131328000, 175), (2, 2731436939, 11924127744000, 195), (2, 549245265107, 2397548716032000, 199), (2, 2816352077, 12292915200000, 201), (2, 2986182353, 13030490112000, 213), (2, 3240927767, 14136852480000, 231)] (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 sk_nil)))))))))) 3 14152523 61464576000 33 231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 934759991627, 4075531640832000, 259), (2, 1024090716803, 4464233619456000, 271), (2, 3835333733, 16718364672000, 273), (2, 3920248871, 17087152128000, 279), (2, 1117497368603, 4870637395968000, 283), (2, 4005164009, 17455939584000, 285), (2, 4090079147, 17824727040000, 291), (2, 1214979947027, 5294742970368000, 295), (2, 1368846177083, 5964092203008000, 313), (2, 4429739699, 19299876864000, 315)] (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 sk_nil)))))))))) 3 14152523 61464576000 231 315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2076019446347, 9039779586048000, 385), (2, 5618551631, 24462901248000, 399), (2, 5788381907, 25200476160000, 411), (2, 2484631090403, 10816597549056000, 421)] (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 sk_nil)))) 3 14152523 61464576000 315 421 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14152523 61464576000 421 NB (by decide +kernel) rfl (by decide)))))

private theorem near139 : Good 3 13600574603 59128922112000 33 NB :=
  (chkN_sound [] sk_nil 3 13600574603 59128922112000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near140 : Good 2 116367065969 508953580032000 85 NB :=
  (good_split (chkN_sound [] sk_nil 2 116367065969 508953580032000 85 1805 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 116367065969 508953580032000 1805 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near141 : Good 2 133799322041 584716353024000 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 133799322041 584716353024000 91 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 133799322041 584716353024000 1515 NB (by decide +kernel) rfl (by decide)))

private theorem near142 : Good 2 172312445921 752007562752000 103 NB :=
  (chkN_sound [] sk_nil 2 172312445921 752007562752000 103 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 1739847263 7590875136000 105 NB :=
  (chkN_sound [] sk_nil 2 1739847263 7590875136000 105 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 289878824081 1262201958912000 133 NB :=
  (chkN_sound [] sk_nil 2 289878824081 1262201958912000 133 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 2550649871 11094355968000 153 NB :=
  (chkN_sound [] sk_nil 2 2550649871 11094355968000 153 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 2652000197 11532291072000 159 NB :=
  (chkN_sound [] sk_nil 2 2652000197 11532291072000 159 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 2753350523 11970226176000 165 NB :=
  (chkN_sound [] sk_nil 2 2753350523 11970226176000 165 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 471093206969 2047857535488000 169 NB :=
  (chkN_sound [] sk_nil 2 471093206969 2047857535488000 169 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 505552317809 2197193405952000 175 NB :=
  (chkN_sound [] sk_nil 2 505552317809 2197193405952000 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 3 16891721 72989184000 39 NB :=
  (good_split (chkN_sound [(2, 116367065969, 508953580032000, 85), (2, 133799322041, 584716353024000, 91), (2, 172312445921, 752007562752000, 103), (2, 1739847263, 7590875136000, 105), (2, 289878824081, 1262201958912000, 133), (2, 2550649871, 11094355968000, 153), (2, 2652000197, 11532291072000, 159), (2, 2753350523, 11970226176000, 165), (2, 471093206969, 2047857535488000, 169), (2, 505552317809, 2197193405952000, 175)] (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 sk_nil)))))))))) 3 16891721 72989184000 39 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 16891721 72989184000 175 NB (by decide +kernel) rfl (by decide)))

private theorem near151 : Good 2 3769336865987 16399209861120000 165 NB :=
  (chkN_sound [] sk_nil 2 3769336865987 16399209861120000 165 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 4601828443751 19999036416000000 201 NB :=
  (chkN_sound [] sk_nil 2 4601828443751 19999036416000000 201 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 4879325636339 21198978600960000 213 NB :=
  (chkN_sound [] sk_nil 2 4879325636339 21198978600960000 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near154 : Good 3 23124766049 99995182080000 39 NB :=
  (good_split (chkN_sound [(2, 3769336865987, 16399209861120000, 165), (2, 4601828443751, 19999036416000000, 201), (2, 4879325636339, 21198978600960000, 213)] (sk_cons near151 (sk_cons near152 (sk_cons near153 sk_nil))) 3 23124766049 99995182080000 39 221 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 23124766049 99995182080000 221 NB (by decide +kernel) rfl (by decide)))

private theorem near155 : Good 2 67568253599 294791789568000 69 NB :=
  (chkN_sound [] sk_nil 2 67568253599 294791789568000 69 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 79670030363 346813870080000 81 NB :=
  (chkN_sound [] sk_nil 2 79670030363 346813870080000 81 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 10287518730797 44665291292928000 103 NB :=
  (chkN_sound [] sk_nil 2 10287518730797 44665291292928000 103 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 103873583891 450858031104000 105 NB :=
  (chkN_sound [] sk_nil 2 103873583891 450858031104000 105 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 12877298958293 55850038603008000 115 NB :=
  (chkN_sound [] sk_nil 2 12877298958293 55850038603008000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near160 : Good 3 1008481397 4335173376000 49 NB :=
  (good_split (chkN_sound [(2, 67568253599, 294791789568000, 69), (2, 79670030363, 346813870080000, 81), (2, 10287518730797, 44665291292928000, 103), (2, 103873583891, 450858031104000, 105), (2, 12877298958293, 55850038603008000, 115)] (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 sk_nil))))) 3 1008481397 4335173376000 49 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1008481397 4335173376000 125 NB (by decide +kernel) rfl (by decide)))

private theorem near161 : Good 2 163686711419 707349706752000 105 NB :=
  (chkN_sound [] sk_nil 2 163686711419 707349706752000 105 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 201827304371 870584254464000 129 NB :=
  (chkN_sound [] sk_nil 2 201827304371 870584254464000 129 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 3 1589191373 6801439488000 61 NB :=
  (chkN_sound [(2, 163686711419, 707349706752000, 105), (2, 201827304371, 870584254464000, 129)] (sk_cons near161 (sk_cons near162 sk_nil)) 3 1589191373 6801439488000 61 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 3 30587711 130612224000 69 NB :=
  (chkN_sound [] sk_nil 3 30587711 130612224000 69 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 3 33326909 142136832000 75 NB :=
  (chkN_sound [] sk_nil 3 33326909 142136832000 75 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 3 36066107 153661440000 81 NB :=
  (chkN_sound [] sk_nil 3 36066107 153661440000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near167 : Good 4 456533 1920768000 21 NB :=
  (good_split (chkN_sound [(3, 383944253, 1672988928000, 31), (3, 14152523, 61464576000, 33), (3, 13600574603, 59128922112000, 33), (3, 16891721, 72989184000, 39), (3, 23124766049, 99995182080000, 39), (3, 1008481397, 4335173376000, 49), (3, 1589191373, 6801439488000, 61), (3, 30587711, 130612224000, 69), (3, 33326909, 142136832000, 75), (3, 36066107, 153661440000, 81)] (sk_cons near113 (sk_cons near138 (sk_cons near139 (sk_cons near150 (sk_cons near154 (sk_cons near160 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 sk_nil)))))))))) 4 456533 1920768000 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 456533 1920768000 81 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near168 : Good 2 30728779697 134385273600000 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 30728779697 134385273600000 213 1933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30728779697 134385273600000 1933 3653 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30728779697 134385273600000 3653 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near169 : Good 2 33350192183 145795344000000 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 33350192183 145795344000000 231 1915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33350192183 145795344000000 1915 2891 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33350192183 145795344000000 2891 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near170 : Good 2 39466821317 172418841600000 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 39466821317 172418841600000 273 1501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39466821317 172418841600000 1501 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 2 40340625479 176222198400000 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 40340625479 176222198400000 279 1459 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40340625479 176222198400000 1459 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 2 41214429641 180025555200000 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 41214429641 180025555200000 285 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41214429641 180025555200000 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near173 : Good 2 45583450451 199042339200000 315 NB :=
  (chkN_sound [] sk_nil 2 45583450451 199042339200000 315 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 48204862937 210452409600000 333 NB :=
  (chkN_sound [] sk_nil 2 48204862937 210452409600000 333 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 49078667099 214255766400000 339 NB :=
  (chkN_sound [] sk_nil 2 49078667099 214255766400000 339 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 52573883747 229469193600000 363 NB :=
  (chkN_sound [] sk_nil 2 52573883747 229469193600000 363 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 53447687909 233272550400000 369 NB :=
  (chkN_sound [] sk_nil 2 53447687909 233272550400000 369 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 59564317043 259896048000000 411 NB :=
  (chkN_sound [] sk_nil 2 59564317043 259896048000000 411 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 61311925367 267502761600000 423 NB :=
  (chkN_sound [] sk_nil 2 61311925367 267502761600000 423 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near180 : Good 3 145634027 633892800000 31 NB :=
  (good_split (chkN_sound [(2, 30728779697, 134385273600000, 213), (2, 33350192183, 145795344000000, 231), (2, 39466821317, 172418841600000, 273), (2, 40340625479, 176222198400000, 279), (2, 41214429641, 180025555200000, 285), (2, 45583450451, 199042339200000, 315), (2, 48204862937, 210452409600000, 333), (2, 49078667099, 214255766400000, 339), (2, 52573883747, 229469193600000, 363), (2, 53447687909, 233272550400000, 369)] (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 sk_nil)))))))))) 3 145634027 633892800000 31 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 59564317043, 259896048000000, 411), (2, 61311925367, 267502761600000, 423)] (sk_cons near178 (sk_cons near179 sk_nil)) 3 145634027 633892800000 369 431 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 145634027 633892800000 431 515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 145634027 633892800000 515 NB (by decide +kernel) rfl (by decide)))))

private theorem near181 : Good 2 1313473289513 5742054539520000 313 NB :=
  (chkN_sound [] sk_nil 2 1313473289513 5742054539520000 313 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 1321920063079 5778862581440000 315 NB :=
  (chkN_sound [] sk_nil 2 1321920063079 5778862581440000 315 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 1338813610211 5852478665280000 319 NB :=
  (chkN_sound [] sk_nil 2 1338813610211 5852478665280000 319 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 1397941025173 6110134958720000 333 NB :=
  (chkN_sound [] sk_nil 2 1397941025173 6110134958720000 333 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 1423281345871 6220559084480000 339 NB :=
  (chkN_sound [] sk_nil 2 1423281345871 6220559084480000 339 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 1490855534399 6515023419840000 355 NB :=
  (chkN_sound [] sk_nil 2 1490855534399 6515023419840000 355 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 1524642628663 6662255587520000 363 NB :=
  (chkN_sound [] sk_nil 2 1524642628663 6662255587520000 363 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 1549982949361 6772679713280000 369 NB :=
  (chkN_sound [] sk_nil 2 1549982949361 6772679713280000 369 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near189 : Good 3 4223386783 18404020960000 31 NB :=
  (good_split (chkN_sound [(2, 1313473289513, 5742054539520000, 313), (2, 1321920063079, 5778862581440000, 315), (2, 1338813610211, 5852478665280000, 319), (2, 1397941025173, 6110134958720000, 333), (2, 1423281345871, 6220559084480000, 339), (2, 1490855534399, 6515023419840000, 355), (2, 1524642628663, 6662255587520000, 363), (2, 1549982949361, 6772679713280000, 369)] (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 sk_nil)))))))) 3 4223386783 18404020960000 31 371 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4223386783 18404020960000 371 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near190 : Good 2 23195985197 101422848000000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 23195985197 101422848000000 151 1871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23195985197 101422848000000 1871 3219 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23195985197 101422848000000 3219 4171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23195985197 101422848000000 4171 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near191 : Good 2 23507340703 102775152640000 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 23507340703 102775152640000 153 1873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23507340703 102775152640000 1873 2813 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23507340703 102775152640000 2813 3573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23507340703 102775152640000 3573 4333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23507340703 102775152640000 4333 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near192 : Good 2 24441407221 106832066560000 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 24441407221 106832066560000 159 1615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24441407221 106832066560000 1615 2363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24441407221 106832066560000 2363 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near193 : Good 2 25375473739 110888980480000 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 25375473739 110888980480000 165 1425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25375473739 110888980480000 1425 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near194 : Good 2 26932251269 117650503680000 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 26932251269 117650503680000 175 1403 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 26932251269 117650503680000 1403 NB (by decide +kernel) rfl (by decide)))

private theorem near195 : Good 2 29734450823 129821245440000 193 NB :=
  (chkN_sound [] sk_nil 2 29734450823 129821245440000 193 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 30045806329 131173550080000 195 NB :=
  (chkN_sound [] sk_nil 2 30045806329 131173550080000 195 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 30979872847 135230464000000 201 NB :=
  (chkN_sound [] sk_nil 2 30979872847 135230464000000 201 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 32848005883 143344291840000 213 NB :=
  (chkN_sound [] sk_nil 2 32848005883 143344291840000 213 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 35338849931 154162728960000 229 NB :=
  (chkN_sound [] sk_nil 2 35338849931 154162728960000 229 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 35650205437 155515033600000 231 NB :=
  (chkN_sound [] sk_nil 2 35650205437 155515033600000 231 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 42188671063 183913431040000 273 NB :=
  (chkN_sound [] sk_nil 2 42188671063 183913431040000 273 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 43122737581 187970344960000 279 NB :=
  (chkN_sound [] sk_nil 2 43122737581 187970344960000 279 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 43745448593 190674954240000 283 NB :=
  (chkN_sound [] sk_nil 2 43745448593 190674954240000 283 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 44056804099 192027258880000 285 NB :=
  (chkN_sound [] sk_nil 2 44056804099 192027258880000 285 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 44990870617 196084172800000 291 NB :=
  (chkN_sound [] sk_nil 2 44990870617 196084172800000 291 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 48415781183 210959523840000 313 NB :=
  (chkN_sound [] sk_nil 2 48415781183 210959523840000 313 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 48727136689 212311828480000 315 NB :=
  (chkN_sound [] sk_nil 2 48727136689 212311828480000 315 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 49349847701 215016437760000 319 NB :=
  (chkN_sound [] sk_nil 2 49349847701 215016437760000 319 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 51529336243 224482570240000 333 NB :=
  (chkN_sound [] sk_nil 2 51529336243 224482570240000 333 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 61804067941 269108623360000 399 NB :=
  (chkN_sound [] sk_nil 2 61804067941 269108623360000 399 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 62426778953 271813232640000 403 NB :=
  (chkN_sound [] sk_nil 2 62426778953 271813232640000 403 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 65540334013 285336279040000 423 NB :=
  (chkN_sound [] sk_nil 2 65540334013 285336279040000 423 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near213 : Good 3 155677753 676152320000 33 NB :=
  (good_split (chkN_sound [(2, 23195985197, 101422848000000, 151), (2, 23507340703, 102775152640000, 153), (2, 24441407221, 106832066560000, 159), (2, 25375473739, 110888980480000, 165), (2, 26932251269, 117650503680000, 175), (2, 29734450823, 129821245440000, 193), (2, 30045806329, 131173550080000, 195), (2, 30979872847, 135230464000000, 201), (2, 32848005883, 143344291840000, 213), (2, 35338849931, 154162728960000, 229)] (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 sk_nil)))))))))) 3 155677753 676152320000 33 229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 35650205437, 155515033600000, 231), (2, 42188671063, 183913431040000, 273), (2, 43122737581, 187970344960000, 279), (2, 43745448593, 190674954240000, 283), (2, 44056804099, 192027258880000, 285), (2, 44990870617, 196084172800000, 291), (2, 48415781183, 210959523840000, 313), (2, 48727136689, 212311828480000, 315), (2, 49349847701, 215016437760000, 319), (2, 51529336243, 224482570240000, 333)] (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 sk_nil)))))))))) 3 155677753 676152320000 229 333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 61804067941, 269108623360000, 399), (2, 62426778953, 271813232640000, 403), (2, 65540334013, 285336279040000, 423)] (sk_cons near210 (sk_cons near211 (sk_cons near212 sk_nil))) 3 155677753 676152320000 333 425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 155677753 676152320000 425 NB (by decide +kernel) rfl (by decide)))))

private theorem near214 : Good 2 1105156368547 4825825886400000 231 NB :=
  (chkN_sound [] sk_nil 2 1105156368547 4825825886400000 231 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 1307848802953 5707063656960000 273 NB :=
  (chkN_sound [] sk_nil 2 1307848802953 5707063656960000 273 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 1336804865011 5832954767040000 279 NB :=
  (chkN_sound [] sk_nil 2 1336804865011 5832954767040000 279 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 1365760927069 5958845877120000 285 NB :=
  (chkN_sound [] sk_nil 2 1365760927069 5958845877120000 285 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 1394716989127 6084736987200000 291 NB :=
  (chkN_sound [] sk_nil 2 1394716989127 6084736987200000 291 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 1915926106171 8350776968640000 399 NB :=
  (chkN_sound [] sk_nil 2 1915926106171 8350776968640000 399 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 2031750354403 8854341408960000 423 NB :=
  (chkN_sound [] sk_nil 2 2031750354403 8854341408960000 423 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near221 : Good 3 4826010343 20981851680000 33 NB :=
  (good_split (chkN_sound [(2, 1105156368547, 4825825886400000, 231), (2, 1307848802953, 5707063656960000, 273), (2, 1336804865011, 5832954767040000, 279), (2, 1365760927069, 5958845877120000, 285), (2, 1394716989127, 6084736987200000, 291)] (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 sk_nil))))) 3 4826010343 20981851680000 33 299 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1915926106171, 8350776968640000, 399), (2, 2031750354403, 8854341408960000, 423)] (sk_cons near219 (sk_cons near220 sk_nil)) 3 4826010343 20981851680000 299 437 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4826010343 20981851680000 437 NB (by decide +kernel) rfl (by decide))))

private theorem near222 : Good 2 18766702031 81898949760000 103 NB :=
  (chkN_sound [] sk_nil 2 18766702031 81898949760000 103 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 1895436905131 8272596856640000 103 NB :=
  (chkN_sound [] sk_nil 2 1895436905131 8272596856640000 103 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 19138319893 83504811520000 105 NB :=
  (chkN_sound [] sk_nil 2 19138319893 83504811520000 105 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 1971246948979 8601798517440000 105 NB :=
  (chkN_sound [] sk_nil 2 1971246948979 8601798517440000 105 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 20996409203 91534120320000 115 NB :=
  (chkN_sound [] sk_nil 2 20996409203 91534120320000 115 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 2372594239939 10344158527040000 115 NB :=
  (chkN_sound [] sk_nil 2 2372594239939 10344158527040000 115 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 23597734237 102775152640000 129 NB :=
  (chkN_sound [] sk_nil 2 23597734237 102775152640000 129 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 2996912248099 13053247316160000 129 NB :=
  (chkN_sound [] sk_nil 2 2996912248099 13053247316160000 129 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 3188667064891 13885083707840000 133 NB :=
  (chkN_sound [] sk_nil 2 3188667064891 13885083707840000 133 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 25455823547 110804461440000 139 NB :=
  (chkN_sound [] sk_nil 2 25455823547 110804461440000 139 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 29172002167 126863079040000 159 NB :=
  (chkN_sound [] sk_nil 2 29172002167 126863079040000 159 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 30286855753 131680664320000 165 NB :=
  (chkN_sound [] sk_nil 2 30286855753 131680664320000 165 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 5182025276659 22527831700160000 169 NB :=
  (chkN_sound [] sk_nil 2 5182025276659 22527831700160000 169 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 32144945063 139709973120000 175 NB :=
  (chkN_sound [] sk_nil 2 32144945063 139709973120000 175 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 5561075495899 24170628280640000 175 NB :=
  (chkN_sound [] sk_nil 2 5561075495899 24170628280640000 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near237 : Good 3 185808931 802930880000 39 NB :=
  (good_split (chkN_sound [(2, 18766702031, 81898949760000, 103), (2, 1895436905131, 8272596856640000, 103), (2, 19138319893, 83504811520000, 105), (2, 1971246948979, 8601798517440000, 105), (2, 20996409203, 91534120320000, 115), (2, 2372594239939, 10344158527040000, 115), (2, 23597734237, 102775152640000, 129), (2, 2996912248099, 13053247316160000, 129), (2, 3188667064891, 13885083707840000, 133), (2, 25455823547, 110804461440000, 139)] (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 sk_nil)))))))))) 3 185808931 802930880000 39 139 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 29172002167, 126863079040000, 159), (2, 30286855753, 131680664320000, 165), (2, 5182025276659, 22527831700160000, 169), (2, 32144945063, 139709973120000, 175), (2, 5561075495899, 24170628280640000, 175)] (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 sk_nil))))) 3 185808931 802930880000 139 185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 185808931 802930880000 185 NB (by decide +kernel) rfl (by decide))))

private theorem near238 : Good 2 677836002151 2959899040320000 75 NB :=
  (chkN_sound [] sk_nil 2 677836002151 2959899040320000 75 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 733548550273 3199890854400000 81 NB :=
  (chkN_sound [] sk_nil 2 733548550273 3199890854400000 81 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 1457811675859 6319784437440000 159 NB :=
  (chkN_sound [] sk_nil 2 1457811675859 6319784437440000 159 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 1513524223981 6559776251520000 165 NB :=
  (chkN_sound [] sk_nil 2 1513524223981 6559776251520000 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 3 9285424687 39998635680000 45 NB :=
  (good_split (chkN_sound [(2, 677836002151, 2959899040320000, 75), (2, 733548550273, 3199890854400000, 81), (2, 1457811675859, 6319784437440000, 159), (2, 1513524223981, 6559776251520000, 165)] (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 sk_nil)))) 3 9285424687 39998635680000 45 189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9285424687 39998635680000 189 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near243 : Good 2 14397681221 62882165760000 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 14397681221 62882165760000 63 1305 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14397681221 62882165760000 1305 NB (by decide +kernel) rfl (by decide)))

private theorem near244 : Good 2 15813846587 68967536640000 69 NB :=
  (chkN_sound [] sk_nil 2 15813846587 68967536640000 69 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 17230011953 75052907520000 75 NB :=
  (chkN_sound [] sk_nil 2 17230011953 75052907520000 75 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 18646177319 81138278400000 81 NB :=
  (chkN_sound [] sk_nil 2 18646177319 81138278400000 81 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 1625993867729 7072215191040000 85 NB :=
  (chkN_sound [] sk_nil 2 1625993867729 7072215191040000 85 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 1869574310681 8124984353280000 91 NB :=
  (chkN_sound [] sk_nil 2 1869574310681 8124984353280000 91 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 2407717149761 10449596029440000 103 NB :=
  (chkN_sound [] sk_nil 2 2407717149761 10449596029440000 103 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 24310838783 105479761920000 105 NB :=
  (chkN_sound [] sk_nil 2 24310838783 105479761920000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near251 : Good 3 236027561 1014228480000 49 NB :=
  (good_split (chkN_sound [(2, 14397681221, 62882165760000, 63), (2, 15813846587, 68967536640000, 69), (2, 17230011953, 75052907520000, 75), (2, 18646177319, 81138278400000, 81), (2, 1625993867729, 7072215191040000, 85), (2, 1869574310681, 8124984353280000, 91), (2, 2407717149761, 10449596029440000, 103), (2, 24310838783, 105479761920000, 105)] (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 sk_nil)))))))) 3 236027561 1014228480000 49 127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 236027561 1014228480000 127 NB (by decide +kernel) rfl (by decide)))

private theorem near252 : Good 2 743250789589 3242911045760000 69 NB :=
  (chkN_sound [] sk_nil 2 743250789589 3242911045760000 69 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 59116171010743 257668358532960000 75 NB :=
  (chkN_sound [] sk_nil 2 59116171010743 257668358532960000 75 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 1519781465279 6581201828160000 139 NB :=
  (chkN_sound [] sk_nil 2 1519781465279 6581201828160000 139 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 1652901009683 7153480248000000 151 NB :=
  (chkN_sound [] sk_nil 2 1652901009683 7153480248000000 151 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 1675087600417 7248859984640000 153 NB :=
  (chkN_sound [] sk_nil 2 1675087600417 7248859984640000 153 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 1741647372619 7534999194560000 159 NB :=
  (chkN_sound [] sk_nil 2 1741647372619 7534999194560000 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near258 : Good 3 11093295367 47689868320000 49 NB :=
  (good_split (chkN_sound [(2, 743250789589, 3242911045760000, 69), (2, 59116171010743, 257668358532960000, 75)] (sk_cons near252 (sk_cons near253 sk_nil)) 3 11093295367 47689868320000 49 75 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1519781465279, 6581201828160000, 139), (2, 1652901009683, 7153480248000000, 151), (2, 1675087600417, 7248859984640000, 153), (2, 1741647372619, 7534999194560000, 159)] (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 sk_nil)))) 3 11093295367 47689868320000 75 163 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11093295367 47689868320000 163 NB (by decide +kernel) rfl (by decide))))

private theorem near259 : Good 2 23406903443 101422848000000 81 NB :=
  (chkN_sound [] sk_nil 2 23406903443 101422848000000 81 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 2041141238213 8840268988800000 85 NB :=
  (chkN_sound [] sk_nil 2 2041141238213 8840268988800000 85 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 2346912432557 10156230441600000 91 NB :=
  (chkN_sound [] sk_nil 2 2346912432557 10156230441600000 91 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 30517861451 131849702400000 105 NB :=
  (chkN_sound [] sk_nil 2 30517861451 131849702400000 105 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 3783325950173 16332881884800000 115 NB :=
  (chkN_sound [] sk_nil 2 3783325950173 16332881884800000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 3 296289917 1267785600000 61 NB :=
  (good_split (chkN_sound [(2, 23406903443, 101422848000000, 81), (2, 2041141238213, 8840268988800000, 85), (2, 2346912432557, 10156230441600000, 91), (2, 30517861451, 131849702400000, 105), (2, 3783325950173, 16332881884800000, 115)] (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 sk_nil))))) 3 296289917 1267785600000 61 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 296289917 1267785600000 123 NB (by decide +kernel) rfl (by decide)))

private theorem near265 : Good 2 1765591615403 7631688976320000 103 NB :=
  (chkN_sound [] sk_nil 2 1765591615403 7631688976320000 103 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 1800553825609 7781329936640000 105 NB :=
  (chkN_sound [] sk_nil 2 1800553825609 7781329936640000 105 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 1975364876639 8529534738240000 115 NB :=
  (chkN_sound [] sk_nil 2 1975364876639 8529534738240000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near268 : Good 3 17481105103 74820480160000 61 NB :=
  (good_split (chkN_sound [(2, 1765591615403, 7631688976320000, 103), (2, 1800553825609, 7781329936640000, 105), (2, 1975364876639, 8529534738240000, 115)] (sk_cons near265 (sk_cons near266 (sk_cons near267 sk_nil))) 3 17481105103 74820480160000 61 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17481105103 74820480160000 133 NB (by decide +kernel) rfl (by decide)))

private theorem near269 : Good 2 24200357797 104803609600000 81 NB :=
  (chkN_sound [] sk_nil 2 24200357797 104803609600000 81 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 2110332466627 9134944621760000 85 NB :=
  (chkN_sound [] sk_nil 2 2110332466627 9134944621760000 85 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 2426468786203 10494771456320000 91 NB :=
  (chkN_sound [] sk_nil 2 2426468786203 10494771456320000 91 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 2882293246987 12454598955840000 99 NB :=
  (chkN_sound [] sk_nil 2 2882293246987 12454598955840000 99 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 30939697943 133624602240000 103 NB :=
  (chkN_sound [] sk_nil 2 30939697943 133624602240000 103 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 3124909492243 13497394871360000 103 NB :=
  (chkN_sound [] sk_nil 2 3124909492243 13497394871360000 103 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 31552365229 136244692480000 105 NB :=
  (chkN_sound [] sk_nil 2 31552365229 136244692480000 105 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 34615701659 149345143680000 115 NB :=
  (chkN_sound [] sk_nil 2 34615701659 149345143680000 115 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 3911574287467 16877311280960000 115 NB :=
  (chkN_sound [] sk_nil 2 3911574287467 16877311280960000 115 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 38904372661 167685775360000 129 NB :=
  (chkN_sound [] sk_nil 2 38904372661 167685775360000 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near279 : Good 3 306333643 1310045120000 63 NB :=
  (good_split (chkN_sound [(2, 24200357797, 104803609600000, 81), (2, 2110332466627, 9134944621760000, 85), (2, 2426468786203, 10494771456320000, 91), (2, 2882293246987, 12454598955840000, 99), (2, 30939697943, 133624602240000, 103), (2, 3124909492243, 13497394871360000, 103), (2, 31552365229, 136244692480000, 105), (2, 34615701659, 149345143680000, 115), (2, 3911574287467, 16877311280960000, 115), (2, 38904372661, 167685775360000, 129)] (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 sk_nil)))))))))) 3 306333643 1310045120000 63 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 306333643 1310045120000 129 NB (by decide +kernel) rfl (by decide)))

private theorem near280 : Good 3 18686352223 79933882080000 63 NB :=
  (chkN_sound [] sk_nil 3 18686352223 79933882080000 63 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 33982946921 146556015360000 103 NB :=
  (chkN_sound [] sk_nil 2 33982946921 146556015360000 103 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 3432277639021 14803594375040000 103 NB :=
  (chkN_sound [] sk_nil 2 3432277639021 14803594375040000 103 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 34655876563 149429662720000 105 NB :=
  (chkN_sound [] sk_nil 2 34655876563 149429662720000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near284 : Good 3 336464821 1436823680000 69 NB :=
  (good_split (chkN_sound [(2, 33982946921, 146556015360000, 103), (2, 3432277639021, 14803594375040000, 103), (2, 34655876563, 149429662720000, 105)] (sk_cons near281 (sk_cons near282 (sk_cons near283 sk_nil))) 3 336464821 1436823680000 69 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 336464821 1436823680000 105 NB (by decide +kernel) rfl (by decide)))

private theorem near285 : Good 3 366595999 1563602240000 75 NB :=
  (chkN_sound [] sk_nil 3 366595999 1563602240000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near286 : Good 4 5021863 21129760000 21 NB :=
  (good_split (chkN_sound [(3, 145634027, 633892800000, 31), (3, 4223386783, 18404020960000, 31), (3, 155677753, 676152320000, 33), (3, 4826010343, 20981851680000, 33), (3, 185808931, 802930880000, 39), (3, 9285424687, 39998635680000, 45), (3, 236027561, 1014228480000, 49), (3, 11093295367, 47689868320000, 49), (3, 296289917, 1267785600000, 61), (3, 17481105103, 74820480160000, 61)] (sk_cons near180 (sk_cons near189 (sk_cons near213 (sk_cons near221 (sk_cons near237 (sk_cons near242 (sk_cons near251 (sk_cons near258 (sk_cons near264 (sk_cons near268 sk_nil)))))))))) 4 5021863 21129760000 21 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 306333643, 1310045120000, 63), (3, 18686352223, 79933882080000, 63), (3, 336464821, 1436823680000, 69), (3, 366595999, 1563602240000, 75)] (sk_cons near279 (sk_cons near280 (sk_cons near284 (sk_cons near285 sk_nil)))) 4 5021863 21129760000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near287 : Good 2 3748564614487 16362986905600000 201 NB :=
  (chkN_sound [] sk_nil 2 3748564614487 16362986905600000 201 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 3974608711843 17344766119936000 213 NB :=
  (chkN_sound [] sk_nil 2 3974608711843 17344766119936000 213 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 4276000841651 18653805072384000 229 NB :=
  (chkN_sound [] sk_nil 2 4276000841651 18653805072384000 229 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 4313674857877 18817434941440000 231 NB :=
  (chkN_sound [] sk_nil 2 4313674857877 18817434941440000 231 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 4502044939007 19635584286720000 241 NB :=
  (chkN_sound [] sk_nil 2 4502044939007 19635584286720000 241 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 4841111085041 21108253108224000 259 NB :=
  (chkN_sound [] sk_nil 2 4841111085041 21108253108224000 259 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near293 : Good 3 18837008113 81814934528000 33 NB :=
  (good_split (chkN_sound [(2, 3748564614487, 16362986905600000, 201), (2, 3974608711843, 17344766119936000, 213), (2, 4276000841651, 18653805072384000, 229), (2, 4313674857877, 18817434941440000, 231), (2, 4502044939007, 19635584286720000, 241), (2, 4841111085041, 21108253108224000, 259)] (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 sk_nil)))))) 3 18837008113 81814934528000 33 269 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 18837008113 81814934528000 269 NB (by decide +kernel) rfl (by decide)))

private theorem near294 : Good 2 3080154649187 13407422395776000 139 NB :=
  (chkN_sound [] sk_nil 2 3080154649187 13407422395776000 139 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 3889538352623 16905010846848000 175 NB :=
  (chkN_sound [] sk_nil 2 3889538352623 16905010846848000 175 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 4294230204341 18653805072384000 193 NB :=
  (chkN_sound [] sk_nil 2 4294230204341 18653805072384000 193 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 4339195965643 18848115541888000 195 NB :=
  (chkN_sound [] sk_nil 2 4339195965643 18848115541888000 195 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 4474093249549 19431046950400000 201 NB :=
  (chkN_sound [] sk_nil 2 4474093249549 19431046950400000 201 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 4743887817361 20596909767424000 213 NB :=
  (chkN_sound [] sk_nil 2 4743887817361 20596909767424000 213 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 5103613907777 22151393523456000 229 NB :=
  (chkN_sound [] sk_nil 2 5103613907777 22151393523456000 229 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 5148579669079 22345703992960000 231 NB :=
  (chkN_sound [] sk_nil 2 5148579669079 22345703992960000 231 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near302 : Good 3 22482880651 97155234752000 39 NB :=
  (good_split (chkN_sound [(2, 3080154649187, 13407422395776000, 139)] (sk_cons near294 sk_nil) 3 22482880651 97155234752000 39 143 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 3889538352623, 16905010846848000, 175), (2, 4294230204341, 18653805072384000, 193), (2, 4339195965643, 18848115541888000, 195), (2, 4474093249549, 19431046950400000, 201), (2, 4743887817361, 20596909767424000, 213), (2, 5103613907777, 22151393523456000, 229), (2, 5148579669079, 22345703992960000, 231)] (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 sk_nil))))))) 3 22482880651 97155234752000 143 NB (by decide +kernel) rfl (by decide)))

private theorem near303 : Good 2 2256187455599 9817792143360000 81 NB :=
  (chkN_sound [] sk_nil 2 2256187455599 9817792143360000 81 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 2941611492743 12763129786368000 105 NB :=
  (chkN_sound [] sk_nil 2 2941611492743 12763129786368000 105 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 3627035529887 15708467429376000 129 NB :=
  (chkN_sound [] sk_nil 2 3627035529887 15708467429376000 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near306 : Good 3 28559334881 122722401792000 49 NB :=
  (good_split (chkN_sound [(2, 2256187455599, 9817792143360000, 81), (2, 2941611492743, 12763129786368000, 105), (2, 3627035529887, 15708467429376000, 129)] (sk_cons near303 (sk_cons near304 (sk_cons near305 sk_nil))) 3 28559334881 122722401792000 49 157 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 28559334881 122722401792000 157 NB (by decide +kernel) rfl (by decide)))

private theorem near307 : Good 3 35851079957 153403002240000 61 NB :=
  (chkN_sound [] sk_nil 3 35851079957 153403002240000 61 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 3 37066370803 158516435648000 63 NB :=
  (chkN_sound [] sk_nil 3 37066370803 158516435648000 63 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 3 44358115879 189197036096000 75 NB :=
  (chkN_sound [] sk_nil 3 44358115879 189197036096000 75 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 4 607645423 2556716704000 21 NB :=
  (chkN_sound [(3, 18837008113, 81814934528000, 33), (3, 22482880651, 97155234752000, 39), (3, 28559334881, 122722401792000, 49), (3, 35851079957, 153403002240000, 61), (3, 37066370803, 158516435648000, 63), (3, 44358115879, 189197036096000, 75)] (sk_cons near293 (sk_cons near302 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 sk_nil)))))) 4 607645423 2556716704000 21 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 4 6684099653 28123885056000 21 NB :=
  (chkN_sound [] sk_nil 4 6684099653 28123885056000 21 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 4 808776058013 3402990107520000 21 NB :=
  (chkN_sound [] sk_nil 4 808776058013 3402990107520000 21 NB (by decide +kernel) rfl (by decide))


private def Seed (b : ℕ) : Prop :=
  let u := 343 * 11 ^ b
  let s := 1312000 * sigmaPE 11 b
  Good 4 u s 21 NB ∧ LG 4 u s 21

private lemma seed_of_checks {b u s : ℕ} (hu : 343 * 11 ^ b = u)
    (hs : 1312000 * sigmaPE 11 b = s) (hinv : 4000 * u ≤ s)
    (hg : Good 4 u s 21 NB) (hl : lchk [] 4 u s 21 0 = true) : Seed b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 21 0 hl rfl (by decide) hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma seeds {b : ℕ} (hb : 1 ≤ b) (h : 2187 * (343 * 11 ^ b) * 21 ^ 4 < NB) : Seed b := by
  have hb9 : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (343 * 11 ^ 10) * 21 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 3773) (s := 15744000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near89 (by decide +kernel)
  · exact seed_of_checks (u := 41503) (s := 174496000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 456533) (s := 1920768000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near167 (by decide +kernel)
  · exact seed_of_checks (u := 5021863) (s := 21129760000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near286 (by decide +kernel)
  · exact seed_of_checks (u := 55240493) (s := 232428672000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 607645423) (s := 2556716704000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near310 (by decide +kernel)
  · exact seed_of_checks (u := 6684099653) (s := 28123885056000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near311 (by decide +kernel)
  · exact seed_of_checks (u := 73525096183) (s := 309362736928000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 808776058013) (s := 3402990107520000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near312 (by decide +kernel)

private lemma nd_zero {q b : ℕ} (hq : q.Prime) (hlo : 21 ≤ q) : ¬ q ∣ 2187 * (343 * 11 ^ b) := by
  rw [show 2187 * (343 * 11 ^ b) = 3 ^ 7 * 7 ^ 3 * 11 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h1 | h1
    · exact not_dvd_pow hq (by decide) (by omega) h1
    · exact not_dvd_pow hq (by decide) (by omega) h1
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma core {b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 21 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 2187 * ((343 * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (2187 * ((343 * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (2187 * ((343 * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 343 * 11 ^ b := by
    have h := pow_ge_self (q := 11) (by decide) hb
    omega
  have hbase : 8251551 ∣ 2187 * (343 * 11 ^ b) := by
    rw [show 2187 * (343 * 11 ^ b) = 750141 * 11 ^ b by ring]
    exact Nat.mul_dvd_mul_left 750141 (Nat.pow_dvd_pow 11 hb)
  have hcov : Cov (2187 * (343 * 11 ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [← mul_assoc]
    exact cov11 j
  have hsig : ∑ d ∈ (2187 * (343 * 11 ^ b)).divisors, d = 1312000 * sigmaPE 11 b := by
    rw [show 2187 * (343 * 11 ^ b) = 750141 * 11 ^ b by ring, sig_mul_pow (by decide) (by decide), sig750141]
  have small : 2187 * (343 * 11 ^ b) * 21 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 2187 * (343 * 11 ^ b) * 21 ^ 4 =
      2187 * (343 * 11 ^ b * 21 * 21 * 21 * 21) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds hb small
  exact core_gen hu0 hsig hcov hbase (fun q hq h => nd_zero hq h) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, _, hae⟩
  rcases h11 with ⟨_, rfl, hb, _⟩
  have ha : a = 3 := (hae rfl).symm
  have he3 : e3 = 7 := (he3_eq rfl).symm
  subst e3 a
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h21, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 2187 * (343 * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact Eleven.core hb hq1 hq2 hq3 hq4 h21 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

