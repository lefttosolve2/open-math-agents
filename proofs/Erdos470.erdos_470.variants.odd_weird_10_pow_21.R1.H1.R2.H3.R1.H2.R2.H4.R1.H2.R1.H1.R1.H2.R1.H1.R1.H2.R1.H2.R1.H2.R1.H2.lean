import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-
Use the supplied closures for a≥4, and for a=3 if b≥2 or the first prime
is at least 21. The bound leaves (2,b) with b=1,…,12 and (3,1). Lift
[46,12761] from 14553 by residue representatives modulo 11 and 7, then
through the final four prime powers, splitting large certificate trees.
For excess 2,5,6,26 require divisibility by gcd(σ(m),2m) at each prefix
and check the remaining final-prime windows. Complement to obtain n.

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
  | u, s, _, [] => s = 2 * (27 * u) + D ∧ 27 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (27 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (27 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (27 * (u * T)) + D ∧ 27 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (27 * (u * q ^ e * T)) + D := hW
        _ = 2 * (27 * (u * (q ^ e * T))) + D := by ring
    · calc 27 * (u * (q ^ e * T)) = 27 * (u * q ^ e * T) := by ring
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
    2 * (27 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 27 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (27 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (27 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (27 * u) * (q - 1) ^ ys.length)
          = 2 * (27 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 27 * u * q ^ ys.length ≤ 27 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 27 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (27 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (27 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (27 * (u * T)) := by
    rw [show 2 * (27 * (u * T)) = 2 * (27 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (27 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (27 * u))) 0) && Nat.blt s (2 * (27 * u))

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
  let m := 27 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (27 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (27 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (27 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (27 * u)) ∣ D)
    (hlt : s < 2 * (27 * u)) : okB u s = true := by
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
    have heq' : s * sigmaPE q e = 2 * (27 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 27 * u * q ^ e < NB := by
      calc 27 * u * q ^ e = 27 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (27 * u) - s) - 1) / (2 * (27 * u) - s)) = true then
        (s - D + (2 * (27 * u) - s) - 1) / (2 * (27 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (27 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (27 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 27 * (u * q ^ j * T) := by
          have hp : 0 < 27 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 27 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 27 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 27 * u * q ^ j * q ^ k' ≤ 27 * (u * q ^ e * T) := by
        calc 27 * u * q ^ j * q ^ k' ≤ 27 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 27 * (u * q ^ e * T) := by ring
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

private def baseL : List ℕ := [4851, 2079, 1617, 1323, 693, 539, 441, 297, 231, 189, 147, 99, 77, 63, 49, 33, 27, 21, 11, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (14553 % d) 0 && Nat.blt d 14553) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 46 && Nat.ble 12761 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 46 ≤ t → t ≤ 12761 → ∃ T ⊆ (14553 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (14553 : ℕ).properDivisors := by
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 14553 % d = 0 ∧ d < 14553) {N : ℕ}
    (hN : 14553 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (14553 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 14553 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sig1323 : ∑ d ∈ Nat.divisors 1323, d = 2280 := by
  rw [show (1323 : ℕ) = 3 ^ 3 * 7 ^ 2 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma base_sum : ∑ d ∈ (14553 : ℕ).properDivisors, d = 12807 := by
  have h := propsum (N := 1323 * 11 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig1323,
    show sigmaPE 11 1 = 12 by rfl, show 1323 * 11 ^ 1 = 14553 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 2280 * 12 = 12807 + 14553))

private lemma cov_base : Cov 14553 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma sub1323 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 1323) : R ⊆ Nat.divisors 1323 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private lemma res11 : ∀ c, c < 11 →
    ∃ R ⊆ Nat.divisors 1323, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 11 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub1323 (by decide), by decide⟩
  · exact ⟨{1}, sub1323 (by decide), by decide⟩
  · exact ⟨{189}, sub1323 (by decide), by decide⟩
  · exact ⟨{3}, sub1323 (by decide), by decide⟩
  · exact ⟨{147}, sub1323 (by decide), by decide⟩
  · exact ⟨{27}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub1323 (by decide), by decide⟩
  · exact ⟨{7}, sub1323 (by decide), by decide⟩
  · exact ⟨{63}, sub1323 (by decide), by decide⟩
  · exact ⟨{9}, sub1323 (by decide), by decide⟩
  · exact ⟨{21}, sub1323 (by decide), by decide⟩

private lemma cov11 : ∀ k, Cov (1323 * 11 ^ (k + 1))
  | 0 => by
    rw [show 1323 * 11 ^ (0 + 1) = 14553 by decide]
    exact cov_base
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov11 k) res11 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨11^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 14553) (N := 1323 * 11 ^ (k+1)) ⟨11 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at h
      rw [sig1323]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (9 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 9 * x * x ≤ 9 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (27 * (u * q ^ e)) < s * sigmaPE q e ∧ 27 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (27 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 27 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (27 * (u * T)) < s * W ∧ 27 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (27 * (u * (q ^ e * T))) = 2 * (27 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 27 * (u * (q ^ e * T)) = 27 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 48 * u ≤ s) : 48 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 48 * (u * q ^ e) = (48 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 48 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 9 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have hu12 : 12 ≤ u := by
        by_contra! hu
        have : 9 * u * u ≤ 9 * 11 * 11 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
        exact (by decide : ¬ NB ≤ 9 * 11 * 11) (hNB.trans this)
      have huq : u ≤ 3 * q := by omega
      have h1 : 9 * u * u ≤ 27 * (u * T) := by
        calc 9 * u * u ≤ 9 * u * (3 * T) :=
                Nat.mul_le_mul_left _ (huq.trans (Nat.mul_le_mul_left 3 hqT))
          _ = 27 * (u * T) := by ring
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
    have e1 : 2 * (27 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (27 * u) * (t - 1) ^ ys.length * T
          = 2 * (27 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 27 * u * t ^ ys.length ≤ 27 * u * T := Nat.mul_le_mul_left _ htT
      _ = 27 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 27 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    27 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 27 * u - 46) / 50 < q := by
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
      (if Nat.blt (s * se) (2 * (27 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 48 * u ≤ s)
    (hnext : ∀ u' s', 48 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (27 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 48 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  48 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 48 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 48 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 27 * u)
    (hs : ∑ d ∈ (27 * u).divisors, d = s) :
    ∑ d ∈ (27 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 27 * (u * q ^ e) = 27 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 27 * u) : ¬ q ∣ 27 * (u * p ^ k) := by
  rw [show 27 * (u * p ^ k) = 27 * u * p ^ k by ring]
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

private lemma subset_of_dvd {n m : ℕ} (hm : 0 < m) (hn : n ∣ m) {R : Finset ℕ}
    (h : ∀ d ∈ R, d ∣ n) : R ⊆ m.divisors :=
  fun d hd => Nat.mem_divisors.mpr ⟨(h d hd).trans hn, hm.ne'⟩

private lemma residues7 {m : ℕ} (hm : 0 < m) (hd : 9 ∣ m) :
    ∀ c, c < 7 → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % 7 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, Finset.empty_subset _, by decide⟩
  · exact ⟨{1}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{9}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{3}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,3}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{3,9}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,3,9}, subset_of_dvd hm hd (by decide), by decide⟩

private lemma covSeven {m : ℕ} (hm : 0 < m) (h9 : 9 ∣ m) (h45 : 45 ≤ m) (hnd : ¬ 7 ∣ m)
    (hcov : Cov (m * 7 ^ 2)) : ∀ j, Cov (m * 7 ^ (2 + j))
  | 0 => hcov
  | j + 1 => by
    have ih := covSeven hm h9 h45 hnd hcov j
    have hd : m ∣ m * 7 ^ (2 + j) := dvd_mul_right _ _
    have h3 : 3 ∣ m * 7 ^ (2 + j) := (dvd_trans (by decide : 3 ∣ 9) h9).trans hd
    have hund : 7 ^ 2 ≤ 7 ^ (2 + j) := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega)
    have hlow : 2187 ≤ m * 7 ^ (2 + j) :=
      le_trans (by decide : 2187 ≤ 45 * 49) (Nat.mul_le_mul h45 hund)
    have hbig := three_le_prop h3 (by positivity)
    refine cov_lift (k := 2+j) (by decide) hnd hm 13 ih (residues7 hm h9) ?_ ?_
    · intro t ht ht'
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_succ _)))
        (by positivity)), hs⟩
    · have hu := propsum_mono hd (by positivity)
      have hs := propsum hm
      have hv := Nat.le_of_dvd (by positivity) hd
      omega


private lemma cov7 {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) : Cov (27 * (7 ^ a * 11 ^ b)) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 2 + j := ⟨a - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  have hp := pow_ge_self (q := 11) (by decide) (by omega : 1 ≤ k + 1)
  rw [show 27 * (7 ^ (2 + j) * 11 ^ (k + 1)) = 27 * 11 ^ (k + 1) * 7 ^ (2 + j) by ring]
  refine covSeven (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 27) _) (by omega) ?_ ?_ j
  · intro hd
    rcases (by decide : Nat.Prime 7).dvd_mul.mp hd with h|h
    · exact (by decide : ¬7 ∣ 27) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  · rw [show 27 * 11 ^ (k + 1) * 7 ^ 2 = 1323 * 11 ^ (k + 1) by ring]
    exact cov11 k

private def limit (a b : ℕ) : ℕ := if a = 3 ∧ b = 1 then 21 else NB

private lemma core_gen {a b u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (27 * u0).divisors, d = S0)
    (hcov0 : Cov (27 * u0)) (h14553 : 14553 ∣ 27 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 27 * u0)
    (hlo21 : a = 3 → b = 1 → q1 < 21) (hroot : Good 4 u0 S0 17 (limit a b)) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 27 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 27 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
  have hb2 : 91 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 27 * u0 ∣ 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 27 * u0 ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 27 * (u0 * q1 ^ e1) ∈
      (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 27 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 27 * u0) (by omega)
  have hP1 := propsum (N := 27 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 27 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    unfold limit
    split
    · rename_i hh
      exact hlo21 hh.1 hh.2
    · exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h14553 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 27 * u := fun u => ⟨9 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (27 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 27 * u0 * q1 ^ e1 = 27 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 27 * (u0 * q1 ^ e1) * q2 ^ e2 = 27 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs





/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
private theorem near0 : Good 2 25496577400063 1375061041075200 129 NB :=
  (chkN_sound [] sk_nil 2 25496577400063 1375061041075200 129 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 30314828247319 1632884986276800 153 NB :=
  (chkN_sound [] sk_nil 2 30314828247319 1632884986276800 153 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 32723953670947 1761796958877600 165 NB :=
  (chkN_sound [] sk_nil 2 32723953670947 1761796958877600 165 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 39951329941831 2148532876680000 201 NB :=
  (chkN_sound [] sk_nil 2 39951329941831 2148532876680000 201 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 42360455365459 2277444849280800 213 NB :=
  (chkN_sound [] sk_nil 2 42360455365459 2277444849280800 213 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 54406082483599 2922004712284800 273 NB :=
  (chkN_sound [] sk_nil 2 54406082483599 2922004712284800 273 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 55610645195413 2986460698585200 279 NB :=
  (chkN_sound [] sk_nil 2 55610645195413 2986460698585200 279 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 56815207907227 3050916684885600 285 NB :=
  (chkN_sound [] sk_nil 2 56815207907227 3050916684885600 285 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 58019770619041 3115372671186000 291 NB :=
  (chkN_sound [] sk_nil 2 58019770619041 3115372671186000 291 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 3 200760451969 10742664383400 25 NB :=
  (chkN_sound [(2, 25496577400063, 1375061041075200, 129), (2, 30314828247319, 1632884986276800, 153), (2, 32723953670947, 1761796958877600, 165), (2, 39951329941831, 2148532876680000, 201), (2, 42360455365459, 2277444849280800, 213), (2, 54406082483599, 2922004712284800, 273), (2, 55610645195413, 2986460698585200, 279), (2, 56815207907227, 3050916684885600, 285), (2, 58019770619041, 3115372671186000, 291)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 sk_nil))))))))) 3 200760451969 10742664383400 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near10 : Good 2 2100229913089 113250377393400 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 2100229913089 113250377393400 61 1305 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2100229913089 113250377393400 1305 NB (by decide +kernel) rfl (by decide)))

private theorem near11 : Good 2 36803799109 1982921038800 63 NB :=
  (chkN_sound [] sk_nil 2 36803799109 1982921038800 63 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 234709893737473 12614576066508000 75 NB :=
  (chkN_sound [] sk_nil 2 234709893737473 12614576066508000 75 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 47663936551 2558607792000 81 NB :=
  (chkN_sound [] sk_nil 2 47663936551 2558607792000 81 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 297470628014791 15970829837664000 81 NB :=
  (chkN_sound [] sk_nil 2 297470628014791 15970829837664000 81 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 4156415935441 223014651670200 85 NB :=
  (chkN_sound [] sk_nil 2 4156415935441 223014651670200 85 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 4779063815449 256212587771400 91 NB :=
  (chkN_sound [] sk_nil 2 4779063815449 256212587771400 91 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 6154681224769 329516701012200 103 NB :=
  (chkN_sound [] sk_nil 2 6154681224769 329516701012200 103 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 62144119807 3326190129600 105 NB :=
  (chkN_sound [] sk_nil 2 62144119807 3326190129600 105 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 659286967032463 35290877275056000 105 NB :=
  (chkN_sound [] sk_nil 2 659286967032463 35290877275056000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 3 603340969 31982597400 31 NB :=
  (good_split (chkN_sound [(2, 2100229913089, 113250377393400, 61), (2, 36803799109, 1982921038800, 63), (2, 234709893737473, 12614576066508000, 75), (2, 47663936551, 2558607792000, 81), (2, 297470628014791, 15970829837664000, 81), (2, 4156415935441, 223014651670200, 85), (2, 4779063815449, 256212587771400, 91), (2, 6154681224769, 329516701012200, 103), (2, 62144119807, 3326190129600, 105), (2, 659286967032463, 35290877275056000, 105)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 sk_nil)))))))))) 3 603340969 31982597400 31 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 603340969 31982597400 105 NB (by decide +kernel) rfl (by decide)))

private theorem near21 : Good 2 30951995050669 1667704891714800 63 NB :=
  (chkN_sound [] sk_nil 2 30951995050669 1667704891714800 63 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 3495545801705881 187563003385924200 85 NB :=
  (chkN_sound [] sk_nil 2 3495545801705881 187563003385924200 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near23 : Good 3 507409754929 26898465995400 31 NB :=
  (good_split (chkN_sound [(2, 30951995050669, 1667704891714800, 63), (2, 3495545801705881, 187563003385924200, 85)] (sk_cons near21 (sk_cons near22 sk_nil)) 3 507409754929 26898465995400 31 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 507409754929 26898465995400 89 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near24 : Good 2 49127450911 2652021945600 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 49127450911 2652021945600 49 1769 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 49127450911 2652021945600 1769 3309 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 49127450911 2652021945600 3309 4297 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 49127450911 2652021945600 4297 5297 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49127450911 2652021945600 5297 NB (by decide +kernel) rfl (by decide))))))

private theorem near25 : Good 2 6688872575077 358757350656000 69 NB :=
  (chkN_sound [] sk_nil 2 6688872575077 358757350656000 69 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 448154462530159 24036743668972800 69 NB :=
  (chkN_sound [] sk_nil 2 448154462530159 24036743668972800 69 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 112110221839 6007881350400 73 NB :=
  (chkN_sound [] sk_nil 2 112110221839 6007881350400 73 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 1623496567 86951539200 75 NB :=
  (chkN_sound [] sk_nil 2 1623496567 86951539200 75 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 8651613205543 463451703936000 75 NB :=
  (chkN_sound [] sk_nil 2 8651613205543 463451703936000 75 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 631567764004639 33831975562348800 75 NB :=
  (chkN_sound [] sk_nil 2 631567764004639 33831975562348800 75 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 1756934641 94001664000 81 NB :=
  (chkN_sound [] sk_nil 2 1756934641 94001664000 81 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 10965029094481 586758386688000 81 NB :=
  (chkN_sound [] sk_nil 2 10965029094481 586758386688000 81 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 866237298463999 46353913723372800 81 NB :=
  (chkN_sound [] sk_nil 2 866237298463999 46353913723372800 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near34 : Good 3 22239679 1175020800 33 NB :=
  (good_split (chkN_sound [(2, 49127450911, 2652021945600, 49), (2, 6688872575077, 358757350656000, 69), (2, 448154462530159, 24036743668972800, 69), (2, 112110221839, 6007881350400, 73), (2, 1623496567, 86951539200, 75), (2, 8651613205543, 463451703936000, 75), (2, 631567764004639, 33831975562348800, 75), (2, 1756934641, 94001664000, 81), (2, 10965029094481, 586758386688000, 81), (2, 866237298463999, 46353913723372800, 81)] (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 sk_nil)))))))))) 3 22239679 1175020800 33 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22239679 1175020800 81 NB (by decide +kernel) rfl (by decide)))

private theorem near35 : Good 2 1560180200887 83647380710400 75 NB :=
  (chkN_sound [] sk_nil 2 1560180200887 83647380710400 75 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 1688414190001 90429600768000 81 NB :=
  (chkN_sound [] sk_nil 2 1688414190001 90429600768000 81 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 147233991834391 7882070076940800 85 NB :=
  (chkN_sound [] sk_nil 2 147233991834391 7882070076940800 85 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 169290237961999 9055394146905600 91 NB :=
  (chkN_sound [] sk_nil 2 169290237961999 9055394146905600 91 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 218019153825319 11646202208908800 103 NB :=
  (chkN_sound [] sk_nil 2 218019153825319 11646202208908800 103 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 2201350146457 117558480998400 105 NB :=
  (chkN_sound [] sk_nil 2 2201350146457 117558480998400 105 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 272903301166111 14562556833676800 115 NB :=
  (chkN_sound [] sk_nil 2 272903301166111 14562556833676800 115 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 366770581197559 19547488576012800 133 NB :=
  (chkN_sound [] sk_nil 2 366770581197559 19547488576012800 133 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 3 21372331519 1130370009600 33 NB :=
  (chkN_sound [(2, 1560180200887, 83647380710400, 75), (2, 1688414190001, 90429600768000, 81), (2, 147233991834391, 7882070076940800, 85), (2, 169290237961999, 9055394146905600, 91), (2, 218019153825319, 11646202208908800, 103), (2, 2201350146457, 117558480998400, 105), (2, 272903301166111, 14562556833676800, 115), (2, 366770581197559, 19547488576012800, 133)] (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 sk_nil)))))))) 3 21372331519 1130370009600 33 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 44620687573 2404165995600 43 NB :=
  (chkN_sound [] sk_nil 2 44620687573 2404165995600 43 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 75007375810213 4041461642766000 43 NB :=
  (chkN_sound [] sk_nil 2 75007375810213 4041461642766000 43 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 367525845000853 19641610606206000 63 NB :=
  (chkN_sound [] sk_nil 2 367525845000853 19641610606206000 63 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 1778456911 94882929600 69 NB :=
  (chkN_sound [] sk_nil 2 1778456911 94882929600 69 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 7983493073479 426024353904000 69 NB :=
  (chkN_sound [] sk_nil 2 7983493073479 426024353904000 69 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 534894035923093 28543633106905200 69 NB :=
  (chkN_sound [] sk_nil 2 534894035923093 28543633106905200 69 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 133808974453 7134359103600 73 NB :=
  (chkN_sound [] sk_nil 2 133808974453 7134359103600 73 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 753806686070053 40175470980289200 75 NB :=
  (chkN_sound [] sk_nil 2 753806686070053 40175470980289200 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near52 : Good 3 26544133 1395337200 39 NB :=
  (good_split (chkN_sound [(2, 44620687573, 2404165995600, 43), (2, 75007375810213, 4041461642766000, 43), (2, 367525845000853, 19641610606206000, 63), (2, 1778456911, 94882929600, 69), (2, 7983493073479, 426024353904000, 69), (2, 534894035923093, 28543633106905200, 69), (2, 133808974453, 7134359103600, 73), (2, 753806686070053, 40175470980289200, 75)] (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 sk_nil)))))))) 3 26544133 1395337200 39 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 26544133 1395337200 75 NB (by decide +kernel) rfl (by decide)))

private theorem near53 : Good 2 183184486026157 9774071971932000 73 NB :=
  (chkN_sound [] sk_nil 2 183184486026157 9774071971932000 73 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 2870774528083 152928957120000 81 NB :=
  (chkN_sound [] sk_nil 2 2870774528083 152928957120000 81 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 250338806632453 13329670224972000 85 NB :=
  (chkN_sound [] sk_nil 2 250338806632453 13329670224972000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near56 : Good 3 36338918077 1911611964000 39 NB :=
  (good_split (chkN_sound [(2, 183184486026157, 9774071971932000, 73), (2, 2870774528083, 152928957120000, 81), (2, 250338806632453, 13329670224972000, 85)] (sk_cons near53 (sk_cons near54 (sk_cons near55 sk_nil))) 3 36338918077 1911611964000 39 97 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 36338918077 1911611964000 97 NB (by decide +kernel) rfl (by decide)))

private theorem near57 : Good 2 88035410617 4681796938800 75 NB :=
  (chkN_sound [] sk_nil 2 88035410617 4681796938800 75 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 594587545413631 31593271883232000 81 NB :=
  (chkN_sound [] sk_nil 2 594587545413631 31593271883232000 81 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 8307889640281 441164460192600 85 NB :=
  (chkN_sound [] sk_nil 2 8307889640281 441164460192600 85 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 9552445034209 506836152388200 91 NB :=
  (chkN_sound [] sk_nil 2 9552445034209 506836152388200 91 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 3 1205964529 63267526200 43 NB :=
  (chkN_sound [(2, 88035410617, 4681796938800, 75), (2, 594587545413631, 31593271883232000, 81), (2, 8307889640281, 441164460192600, 85), (2, 9552445034209, 506836152388200, 91)] (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 sk_nil)))) 3 1205964529 63267526200 43 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 3 1584756481 82875685800 49 NB :=
  (chkN_sound [] sk_nil 3 1584756481 82875685800 49 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 3 43761949 2276602800 63 NB :=
  (chkN_sound [] sk_nil 3 43761949 2276602800 63 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 3 162838212229 8473515621600 63 NB :=
  (chkN_sound [] sk_nil 3 162838212229 8473515621600 63 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 3 9933130945969 516884489637000 63 NB :=
  (chkN_sound [] sk_nil 3 9933130945969 516884489637000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near66 : Good 4 717409 36719400 17 NB :=
  (good_split (chkN_sound [(3, 200760451969, 10742664383400, 25), (3, 603340969, 31982597400, 31), (3, 507409754929, 26898465995400, 31), (3, 22239679, 1175020800, 33), (3, 21372331519, 1130370009600, 33), (3, 26544133, 1395337200, 39), (3, 36338918077, 1911611964000, 39), (3, 1205964529, 63267526200, 43), (3, 1584756481, 82875685800, 49), (3, 43761949, 2276602800, 63), (3, 162838212229, 8473515621600, 63), (3, 9933130945969, 516884489637000, 63)] (sk_cons near9 (sk_cons near20 (sk_cons near23 (sk_cons near34 (sk_cons near43 (sk_cons near52 (sk_cons near56 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 sk_nil)))))))))))) 4 717409 36719400 17 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 717409 36719400 63 NB (by decide +kernel) rfl (by decide)))

private theorem near67 : Good 2 4453259692189 239934923189520 63 NB :=
  (chkN_sound [] sk_nil 2 4453259692189 239934923189520 63 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 502926328188361 26984939022589080 85 NB :=
  (chkN_sound [] sk_nil 2 502926328188361 26984939022589080 85 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 578266721669329 31001914026955560 91 NB :=
  (chkN_sound [] sk_nil 2 578266721669329 31001914026955560 91 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 744716428197049 39871766348735880 103 NB :=
  (chkN_sound [] sk_nil 2 744716428197049 39871766348735880 103 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 7519438496647 402471484059840 105 NB :=
  (chkN_sound [] sk_nil 2 7519438496647 402471484059840 105 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 9271540670623 495349518842880 129 NB :=
  (chkN_sound [] sk_nil 2 9271540670623 495349518842880 129 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 1252826058650089 66922493979296280 133 NB :=
  (chkN_sound [] sk_nil 2 1252826058650089 66922493979296280 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near74 : Good 3 73004257249 3869918115960 31 NB :=
  (good_split (chkN_sound [(2, 4453259692189, 239934923189520, 63), (2, 502926328188361, 26984939022589080, 85), (2, 578266721669329, 31001914026955560, 91), (2, 744716428197049, 39871766348735880, 103), (2, 7519438496647, 402471484059840, 105), (2, 9271540670623, 495349518842880, 129), (2, 1252826058650089, 66922493979296280, 133)] (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 sk_nil))))))) 3 73004257249 3869918115960 31 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 73004257249 3869918115960 133 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near75 : Good 2 5944421560231 320896631466240 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 5944421560231 320896631466240 49 1769 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5944421560231 320896631466240 1769 NB (by decide +kernel) rfl (by decide)))

private theorem near76 : Good 2 196443084607 10521201031680 75 NB :=
  (chkN_sound [] sk_nil 2 196443084607 10521201031680 75 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 212589091561 11374271385600 81 NB :=
  (chkN_sound [] sk_nil 2 212589091561 11374271385600 81 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 1326768520432201 70998201988915200 81 NB :=
  (chkN_sound [] sk_nil 2 1326768520432201 70998201988915200 81 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 18538306984351 991409929647360 85 NB :=
  (chkN_sound [] sk_nil 2 18538306984351 991409929647360 85 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 21315420180439 1138991100875520 91 NB :=
  (chkN_sound [] sk_nil 2 21315420180439 1138991100875520 91 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 27450902822959 1464863976072960 103 NB :=
  (chkN_sound [] sk_nil 2 27450902822959 1464863976072960 103 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 277173119377 14786552801280 105 NB :=
  (chkN_sound [] sk_nil 2 277173119377 14786552801280 105 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 34361393799271 1831684228258560 115 NB :=
  (chkN_sound [] sk_nil 2 34361393799271 1831684228258560 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near84 : Good 3 2691001159 142178392320 33 NB :=
  (good_split (chkN_sound [(2, 5944421560231, 320896631466240, 49), (2, 196443084607, 10521201031680, 75), (2, 212589091561, 11374271385600, 81), (2, 1326768520432201, 70998201988915200, 81), (2, 18538306984351, 991409929647360, 85), (2, 21315420180439, 1138991100875520, 91), (2, 27450902822959, 1464863976072960, 103), (2, 277173119377, 14786552801280, 105), (2, 34361393799271, 1831684228258560, 115)] (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 sk_nil))))))))) 3 2691001159 142178392320 33 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2691001159 142178392320 125 NB (by decide +kernel) rfl (by decide)))

private theorem near85 : Good 3 2586052113799 136775613411840 33 NB :=
  (chkN_sound [] sk_nil 3 2586052113799 136775613411840 33 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 5399103196333 290905876836240 43 NB :=
  (chkN_sound [] sk_nil 2 5399103196333 290905876836240 43 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 22126366400677 1177299291456240 85 NB :=
  (chkN_sound [] sk_nil 2 22126366400677 1177299291456240 85 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 32763980788693 1739525971586640 103 NB :=
  (chkN_sound [] sk_nil 2 32763980788693 1739525971586640 103 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 330819529579 17559031451520 105 NB :=
  (chkN_sound [] sk_nil 2 330819529579 17559031451520 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near90 : Good 3 3211840093 168836840880 39 NB :=
  (good_split (chkN_sound [(2, 5399103196333, 290905876836240, 43), (2, 22126366400677, 1177299291456240, 85), (2, 32763980788693, 1739525971586640, 103), (2, 330819529579, 17559031451520, 105)] (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 sk_nil)))) 3 3211840093 168836840880 39 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3211840093 168836840880 109 NB (by decide +kernel) rfl (by decide)))

private theorem near91 : Good 3 145921708009 7655417811480 43 NB :=
  (chkN_sound [] sk_nil 3 145921708009 7655417811480 43 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 3 302173388209 15732927725160 61 NB :=
  (chkN_sound [] sk_nil 3 302173388209 15732927725160 61 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 3 5295195829 275470635120 63 NB :=
  (chkN_sound [] sk_nil 3 5295195829 275470635120 63 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 3 6336873697 328787532240 75 NB :=
  (chkN_sound [] sk_nil 3 6336873697 328787532240 75 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 3 33769199931313 1752437546839200 75 NB :=
  (chkN_sound [] sk_nil 3 33769199931313 1752437546839200 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near96 : Good 4 86806489 4443074760 17 NB :=
  (good_split (chkN_sound [(3, 73004257249, 3869918115960, 31), (3, 2691001159, 142178392320, 33), (3, 2586052113799, 136775613411840, 33), (3, 3211840093, 168836840880, 39), (3, 145921708009, 7655417811480, 43), (3, 302173388209, 15732927725160, 61), (3, 5295195829, 275470635120, 63), (3, 6336873697, 328787532240, 75), (3, 33769199931313, 1752437546839200, 75)] (sk_cons near74 (sk_cons near84 (sk_cons near85 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 sk_nil))))))))) 4 86806489 4443074760 17 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 86806489 4443074760 75 NB (by decide +kernel) rfl (by decide)))

private theorem near97 : Good 4 1270933805449 65051060899080 17 NB :=
  (chkN_sound [] sk_nil 4 1270933805449 65051060899080 17 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 4 153782990459329 7871178368816040 17 NB :=
  (chkN_sound [] sk_nil 4 153782990459329 7871178368816040 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near99 : Good 2 9104249 491520000 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 9104249 491520000 129 1849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9104249 491520000 1849 3569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9104249 491520000 3569 4819 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9104249 491520000 4819 5507 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9104249 491520000 5507 6195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9104249 491520000 6195 6891 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9104249 491520000 6891 7591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9104249 491520000 7591 8279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9104249 491520000 8279 8955 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9104249 491520000 8955 NB (by decide +kernel) rfl (by decide)))))))))))

set_option maxHeartbeats 3000000 in
private theorem near100 : Good 2 146842432121 7928217600000 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 146842432121 7928217600000 129 1849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 146842432121 7928217600000 1849 3569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 146842432121 7928217600000 3569 5289 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 146842432121 7928217600000 5289 6663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 146842432121 7928217600000 6663 7627 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 146842432121 7928217600000 7627 8565 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 146842432121 7928217600000 8565 9529 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 146842432121 7928217600000 9529 10481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 146842432121 7928217600000 10481 11433 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 146842432121 7928217600000 11433 12385 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 146842432121 7928217600000 12385 NB (by decide +kernel) rfl (by decide))))))))))))

private theorem near101 : Good 2 18648988879367 1006883639040000 129 NB :=
  (chkN_sound [] sk_nil 2 18648988879367 1006883639040000 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near102 : Good 2 1230220607 66405120000 133 NB :=
  (good_split (chkN_sound [] sk_nil 2 1230220607 66405120000 133 1853 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1230220607 66405120000 1853 2937 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1230220607 66405120000 2937 3813 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1230220607 66405120000 3813 4777 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1230220607 66405120000 4777 NB (by decide +kernel) rfl (by decide))))))

private theorem near103 : Good 2 21111815836727 1139578771200000 133 NB :=
  (chkN_sound [] sk_nil 2 21111815836727 1139578771200000 133 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 26760831726167 1443863504640000 141 NB :=
  (chkN_sound [] sk_nil 2 26760831726167 1443863504640000 141 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 35333404054487 1905464451840000 151 NB :=
  (chkN_sound [] sk_nil 2 35333404054487 1905464451840000 151 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 37269039078887 2009669779200000 153 NB :=
  (chkN_sound [] sk_nil 2 37269039078887 2009669779200000 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near107 : Good 2 11254859 606720000 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 11254859 606720000 159 973 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11254859 606720000 973 NB (by decide +kernel) rfl (by decide)))

private theorem near108 : Good 2 277421019491 14955648000000 159 NB :=
  (chkN_sound [] sk_nil 2 277421019491 14955648000000 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near109 : Good 2 11684981 629760000 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 11684981 629760000 165 921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11684981 629760000 921 NB (by decide +kernel) rfl (by decide)))

private theorem near110 : Good 2 310458260189 16732723200000 165 NB :=
  (chkN_sound [] sk_nil 2 310458260189 16732723200000 165 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 1999278743 107738880000 169 NB :=
  (chkN_sound [] sk_nil 2 1999278743 107738880000 169 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 55757884863527 3004730269440000 169 NB :=
  (chkN_sound [] sk_nil 2 55757884863527 3004730269440000 169 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 2145520223 115595520000 175 NB :=
  (chkN_sound [] sk_nil 2 2145520223 115595520000 175 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 13835591 744960000 195 NB :=
  (chkN_sound [] sk_nil 2 13835591 744960000 195 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 99464852327687 5355703683840000 195 NB :=
  (chkN_sound [] sk_nil 2 99464852327687 5355703683840000 195 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 107970549287447 5813079786240000 199 NB :=
  (chkN_sound [] sk_nil 2 107970549287447 5813079786240000 199 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 14265713 768000000 201 NB :=
  (chkN_sound [] sk_nil 2 14265713 768000000 201 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 564936500513 30414336000000 201 NB :=
  (chkN_sound [] sk_nil 2 564936500513 30414336000000 201 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 112422363602087 6052452867840000 201 NB :=
  (chkN_sound [] sk_nil 2 112422363602087 6052452867840000 201 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 15125957 814080000 213 NB :=
  (chkN_sound [] sk_nil 2 15125957 814080000 213 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 3693959423 198746880000 229 NB :=
  (chkN_sound [] sk_nil 2 3693959423 198746880000 229 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 16416323 883200000 231 NB :=
  (chkN_sound [] sk_nil 2 16416323 883200000 231 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 860888394443 46316774400000 231 NB :=
  (chkN_sound [] sk_nil 2 860888394443 46316774400000 231 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 211282774013927 11366397623040000 235 NB :=
  (chkN_sound [] sk_nil 2 211282774013927 11366397623040000 235 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 241829109390407 13007840275200000 243 NB :=
  (chkN_sound [] sk_nil 2 241829109390407 13007840275200000 243 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 4516352687 242891520000 253 NB :=
  (chkN_sound [] sk_nil 2 4516352687 242891520000 253 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 4734854663 254618880000 259 NB :=
  (chkN_sound [] sk_nil 2 4734854663 254618880000 259 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 19857299 1067520000 279 NB :=
  (chkN_sound [] sk_nil 2 19857299 1067520000 279 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 1523630694971 81910809600000 279 NB :=
  (chkN_sound [] sk_nil 2 1523630694971 81910809600000 279 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 5660477207 304293120000 283 NB :=
  (chkN_sound [] sk_nil 2 5660477207 304293120000 283 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 20287421 1090560000 285 NB :=
  (chkN_sound [] sk_nil 2 20287421 1090560000 285 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 1624799260469 87342950400000 285 NB :=
  (chkN_sound [] sk_nil 2 1624799260469 87342950400000 285 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 20717543 1113600000 291 NB :=
  (chkN_sound [] sk_nil 2 20717543 1113600000 291 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 1730349908903 93010099200000 291 NB :=
  (chkN_sound [] sk_nil 2 1730349908903 93010099200000 291 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 6154257263 330789120000 295 NB :=
  (chkN_sound [] sk_nil 2 6154257263 330789120000 295 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 22438031 1205760000 315 NB :=
  (chkN_sound [] sk_nil 2 22438031 1205760000 315 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 2198231459039 118128307200000 315 NB :=
  (chkN_sound [] sk_nil 2 2198231459039 118128307200000 315 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near138 : Good 3 71687 3840000 21 NB :=
  (good_split (chkN_sound [(2, 9104249, 491520000, 129), (2, 146842432121, 7928217600000, 129), (2, 18648988879367, 1006883639040000, 129), (2, 1230220607, 66405120000, 133), (2, 21111815836727, 1139578771200000, 133), (2, 26760831726167, 1443863504640000, 141), (2, 35333404054487, 1905464451840000, 151), (2, 37269039078887, 2009669779200000, 153), (2, 11254859, 606720000, 159), (2, 277421019491, 14955648000000, 159)] (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 sk_nil)))))))))) 3 71687 3840000 21 159 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 11684981, 629760000, 165), (2, 310458260189, 16732723200000, 165), (2, 1999278743, 107738880000, 169), (2, 55757884863527, 3004730269440000, 169), (2, 2145520223, 115595520000, 175), (2, 13835591, 744960000, 195), (2, 99464852327687, 5355703683840000, 195), (2, 107970549287447, 5813079786240000, 199), (2, 14265713, 768000000, 201), (2, 564936500513, 30414336000000, 201), (2, 112422363602087, 6052452867840000, 201)] (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 sk_nil))))))))))) 3 71687 3840000 159 201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 15125957, 814080000, 213), (2, 3693959423, 198746880000, 229), (2, 16416323, 883200000, 231), (2, 860888394443, 46316774400000, 231), (2, 211282774013927, 11366397623040000, 235), (2, 241829109390407, 13007840275200000, 243), (2, 4516352687, 242891520000, 253), (2, 4734854663, 254618880000, 259)] (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 sk_nil)))))))) 3 71687 3840000 201 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 19857299, 1067520000, 279), (2, 1523630694971, 81910809600000, 279), (2, 5660477207, 304293120000, 283), (2, 20287421, 1090560000, 285), (2, 1624799260469, 87342950400000, 285), (2, 20717543, 1113600000, 291), (2, 1730349908903, 93010099200000, 291), (2, 6154257263, 330789120000, 295), (2, 22438031, 1205760000, 315), (2, 2198231459039, 118128307200000, 315)] (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 sk_nil)))))))))) 3 71687 3840000 259 315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 71687 3840000 315 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near139 : Good 2 4994648351 269675520000 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 4994648351 269675520000 195 1915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4994648351 269675520000 1915 3635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4994648351 269675520000 3635 5355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4994648351 269675520000 5355 7075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4994648351 269675520000 7075 8259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4994648351 269675520000 8259 9199 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4994648351 269675520000 9199 10163 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4994648351 269675520000 10163 11121 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4994648351 269675520000 11121 12081 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4994648351 269675520000 12081 13023 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4994648351 269675520000 13023 13989 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4994648351 269675520000 13989 14955 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4994648351 269675520000 14955 NB (by decide +kernel) rfl (by decide))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near140 : Good 2 5149922393 278016000000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 5149922393 278016000000 201 1921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5149922393 278016000000 1921 3581 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5149922393 278016000000 3581 4533 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5149922393 278016000000 4533 5493 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5149922393 278016000000 5493 6453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5149922393 278016000000 6453 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near141 : Good 2 5460470477 294696960000 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 5460470477 294696960000 213 1825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5460470477 294696960000 1825 2741 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5460470477 294696960000 2741 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near142 : Good 2 1333519351703 71946370560000 229 NB :=
  (good_split (chkN_sound [] sk_nil 2 1333519351703 71946370560000 229 1589 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1333519351703 71946370560000 1589 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near143 : Good 2 5926292603 319718400000 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 5926292603 319718400000 231 1429 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5926292603 319718400000 1429 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near144 : Good 2 1630403320007 87926730240000 253 NB :=
  (good_split (chkN_sound [] sk_nil 2 1630403320007 87926730240000 253 1455 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1630403320007 87926730240000 1455 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 2 1709282533343 92172034560000 259 NB :=
  (good_split (chkN_sound [] sk_nil 2 1709282533343 92172034560000 259 1425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1709282533343 92172034560000 1425 NB (by decide +kernel) rfl (by decide)))

private theorem near146 : Good 2 1872630825527 100962900480000 271 NB :=
  (chkN_sound [] sk_nil 2 1872630825527 100962900480000 271 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near147 : Good 2 7013210897 378101760000 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 7013210897 378101760000 273 1189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7013210897 378101760000 1189 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near148 : Good 2 7168484939 386442240000 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 7168484939 386442240000 279 1147 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7168484939 386442240000 1147 NB (by decide +kernel) rfl (by decide)))

private theorem near149 : Good 2 2043432271727 110154109440000 283 NB :=
  (chkN_sound [] sk_nil 2 2043432271727 110154109440000 283 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 7323758981 394782720000 285 NB :=
  (chkN_sound [] sk_nil 2 7323758981 394782720000 285 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 7479033023 403123200000 291 NB :=
  (chkN_sound [] sk_nil 2 7479033023 403123200000 291 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 2221686871943 119745661440000 295 NB :=
  (chkN_sound [] sk_nil 2 2221686871943 119745661440000 295 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 8100129191 436485120000 315 NB :=
  (chkN_sound [] sk_nil 2 8100129191 436485120000 315 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 2699930921303 145476042240000 325 NB :=
  (chkN_sound [] sk_nil 2 2699930921303 145476042240000 325 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 8565951317 461506560000 333 NB :=
  (chkN_sound [] sk_nil 2 8565951317 461506560000 333 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 8721225359 469847040000 339 NB :=
  (chkN_sound [] sk_nil 2 8721225359 469847040000 339 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 9342321527 503208960000 363 NB :=
  (chkN_sound [] sk_nil 2 9342321527 503208960000 363 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 9497595569 511549440000 369 NB :=
  (chkN_sound [] sk_nil 2 9497595569 511549440000 369 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 10584513863 569932800000 411 NB :=
  (chkN_sound [] sk_nil 2 10584513863 569932800000 411 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 4543344347927 244627668480000 421 NB :=
  (chkN_sound [] sk_nil 2 4543344347927 244627668480000 421 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 10895061947 586613760000 423 NB :=
  (chkN_sound [] sk_nil 2 10895061947 586613760000 423 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 4942088087783 266071042560000 439 NB :=
  (chkN_sound [] sk_nil 2 4942088087783 266071042560000 439 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 5217233690207 280867054080000 451 NB :=
  (chkN_sound [] sk_nil 2 5217233690207 280867054080000 451 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 11826706199 636656640000 459 NB :=
  (chkN_sound [] sk_nil 2 11826706199 636656640000 459 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 5499832446647 296063408640000 463 NB :=
  (chkN_sound [] sk_nil 2 5499832446647 296063408640000 463 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 11981980241 644997120000 465 NB :=
  (chkN_sound [] sk_nil 2 11981980241 644997120000 465 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 5937705245087 319608583680000 481 NB :=
  (chkN_sound [] sk_nil 2 5937705245087 319608583680000 481 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 12603076409 678359040000 489 NB :=
  (chkN_sound [] sk_nil 2 12603076409 678359040000 489 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near169 : Good 3 25879007 1390080000 21 NB :=
  (good_split (chkN_sound [(2, 4994648351, 269675520000, 195), (2, 5149922393, 278016000000, 201), (2, 5460470477, 294696960000, 213), (2, 1333519351703, 71946370560000, 229), (2, 5926292603, 319718400000, 231), (2, 1630403320007, 87926730240000, 253), (2, 1709282533343, 92172034560000, 259), (2, 1872630825527, 100962900480000, 271), (2, 7013210897, 378101760000, 273), (2, 7168484939, 386442240000, 279)] (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 sk_nil)))))))))) 3 25879007 1390080000 21 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2043432271727, 110154109440000, 283), (2, 7323758981, 394782720000, 285), (2, 7479033023, 403123200000, 291), (2, 2221686871943, 119745661440000, 295), (2, 8100129191, 436485120000, 315), (2, 2699930921303, 145476042240000, 325), (2, 8565951317, 461506560000, 333), (2, 8721225359, 469847040000, 339), (2, 9342321527, 503208960000, 363), (2, 9497595569, 511549440000, 369)] (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 sk_nil)))))))))) 3 25879007 1390080000 279 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 10584513863, 569932800000, 411), (2, 4543344347927, 244627668480000, 421), (2, 10895061947, 586613760000, 423), (2, 4942088087783, 266071042560000, 439), (2, 5217233690207, 280867054080000, 451), (2, 11826706199, 636656640000, 459), (2, 5499832446647, 296063408640000, 463), (2, 11981980241, 644997120000, 465), (2, 5937705245087, 319608583680000, 481), (2, 12603076409, 678359040000, 489)] (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 sk_nil)))))))))) 3 25879007 1390080000 369 489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 25879007 1390080000 489 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near170 : Good 2 94898318669 5123872128000 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 94898318669 5123872128000 195 1915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94898318669 5123872128000 1915 3635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94898318669 5123872128000 3635 5355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94898318669 5123872128000 5355 7075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94898318669 5123872128000 7075 8435 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94898318669 5123872128000 8435 9399 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94898318669 5123872128000 9399 10371 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94898318669 5123872128000 10371 11323 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94898318669 5123872128000 11323 12291 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94898318669 5123872128000 12291 13231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94898318669 5123872128000 13231 14199 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94898318669 5123872128000 14199 15153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 94898318669 5123872128000 15153 NB (by decide +kernel) rfl (by decide))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 2 97848525467 5282342400000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 97848525467 5282342400000 201 1921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 97848525467 5282342400000 1921 3617 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 97848525467 5282342400000 3617 4569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 97848525467 5282342400000 4569 5529 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 97848525467 5282342400000 5529 6481 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 97848525467 5282342400000 6481 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 2 103748939063 5599282944000 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 103748939063 5599282944000 213 1861 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 103748939063 5599282944000 1861 2813 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 103748939063 5599282944000 2813 NB (by decide +kernel) rfl (by decide))))

private theorem near173 : Good 2 25336867682357 1366990977984000 229 NB :=
  (chkN_sound [] sk_nil 2 25336867682357 1366990977984000 229 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near174 : Good 2 112599559457 6074693760000 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 112599559457 6074693760000 231 1551 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 112599559457 6074693760000 1551 NB (by decide +kernel) rfl (by decide)))

private theorem near175 : Good 2 30977663080133 1670620019136000 253 NB :=
  (chkN_sound [] sk_nil 2 30977663080133 1670620019136000 253 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 32476368133517 1751281387584000 259 NB :=
  (chkN_sound [] sk_nil 2 32476368133517 1751281387584000 259 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 35579985685013 1918309054272000 271 NB :=
  (chkN_sound [] sk_nil 2 35579985685013 1918309054272000 271 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 133251007043 7183985664000 273 NB :=
  (chkN_sound [] sk_nil 2 133251007043 7183985664000 273 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 136201213841 7342455936000 279 NB :=
  (chkN_sound [] sk_nil 2 136201213841 7342455936000 279 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 38825213162813 2092943294016000 283 NB :=
  (chkN_sound [] sk_nil 2 38825213162813 2092943294016000 283 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 139151420639 7500926208000 285 NB :=
  (chkN_sound [] sk_nil 2 139151420639 7500926208000 285 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 142101627437 7659396480000 291 NB :=
  (chkN_sound [] sk_nil 2 142101627437 7659396480000 291 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 42212050566917 2275184106816000 295 NB :=
  (chkN_sound [] sk_nil 2 42212050566917 2275184106816000 295 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 153902454629 8293277568000 315 NB :=
  (chkN_sound [] sk_nil 2 153902454629 8293277568000 315 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 162753075023 8768688384000 333 NB :=
  (chkN_sound [] sk_nil 2 162753075023 8768688384000 333 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 165703281821 8927158656000 339 NB :=
  (chkN_sound [] sk_nil 2 165703281821 8927158656000 339 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 177504109013 9561039744000 363 NB :=
  (chkN_sound [] sk_nil 2 177504109013 9561039744000 363 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 180454315811 9719510016000 369 NB :=
  (chkN_sound [] sk_nil 2 180454315811 9719510016000 369 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 195205349801 10511861376000 399 NB :=
  (chkN_sound [] sk_nil 2 195205349801 10511861376000 399 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 93899673667877 5055386558784000 439 NB :=
  (chkN_sound [] sk_nil 2 93899673667877 5055386558784000 439 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 99127440113933 5336512821312000 451 NB :=
  (chkN_sound [] sk_nil 2 99127440113933 5336512821312000 451 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 224707417781 12096564096000 459 NB :=
  (chkN_sound [] sk_nil 2 224707417781 12096564096000 459 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 104496816486293 5625245656896000 463 NB :=
  (chkN_sound [] sk_nil 2 104496816486293 5625245656896000 463 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 227657624579 12255034368000 465 NB :=
  (chkN_sound [] sk_nil 2 227657624579 12255034368000 465 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 112816399656653 6072607234752000 481 NB :=
  (chkN_sound [] sk_nil 2 112816399656653 6072607234752000 481 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 239458451771 12888915456000 489 NB :=
  (chkN_sound [] sk_nil 2 239458451771 12888915456000 489 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 118539800844773 6380356502976000 493 NB :=
  (chkN_sound [] sk_nil 2 118539800844773 6380356502976000 493 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near198 : Good 3 491701133 26411712000 21 NB :=
  (good_split (chkN_sound [(2, 94898318669, 5123872128000, 195), (2, 97848525467, 5282342400000, 201), (2, 103748939063, 5599282944000, 213), (2, 25336867682357, 1366990977984000, 229), (2, 112599559457, 6074693760000, 231), (2, 30977663080133, 1670620019136000, 253), (2, 32476368133517, 1751281387584000, 259), (2, 35579985685013, 1918309054272000, 271), (2, 133251007043, 7183985664000, 273), (2, 136201213841, 7342455936000, 279)] (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 sk_nil)))))))))) 3 491701133 26411712000 21 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 38825213162813, 2092943294016000, 283), (2, 139151420639, 7500926208000, 285), (2, 142101627437, 7659396480000, 291), (2, 42212050566917, 2275184106816000, 295), (2, 153902454629, 8293277568000, 315), (2, 162753075023, 8768688384000, 333), (2, 165703281821, 8927158656000, 339), (2, 177504109013, 9561039744000, 363), (2, 180454315811, 9719510016000, 369), (2, 195205349801, 10511861376000, 399)] (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 sk_nil)))))))))) 3 491701133 26411712000 279 399 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 93899673667877, 5055386558784000, 439), (2, 99127440113933, 5336512821312000, 451), (2, 224707417781, 12096564096000, 459), (2, 104496816486293, 5625245656896000, 463), (2, 227657624579, 12255034368000, 465), (2, 112816399656653, 6072607234752000, 481), (2, 239458451771, 12888915456000, 489), (2, 118539800844773, 6380356502976000, 493)] (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 sk_nil)))))))) 3 491701133 26411712000 399 499 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 491701133 26411712000 499 NB (by decide +kernel) rfl (by decide)))))

private theorem near199 : Good 2 35323317693587 1906926374400000 201 NB :=
  (chkN_sound [] sk_nil 2 35323317693587 1906926374400000 201 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 37453367001743 2021341956864000 213 NB :=
  (chkN_sound [] sk_nil 2 37453367001743 2021341956864000 213 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 40648440963977 2192965330560000 231 NB :=
  (chkN_sound [] sk_nil 2 40648440963977 2192965330560000 231 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 48103613542523 2593419869184000 273 NB :=
  (chkN_sound [] sk_nil 2 48103613542523 2593419869184000 273 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 49168638196601 2650627660416000 279 NB :=
  (chkN_sound [] sk_nil 2 49168638196601 2650627660416000 279 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 50233662850679 2707835451648000 285 NB :=
  (chkN_sound [] sk_nil 2 50233662850679 2707835451648000 285 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 51298687504757 2765043242880000 291 NB :=
  (chkN_sound [] sk_nil 2 51298687504757 2765043242880000 291 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 55558786121069 2993874407808000 315 NB :=
  (chkN_sound [] sk_nil 2 55558786121069 2993874407808000 315 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 58753860083303 3165497781504000 333 NB :=
  (chkN_sound [] sk_nil 2 58753860083303 3165497781504000 333 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 59818884737381 3222705572736000 339 NB :=
  (chkN_sound [] sk_nil 2 59818884737381 3222705572736000 339 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 70469131278161 3794783485056000 399 NB :=
  (chkN_sound [] sk_nil 2 70469131278161 3794783485056000 399 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 72599180586317 3909199067520000 411 NB :=
  (chkN_sound [] sk_nil 2 72599180586317 3909199067520000 411 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 74729229894473 4023614649984000 423 NB :=
  (chkN_sound [] sk_nil 2 74729229894473 4023614649984000 423 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 81119377818941 4366861397376000 459 NB :=
  (chkN_sound [] sk_nil 2 81119377818941 4366861397376000 459 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 82184402473019 4424069188608000 465 NB :=
  (chkN_sound [] sk_nil 2 82184402473019 4424069188608000 465 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 86444501089331 4652900353536000 489 NB :=
  (chkN_sound [] sk_nil 2 86444501089331 4652900353536000 489 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near215 : Good 3 177504109013 9534631872000 21 NB :=
  (good_split (chkN_sound [(2, 35323317693587, 1906926374400000, 201), (2, 37453367001743, 2021341956864000, 213), (2, 40648440963977, 2192965330560000, 231), (2, 48103613542523, 2593419869184000, 273), (2, 49168638196601, 2650627660416000, 279), (2, 50233662850679, 2707835451648000, 285), (2, 51298687504757, 2765043242880000, 291), (2, 55558786121069, 2993874407808000, 315), (2, 58753860083303, 3165497781504000, 333), (2, 59818884737381, 3222705572736000, 339)] (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 sk_nil)))))))))) 3 177504109013 9534631872000 21 339 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 70469131278161, 3794783485056000, 399), (2, 72599180586317, 3909199067520000, 411), (2, 74729229894473, 4023614649984000, 423), (2, 81119377818941, 4366861397376000, 459), (2, 82184402473019, 4424069188608000, 465), (2, 86444501089331, 4652900353536000, 489)] (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 sk_nil)))))) 3 177504109013 9534631872000 339 519 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 177504109013 9534631872000 519 NB (by decide +kernel) rfl (by decide))))

private theorem nearLo : Good 4 3773 192000 17 21 :=
  chkN_sound [(3, 71687, 3840000, 21), (3, 25879007, 1390080000, 21), (3, 491701133, 26411712000, 21), (3, 177504109013, 9534631872000, 21)] (sk_cons near138 (sk_cons near169 (sk_cons near198 (sk_cons near215 sk_nil))))
    4 3773 192000 17 21 (by decide +kernel) rfl (by decide)


private lemma lsk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) (t : ∀ y ∈ l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0) :
    ∀ y ∈ x :: l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0 := List.forall_mem_cons.2 ⟨h, t⟩


set_option maxHeartbeats 3000000 in
private theorem cover0 : LGh 2 2098327 113270400 231 0 :=
  lchk_sound [] lsk_nil
    2 2098327 113270400 231 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover1 : LGh 2 2080001 112285440 229 0 :=
  lchk_sound [] lsk_nil
    2 2080001 112285440 229 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover2 : LGh 2 2134979 115240320 235 0 :=
  lchk_sound [] lsk_nil
    2 2134979 115240320 235 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover3 : LGh 2 2043349 110315520 225 0 :=
  lchk_sound [] lsk_nil
    2 2043349 110315520 225 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover4 : LGh 2 2189957 118195200 241 0 :=
  lchk_sound [] lsk_nil
    2 2189957 118195200 241 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover5 : LGh 2 2208283 119180160 243 0 :=
  lchk_sound [] lsk_nil
    2 2208283 119180160 243 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover6 : LGh 2 2299913 124104960 253 0 :=
  lchk_sound [] lsk_nil
    2 2299913 124104960 253 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover7 : LGh 2 2354891 127059840 259 0 :=
  lchk_sound [] lsk_nil
    2 2354891 127059840 259 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover8 : LGh 2 2409869 130014720 265 0 :=
  lchk_sound [] lsk_nil
    2 2409869 130014720 265 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover9 : LGh 2 2464847 132969600 271 0 :=
  lchk_sound [] lsk_nil
    2 2464847 132969600 271 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover10 : LGh 2 2483173 133954560 273 0 :=
  lchk_sound [] lsk_nil
    2 2483173 133954560 273 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover11 : LGh 2 2538151 136909440 279 0 :=
  lchk_sound [] lsk_nil
    2 2538151 136909440 279 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover12 : LGh 2 2574803 138879360 283 0 :=
  lchk_sound [] lsk_nil
    2 2574803 138879360 283 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover13 : LGh 2 2593129 139864320 285 0 :=
  lchk_sound [] lsk_nil
    2 2593129 139864320 285 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover14 : LGh 2 2648107 142819200 291 0 :=
  lchk_sound [] lsk_nil
    2 2648107 142819200 291 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover15 : LGh 2 2684759 144789120 295 0 :=
  lchk_sound [] lsk_nil
    2 2684759 144789120 295 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover16 : LGh 2 2813041 151683840 309 0 :=
  lchk_sound [] lsk_nil
    2 2813041 151683840 309 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover17 : LGh 2 2849693 153653760 313 0 :=
  lchk_sound [] lsk_nil
    2 2849693 153653760 313 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover18 : LGh 2 2868019 154638720 315 0 :=
  lchk_sound [] lsk_nil
    2 2868019 154638720 315 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover19 : LGh 2 2904671 156608640 319 0 :=
  lchk_sound [] lsk_nil
    2 2904671 156608640 319 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover20 : LGh 2 2959649 159563520 325 0 :=
  lchk_sound [] lsk_nil
    2 2959649 159563520 325 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover21 : LGh 2 3032953 163503360 333 0 :=
  lchk_sound [] lsk_nil
    2 3032953 163503360 333 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover22 : LGh 2 3087931 166458240 339 0 :=
  lchk_sound [] lsk_nil
    2 3087931 166458240 339 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover23 : LGh 2 3179561 171383040 349 0 :=
  lchk_sound [] lsk_nil
    2 3179561 171383040 349 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover24 : LGh 2 3197887 172368000 351 0 :=
  lchk_sound [] lsk_nil
    2 3197887 172368000 351 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover25 : LGh 2 3234539 174337920 355 0 :=
  lchk_sound [] lsk_nil
    2 3234539 174337920 355 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover26 : LGh 2 3289517 177292800 361 0 :=
  lchk_sound [] lsk_nil
    2 3289517 177292800 361 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover27 : LGh 2 3307843 178277760 363 0 :=
  lchk_sound [] lsk_nil
    2 3307843 178277760 363 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover28 : LGh 2 3362821 181232640 369 0 :=
  lchk_sound [] lsk_nil
    2 3362821 181232640 369 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover29 : LGh 2 3417799 184187520 375 0 :=
  lchk_sound [] lsk_nil
    2 3417799 184187520 375 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover30 : LGh 2 3472777 187142400 381 0 :=
  lchk_sound [] lsk_nil
    2 3472777 187142400 381 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover31 : LGh 2 3509429 189112320 385 0 :=
  lchk_sound [] lsk_nil
    2 3509429 189112320 385 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover32 : LGh 2 3564407 192067200 391 0 :=
  lchk_sound [] lsk_nil
    2 3564407 192067200 391 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover33 : LGh 2 3582733 193052160 393 0 :=
  lchk_sound [] lsk_nil
    2 3582733 193052160 393 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover34 : LGh 2 3637711 196007040 399 0 :=
  lchk_sound [] lsk_nil
    2 3637711 196007040 399 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover35 : LGh 2 3674363 197976960 403 0 :=
  lchk_sound [] lsk_nil
    2 3674363 197976960 403 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover36 : LGh 2 3747667 201916800 411 0 :=
  lchk_sound [] lsk_nil
    2 3747667 201916800 411 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover37 : LGh 2 3839297 206841600 421 0 :=
  lchk_sound [] lsk_nil
    2 3839297 206841600 421 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover38 : LGh 2 3857623 207826560 423 0 :=
  lchk_sound [] lsk_nil
    2 3857623 207826560 423 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover39 : LGh 2 3949253 212751360 433 0 :=
  lchk_sound [] lsk_nil
    2 3949253 212751360 433 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover40 : LGh 2 3967579 213736320 435 0 :=
  lchk_sound [] lsk_nil
    2 3967579 213736320 435 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover41 : LGh 2 4004231 215706240 439 0 :=
  lchk_sound [] lsk_nil
    2 4004231 215706240 439 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover42 : LGh 2 4022557 216691200 441 0 :=
  lchk_sound [] lsk_nil
    2 4022557 216691200 441 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover43 : LGh 2 4059209 218661120 445 0 :=
  lchk_sound [] lsk_nil
    2 4059209 218661120 445 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover44 : LGh 2 4114187 221616000 451 0 :=
  lchk_sound [] lsk_nil
    2 4114187 221616000 451 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover45 : LGh 2 4187491 225555840 459 0 :=
  lchk_sound [] lsk_nil
    2 4187491 225555840 459 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover46 : LGh 2 4224143 227525760 463 0 :=
  lchk_sound [] lsk_nil
    2 4224143 227525760 463 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover47 : LGh 2 4242469 228510720 465 0 :=
  lchk_sound [] lsk_nil
    2 4242469 228510720 465 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover48 : LGh 2 4279121 230480640 469 0 :=
  lchk_sound [] lsk_nil
    2 4279121 230480640 469 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover49 : LGh 3 9163 492480 19 0 :=
  lchk_sound [(2, 2098327, 113270400, 231), (2, 2080001, 112285440, 229), (2, 2134979, 115240320, 235), (2, 2043349, 110315520, 225), (2, 2189957, 118195200, 241), (2, 2208283, 119180160, 243), (2, 2299913, 124104960, 253), (2, 2354891, 127059840, 259), (2, 2409869, 130014720, 265), (2, 2464847, 132969600, 271), (2, 2483173, 133954560, 273), (2, 2538151, 136909440, 279), (2, 2574803, 138879360, 283), (2, 2593129, 139864320, 285), (2, 2648107, 142819200, 291), (2, 2684759, 144789120, 295), (2, 2813041, 151683840, 309), (2, 2849693, 153653760, 313), (2, 2868019, 154638720, 315), (2, 2904671, 156608640, 319), (2, 2959649, 159563520, 325), (2, 3032953, 163503360, 333), (2, 3087931, 166458240, 339), (2, 3179561, 171383040, 349), (2, 3197887, 172368000, 351), (2, 3234539, 174337920, 355), (2, 3289517, 177292800, 361), (2, 3307843, 178277760, 363), (2, 3362821, 181232640, 369), (2, 3417799, 184187520, 375), (2, 3472777, 187142400, 381), (2, 3509429, 189112320, 385), (2, 3564407, 192067200, 391), (2, 3582733, 193052160, 393), (2, 3637711, 196007040, 399), (2, 3674363, 197976960, 403), (2, 3747667, 201916800, 411), (2, 3839297, 206841600, 421), (2, 3857623, 207826560, 423), (2, 3949253, 212751360, 433), (2, 3967579, 213736320, 435), (2, 4004231, 215706240, 439), (2, 4022557, 216691200, 441), (2, 4059209, 218661120, 445), (2, 4114187, 221616000, 451), (2, 4187491, 225555840, 459), (2, 4224143, 227525760, 463), (2, 4242469, 228510720, 465), (2, 4279121, 230480640, 469)] (lsk_cons cover0 (lsk_cons cover1 (lsk_cons cover2 (lsk_cons cover3 (lsk_cons cover4 (lsk_cons cover5 (lsk_cons cover6 (lsk_cons cover7 (lsk_cons cover8 (lsk_cons cover9 (lsk_cons cover10 (lsk_cons cover11 (lsk_cons cover12 (lsk_cons cover13 (lsk_cons cover14 (lsk_cons cover15 (lsk_cons cover16 (lsk_cons cover17 (lsk_cons cover18 (lsk_cons cover19 (lsk_cons cover20 (lsk_cons cover21 (lsk_cons cover22 (lsk_cons cover23 (lsk_cons cover24 (lsk_cons cover25 (lsk_cons cover26 (lsk_cons cover27 (lsk_cons cover28 (lsk_cons cover29 (lsk_cons cover30 (lsk_cons cover31 (lsk_cons cover32 (lsk_cons cover33 (lsk_cons cover34 (lsk_cons cover35 (lsk_cons cover36 (lsk_cons cover37 (lsk_cons cover38 (lsk_cons cover39 (lsk_cons cover40 (lsk_cons cover41 (lsk_cons cover42 (lsk_cons cover43 (lsk_cons cover44 (lsk_cons cover45 (lsk_cons cover46 (lsk_cons cover47 (lsk_cons cover48 lsk_nil)))))))))))))))))))))))))))))))))))))))))))))))))
    3 9163 492480 19 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover50 : LGh 2 993377 53625600 99 0 :=
  lchk_sound [] lsk_nil
    2 993377 53625600 99 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover51 : LGh 2 1034341 55814400 103 0 :=
  lchk_sound [] lsk_nil
    2 1034341 55814400 103 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover52 : LGh 2 1054823 56908800 105 0 :=
  lchk_sound [] lsk_nil
    2 1054823 56908800 105 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover53 : LGh 2 1095787 59097600 109 0 :=
  lchk_sound [] lsk_nil
    2 1095787 59097600 109 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover54 : LGh 2 1116269 60192000 111 0 :=
  lchk_sound [] lsk_nil
    2 1116269 60192000 111 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover55 : LGh 2 1157233 62380800 115 0 :=
  lchk_sound [] lsk_nil
    2 1157233 62380800 115 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover56 : LGh 2 1300607 70041600 129 0 :=
  lchk_sound [] lsk_nil
    2 1300607 70041600 129 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover57 : LGh 2 1341571 72230400 133 0 :=
  lchk_sound [] lsk_nil
    2 1341571 72230400 133 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover58 : LGh 2 1403017 75513600 139 0 :=
  lchk_sound [] lsk_nil
    2 1403017 75513600 139 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover59 : LGh 3 10241 547200 21 0 :=
  lchk_sound [(2, 993377, 53625600, 99), (2, 1034341, 55814400, 103), (2, 1054823, 56908800, 105), (2, 1095787, 59097600, 109), (2, 1116269, 60192000, 111), (2, 1157233, 62380800, 115), (2, 1300607, 70041600, 129), (2, 1341571, 72230400, 133), (2, 1403017, 75513600, 139)] (lsk_cons cover50 (lsk_cons cover51 (lsk_cons cover52 (lsk_cons cover53 (lsk_cons cover54 (lsk_cons cover55 (lsk_cons cover56 (lsk_cons cover57 (lsk_cons cover58 lsk_nil)))))))))
    3 10241 547200 21 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover60 : LGh 3 12397 656640 25 0 :=
  lchk_sound [] lsk_nil
    3 12397 656640 25 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover61 : LGh 3 15631 820800 31 0 :=
  lchk_sound [] lsk_nil
    3 15631 820800 31 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover62 : LGh 3 285131 15130080 25 0 :=
  lchk_sound [] lsk_nil
    3 285131 15130080 25 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover63 : LGh 3 16709 875520 33 0 :=
  lchk_sound [] lsk_nil
    3 16709 875520 33 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover64 : LGh 3 453299 23830560 31 0 :=
  lchk_sound [] lsk_nil
    3 453299 23830560 31 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover65 : LGh 3 194579 10424160 21 0 :=
  lchk_sound [] lsk_nil
    3 194579 10424160 21 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover66 : LGh 3 2648107 142819200 19 0 :=
  lchk_sound [] lsk_nil
    3 2648107 142819200 19 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover67 : LGh 3 155771 8399520 19 0 :=
  lchk_sound [] lsk_nil
    3 155771 8399520 19 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover68 : LGh 3 517979 27168480 33 0 :=
  lchk_sound [] lsk_nil
    3 517979 27168480 33 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover69 : LGh 3 19943 1039680 39 0 :=
  lchk_sound [] lsk_nil
    3 19943 1039680 39 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover70 : LGh 4 539 27360 17 0 :=
  lchk_sound [(3, 9163, 492480, 19), (3, 10241, 547200, 21), (3, 12397, 656640, 25), (3, 15631, 820800, 31), (3, 285131, 15130080, 25), (3, 16709, 875520, 33), (3, 453299, 23830560, 31), (3, 194579, 10424160, 21), (3, 2648107, 142819200, 19), (3, 155771, 8399520, 19), (3, 517979, 27168480, 33), (3, 19943, 1039680, 39)] (lsk_cons cover49 (lsk_cons cover59 (lsk_cons cover60 (lsk_cons cover61 (lsk_cons cover62 (lsk_cons cover63 (lsk_cons cover64 (lsk_cons cover65 (lsk_cons cover66 (lsk_cons cover67 (lsk_cons cover68 (lsk_cons cover69 lsk_nil))))))))))))
    4 539 27360 17 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover71 : LGh 2 12136663 654998400 91 0 :=
  lchk_sound [] lsk_nil
    2 12136663 654998400 91 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover72 : LGh 2 13773067 742331520 103 0 :=
  lchk_sound [] lsk_nil
    2 13773067 742331520 103 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover73 : LGh 2 14045801 756887040 105 0 :=
  lchk_sound [] lsk_nil
    2 14045801 756887040 105 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover74 : LGh 2 13227599 713220480 99 0 :=
  lchk_sound [] lsk_nil
    2 13227599 713220480 99 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover75 : LGh 2 14591269 785998080 109 0 :=
  lchk_sound [] lsk_nil
    2 14591269 785998080 109 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover76 : LGh 2 14864003 800553600 111 0 :=
  lchk_sound [] lsk_nil
    2 14864003 800553600 111 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover77 : LGh 3 136367 7277760 25 0 :=
  lchk_sound [(2, 12136663, 654998400, 91), (2, 13773067, 742331520, 103), (2, 14045801, 756887040, 105), (2, 13227599, 713220480, 99), (2, 14591269, 785998080, 109), (2, 14864003, 800553600, 111)] (lsk_cons cover71 (lsk_cons cover72 (lsk_cons cover73 (lsk_cons cover74 (lsk_cons cover75 (lsk_cons cover76 lsk_nil))))))
    3 136367 7277760 25 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover78 : LGh 3 2140369 115534440 21 0 :=
  lchk_sound [] lsk_nil
    3 2140369 115534440 21 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover79 : LGh 3 171941 9097200 31 0 :=
  lchk_sound [] lsk_nil
    3 171941 9097200 31 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover80 : LGh 3 183799 9703680 33 0 :=
  lchk_sound [] lsk_nil
    3 183799 9703680 33 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover81 : LGh 3 219373 11523120 39 0 :=
  lchk_sound [] lsk_nil
    3 219373 11523120 39 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover82 : LGh 4 5929 303240 17 0 :=
  lchk_sound [(3, 136367, 7277760, 25), (3, 2140369, 115534440, 21), (3, 171941, 9097200, 31), (3, 183799, 9703680, 33), (3, 219373, 11523120, 39)] (lsk_cons cover77 (lsk_cons cover78 (lsk_cons cover79 (lsk_cons cover80 (lsk_cons cover81 lsk_nil)))))
    4 5929 303240 17 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover83 : LGh 4 65219 3337920 17 0 :=
  lchk_sound [] lsk_nil
    4 65219 3337920 17 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover84 : LGh 4 717409 36719400 17 0 :=
  lchk_sound [] lsk_nil
    4 717409 36719400 17 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover85 : LGh 4 7891499 403915680 17 0 :=
  lchk_sound [] lsk_nil
    4 7891499 403915680 17 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover86 : LGh 4 86806489 4443074760 17 0 :=
  lchk_sound [] lsk_nil
    4 86806489 4443074760 17 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover87 : LGh 4 954871379 48873824640 17 0 :=
  lchk_sound [] lsk_nil
    4 954871379 48873824640 17 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover88 : LGh 4 10503585169 537612073320 17 0 :=
  lchk_sound [] lsk_nil
    4 10503585169 537612073320 17 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover89 : LGh 4 115539436859 5913732808800 17 0 :=
  lchk_sound [] lsk_nil
    4 115539436859 5913732808800 17 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover90 : LGh 4 1270933805449 65051060899080 17 0 :=
  lchk_sound [] lsk_nil
    4 1270933805449 65051060899080 17 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover91 : LGh 4 13980271859939 715561669892160 17 0 :=
  lchk_sound [] lsk_nil
    4 13980271859939 715561669892160 17 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover92 : LGh 4 153782990459329 7871178368816040 17 0 :=
  lchk_sound [] lsk_nil
    4 153782990459329 7871178368816040 17 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover93 : LGh 2 9104249 491520000 129 0 :=
  lchk_sound [] lsk_nil
    2 9104249 491520000 129 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover94 : LGh 2 9390997 506880000 133 0 :=
  lchk_sound [] lsk_nil
    2 9390997 506880000 133 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover95 : LGh 2 9821119 529920000 139 0 :=
  lchk_sound [] lsk_nil
    2 9821119 529920000 139 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover96 : LGh 2 10681363 576000000 151 0 :=
  lchk_sound [] lsk_nil
    2 10681363 576000000 151 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover97 : LGh 2 10824737 583680000 153 0 :=
  lchk_sound [] lsk_nil
    2 10824737 583680000 153 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover98 : LGh 2 9964493 537600000 141 0 :=
  lchk_sound [] lsk_nil
    2 9964493 537600000 141 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover99 : LGh 2 11254859 606720000 159 0 :=
  lchk_sound [] lsk_nil
    2 11254859 606720000 159 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover100 : LGh 2 11684981 629760000 165 0 :=
  lchk_sound [] lsk_nil
    2 11684981 629760000 165 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover101 : LGh 2 11971729 645120000 169 0 :=
  lchk_sound [] lsk_nil
    2 11971729 645120000 169 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover102 : LGh 2 12401851 668160000 175 0 :=
  lchk_sound [] lsk_nil
    2 12401851 668160000 175 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover103 : LGh 2 12831973 691200000 181 0 :=
  lchk_sound [] lsk_nil
    2 12831973 691200000 181 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover104 : LGh 2 12975347 698880000 183 0 :=
  lchk_sound [] lsk_nil
    2 12975347 698880000 183 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover105 : LGh 2 13692217 737280000 193 0 :=
  lchk_sound [] lsk_nil
    2 13692217 737280000 193 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover106 : LGh 2 13835591 744960000 195 0 :=
  lchk_sound [] lsk_nil
    2 13835591 744960000 195 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover107 : LGh 2 14122339 760320000 199 0 :=
  lchk_sound [] lsk_nil
    2 14122339 760320000 199 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover108 : LGh 2 14265713 768000000 201 0 :=
  lchk_sound [] lsk_nil
    2 14265713 768000000 201 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover109 : LGh 2 15125957 814080000 213 0 :=
  lchk_sound [] lsk_nil
    2 15125957 814080000 213 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover110 : LGh 3 71687 3840000 21 0 :=
  lchk_sound [(2, 9104249, 491520000, 129), (2, 9390997, 506880000, 133), (2, 9821119, 529920000, 139), (2, 10681363, 576000000, 151), (2, 10824737, 583680000, 153), (2, 9964493, 537600000, 141), (2, 11254859, 606720000, 159), (2, 11684981, 629760000, 165), (2, 11971729, 645120000, 169), (2, 12401851, 668160000, 175), (2, 12831973, 691200000, 181), (2, 12975347, 698880000, 183), (2, 13692217, 737280000, 193), (2, 13835591, 744960000, 195), (2, 14122339, 760320000, 199), (2, 14265713, 768000000, 201), (2, 15125957, 814080000, 213)] (lsk_cons cover93 (lsk_cons cover94 (lsk_cons cover95 (lsk_cons cover96 (lsk_cons cover97 (lsk_cons cover98 (lsk_cons cover99 (lsk_cons cover100 (lsk_cons cover101 (lsk_cons cover102 (lsk_cons cover103 (lsk_cons cover104 (lsk_cons cover105 (lsk_cons cover106 (lsk_cons cover107 (lsk_cons cover108 (lsk_cons cover109 lsk_nil)))))))))))))))))
    3 71687 3840000 21 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover111 : LGh 3 86779 4608000 25 0 :=
  lchk_sound [] lsk_nil
    3 86779 4608000 25 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover112 : LGh 3 116963 6144000 33 0 :=
  lchk_sound [] lsk_nil
    3 116963 6144000 33 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover113 : LGh 3 109417 5760000 31 0 :=
  lchk_sound [] lsk_nil
    3 109417 5760000 31 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover114 : LGh 3 64141 3456000 19 0 :=
  lchk_sound [] lsk_nil
    3 64141 3456000 19 0 (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem cover115 : LGh 4 3773 192000 17 0 :=
  lchk_sound [(3, 71687, 3840000, 21), (3, 86779, 4608000, 25), (3, 116963, 6144000, 33), (3, 109417, 5760000, 31), (3, 64141, 3456000, 19)] (lsk_cons cover110 (lsk_cons cover111 (lsk_cons cover112 (lsk_cons cover113 (lsk_cons cover114 lsk_nil)))))
    4 3773 192000 17 0 (by decide +kernel) rfl (by decide)

/- A seed records the two checks for a given 7-exponent and 11-exponent. -/
private def Seed (a b : ℕ) : Prop :=
  let u := 7 ^ a * 11 ^ b
  let s := 40 * sigmaPE 7 a * sigmaPE 11 b
  Good 4 u s 17 (limit a b) ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 11 ^ b = u)
    (hs : 40 * sigmaPE 7 a * sigmaPE 11 b = s) (hinv : 48 * u ≤ s)
    (hg : Good 4 u s 17 (limit a b)) (hl : LGh 4 u s 17 0) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact hl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    27 * (7 ^ i * 11 ^ j) * 17 ^ 4 ≤ 27 * (7 ^ a * 11 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))

private theorem seed2 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 2 * 11 ^ b) * 17 ^ 4 < NB) : Seed 2 b := by
  have hmax : b ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 2 * 11 ^ 13) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 539) (s := 27360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover70
  · exact seed_of_checks (u := 5929) (s := 303240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover82
  · exact seed_of_checks (u := 65219) (s := 3337920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover83
  · exact seed_of_checks (u := 717409) (s := 36719400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near66 cover84
  · exact seed_of_checks (u := 7891499) (s := 403915680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover85
  · exact seed_of_checks (u := 86806489) (s := 4443074760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near96 cover86
  · exact seed_of_checks (u := 954871379) (s := 48873824640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover87
  · exact seed_of_checks (u := 10503585169) (s := 537612073320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover88
  · exact seed_of_checks (u := 115539436859) (s := 5913732808800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover89
  · exact seed_of_checks (u := 1270933805449) (s := 65051060899080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near97 cover90
  · exact seed_of_checks (u := 13980271859939) (s := 715561669892160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover91
  · exact seed_of_checks (u := 153782990459329) (s := 7871178368816040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near98 cover92

private theorem seed_all {a b : ℕ} (hab : a = 2 ∨ a = 3 ∧ b = 1) (hb : 1 ≤ b)
    (h : 27 * (7 ^ a * 11 ^ b) * 17 ^ 4 < NB) : Seed a b := by
  rcases hab with rfl | ⟨rfl,rfl⟩
  · exact seed2 hb h
  · exact seed_of_checks (u := 3773) (s := 192000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) nearLo cover115

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 27 * (7 ^ a * 11 ^ b) := by
  rw [show 27 * (7 ^ a * 11 ^ b) = 3 ^ 3 * 7 ^ a * 11 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma3 (a b : ℕ) :
    ∑ d ∈ (27 * (7 ^ a * 11 ^ b)).divisors, d = 40 * sigmaPE 7 a * sigmaPE 11 b := by
  have hn : ¬ 11 ∣ 27 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 11).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 11 ∣ 27) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    show (27 : ℕ) = 3 ^ 3 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hab : a = 2 ∨ a = 3 ∧ b = 1) (hlo21 : a = 3 → b = 1 → q1 < 21)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 27 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (27 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (27 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * 11 ^ b :=
    le_trans (by decide : 91 ≤ 7 ^ 2 * 11) (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (pow_ge_self (q := 11) (by decide) hb))
  have hbase : 14553 ∣ 27 * (7 ^ a * 11 ^ b) :=
    Nat.mul_dvd_mul_left 27 (Nat.mul_dvd_mul (pow_dvd_pow 7 ha) (pow_dvd_pow 11 hb))
  have small : 27 * (7 ^ a * 11 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 27 * (7 ^ a * 11 ^ b) * 17 ^ 4 =
      27 * (7 ^ a * 11 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all hab hb small
  exact core_gen hu0 (sigma3 a b) (cov7 ha hb) hbase (fun q hq h => nd_zero hq h) hlo21 hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro _ high hthree hfour xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨hp3, rfl, _, he3_eq⟩
  rcases h7 with ⟨hp7, rfl, ha, _⟩
  rcases h11 with ⟨hp11, rfl, hb, _⟩
  have he3 : e3 = 3 := (he3_eq rfl).symm
  subst e3
  change 2 ≤ a at ha
  change 1 ≤ b at hb
  by_cases ha4 : 4 ≤ a
  · apply hfour _ ys _ hpair
    exact ⟨.cons ⟨hp3, rfl, le_rfl, fun _ => rfl⟩
      (.cons ⟨hp7, rfl, ha4, by simp⟩ (.cons ⟨hp11, rfl, hb, by simp⟩ .nil)), hys, hlen⟩
  by_cases highb : a = 3 ∧ 2 ≤ b
  · rcases highb with ⟨rfl, hb'⟩
    apply hthree _ ys _ hpair
    exact ⟨.cons ⟨hp3, rfl, le_rfl, fun _ => rfl⟩
      (.cons ⟨hp7, rfl, le_rfl, fun _ => rfl⟩ (.cons ⟨hp11, rfl, hb', by simp⟩ .nil)), hys, hlen⟩
  have hab : a = 2 ∨ a = 3 ∧ b = 1 := by omega
  by_cases hi : a = 3 ∧ b = 1 ∧ ∀ x ∈ ys.head?, 21 ≤ x.1
  · rcases hi with ⟨rfl, rfl, hi⟩
    apply high _ ys _ hpair
    refine ⟨.cons ⟨hp3, rfl, le_rfl, fun _ => rfl⟩
      (.cons ⟨hp7, rfl, le_rfl, fun _ => rfl⟩
      (.cons ⟨hp11, rfl, le_rfl, fun _ => rfl⟩ .nil)), ?_, hlen⟩
    cases ys with
    | nil => trivial
    | cons x tail => exact ⟨hi x (by simp), hys.2⟩
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 27 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  have hlo21 : a = 3 → b = 1 → q1 < 21 := by
    intro ha' hb'
    by_contra! hge
    exact hi ⟨ha',hb',by simpa using hge⟩
  exact Eleven.core ha hb hab hlo21 hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

