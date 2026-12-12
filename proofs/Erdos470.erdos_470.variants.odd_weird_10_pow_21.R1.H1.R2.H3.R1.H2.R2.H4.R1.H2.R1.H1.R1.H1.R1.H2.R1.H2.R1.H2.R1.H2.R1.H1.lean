import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Write e = 12 + t. The size bound leaves 355 triples (t,a,b). The proper divisors
of 40920957 = 3^12·7·11 cover [46,35606453]. Lift this interval via residues
modulo 11, 7 and 3, then certify the four remaining lifts
under σ(m) ≥ 990000·(m/531441). Prune exceptional excesses 2,5,6,26 by divisibility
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
  | u, s, _, [] => s = 2 * (531441 * u) + D ∧ 531441 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (531441 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (531441 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (531441 * (u * T)) + D ∧ 531441 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (531441 * (u * q ^ e * T)) + D := hW
        _ = 2 * (531441 * (u * (q ^ e * T))) + D := by ring
    · calc 531441 * (u * (q ^ e * T)) = 531441 * (u * q ^ e * T) := by ring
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
    2 * (531441 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 531441 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (531441 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (531441 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (531441 * u) * (q - 1) ^ ys.length)
          = 2 * (531441 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 531441 * u * q ^ ys.length ≤ 531441 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 531441 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (531441 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (531441 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (531441 * (u * T)) := by
    rw [show 2 * (531441 * (u * T)) = 2 * (531441 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (531441 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (531441 * u))) 0) && Nat.blt s (2 * (531441 * u))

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
  let m := 531441 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (531441 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (531441 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (531441 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (531441 * u)) ∣ D)
    (hlt : s < 2 * (531441 * u)) : okB u s = true := by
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
    have heq' : s * sigmaPE q e = 2 * (531441 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 531441 * u * q ^ e < NB := by
      calc 531441 * u * q ^ e = 531441 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (531441 * u) - s) - 1) / (2 * (531441 * u) - s)) = true then
        (s - D + (2 * (531441 * u) - s) - 1) / (2 * (531441 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (531441 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (531441 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 531441 * (u * q ^ j * T) := by
          have hp : 0 < 531441 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 531441 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 531441 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 531441 * u * q ^ j * q ^ k' ≤ 531441 * (u * q ^ e * T) := by
        calc 531441 * u * q ^ j * q ^ k' ≤ 531441 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 531441 * (u * q ^ e * T) := by ring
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

private def baseL : List ℕ := [13640319, 5845851, 4546773, 3720087, 1948617, 1515591, 1240029, 649539, 531441, 505197, 413343, 216513, 177147, 168399, 137781, 72171, 59049, 56133, 45927, 24057, 19683, 18711, 15309, 8019, 6561, 6237, 5103, 2673, 2187, 2079, 1701, 891, 729, 693, 567, 297, 243, 231, 189, 99, 81, 77, 63, 33, 27, 21, 11, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (40920957 % d) 0 && Nat.blt d 40920957) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 46 && Nat.ble 35606453 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 46 ≤ t → t ≤ 35606453 → ∃ T ⊆ (40920957 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (40920957 : ℕ).properDivisors := by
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 40920957 % d = 0 ∧ d < 40920957) {N : ℕ}
    (hN : 40920957 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (40920957 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 40920957 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sig3720087 : ∑ d ∈ Nat.divisors 3720087, d = 6377288 := by
  rw [show (3720087 : ℕ) = 3 ^ 12 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma base_sum : ∑ d ∈ (40920957 : ℕ).properDivisors, d = 35606499 := by
  have h := propsum (N := 3720087 * 11 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig3720087,
    show sigmaPE 11 1 = 12 by rfl, show 3720087 * 11 ^ 1 = 40920957 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 6377288 * 12 = 35606499 + 40920957))

private lemma cov_base : Cov 40920957 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma sub3720087 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 3720087) : R ⊆ Nat.divisors 3720087 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private lemma res11 : ∀ c, c < 11 →
    ∃ R ⊆ Nat.divisors 3720087, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 11 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub3720087 (by decide), by decide⟩
  · exact ⟨{1}, sub3720087 (by decide), by decide⟩
  · exact ⟨{189}, sub3720087 (by decide), by decide⟩
  · exact ⟨{3}, sub3720087 (by decide), by decide⟩
  · exact ⟨{81}, sub3720087 (by decide), by decide⟩
  · exact ⟨{27}, sub3720087 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub3720087 (by decide), by decide⟩
  · exact ⟨{7}, sub3720087 (by decide), by decide⟩
  · exact ⟨{63}, sub3720087 (by decide), by decide⟩
  · exact ⟨{9}, sub3720087 (by decide), by decide⟩
  · exact ⟨{21}, sub3720087 (by decide), by decide⟩

private lemma cov11 : ∀ k, Cov (3720087 * 11 ^ (k + 1))
  | 0 => by
    rw [show 3720087 * 11 ^ (0 + 1) = 40920957 by decide]
    exact cov_base
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov11 k) res11 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨11^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 40920957) (N := 3720087 * 11 ^ (k+1)) ⟨11 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at h
      rw [sig3720087]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (4782969000 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 4782969000 * x * x ≤ 4782969000 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (531441 * (u * q ^ e)) < s * sigmaPE q e ∧ 531441 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (531441 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 531441 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (531441 * (u * T)) < s * W ∧ 531441 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (531441 * (u * (q ^ e * T))) = 2 * (531441 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 531441 * (u * (q ^ e * T)) = 531441 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 990000 * u ≤ s) : 990000 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 990000 * (u * q ^ e) = (990000 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 990000 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 4782969000 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 9000 * u ≤ q := by omega
      have h1 : 4782969000 * u * u ≤ 531441 * (u * T) := by
        calc 4782969000 * u * u = 531441 * u * (9000 * u) := by ring
          _ ≤ 531441 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 531441 * (u * T) := by ring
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
    have e1 : 2 * (531441 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (531441 * u) * (t - 1) ^ ys.length * T
          = 2 * (531441 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 531441 * u * t ^ ys.length ≤ 531441 * u * T := Nat.mul_le_mul_left _ htT
      _ = 531441 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 531441 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    531441 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 531441 * u - 46) / 50 < q := by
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
      (if Nat.blt (s * se) (2 * (531441 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 990000 * u ≤ s)
    (hnext : ∀ u' s', 990000 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (531441 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 990000 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  990000 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 990000 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 990000 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 531441 * u)
    (hs : ∑ d ∈ (531441 * u).divisors, d = s) :
    ∑ d ∈ (531441 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 531441 * (u * q ^ e) = 531441 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 531441 * u) : ¬ q ∣ 531441 * (u * p ^ k) := by
  rw [show 531441 * (u * p ^ k) = 531441 * u * p ^ k by ring]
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
    (hu0 : 77 ≤ u0) (hS0 : ∑ d ∈ (531441 * u0).divisors, d = S0)
    (hcov0 : Cov (531441 * u0)) (h40920957 : 40920957 ∣ 531441 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 531441 * u0)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 531441 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 531441 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 77 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
  have hb2 : 77 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 77 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 77 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 531441 * u0 ∣ 531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 531441 * u0 ∈ (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      531441 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 531441 * (u0 * q1 ^ e1) ∈
      (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      531441 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 531441 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      531441 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 531441 * u0) (by omega)
  have hP1 := propsum (N := 531441 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 531441 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h40920957 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 531441 * u := fun u => ⟨177147 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (531441 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 531441 * u0 * q1 ^ e1 = 531441 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (531441 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 531441 * (u0 * q1 ^ e1) * q2 ^ e2 = 531441 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (531441 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 531441 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (531441 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 3360203 3571077206784 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 153 1873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 1873 3593 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 3593 5313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 5313 7033 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 7033 8613 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 8613 9603 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 9603 10567 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 10567 11567 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 11567 12543 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 12543 13503 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 13503 14493 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 14493 15481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 3571077206784 15481 16449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3360203 3571077206784 16449 NB (by decide +kernel) rfl (by decide)))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 3493721 3712040780736 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 3493721 3712040780736 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3493721 3712040780736 1879 3195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3493721 3712040780736 3195 4155 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3493721 3712040780736 4155 5121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3493721 3712040780736 5121 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 3627239 3853004354688 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 3627239 3853004354688 165 1785 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3627239 3853004354688 1785 2773 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3627239 3853004354688 2773 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 620613917 659169165728544 169 NB :=
  (good_split (chkN_sound [] sk_nil 2 620613917 659169165728544 169 1665 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 620613917 659169165728544 1665 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 2 666010037 707237744446176 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 666010037 707237744446176 175 1533 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 666010037 707237744446176 1533 NB (by decide +kernel) rfl (by decide)))

private theorem near5 : Good 2 4294829 4557822224448 195 NB :=
  (chkN_sound [] sk_nil 2 4294829 4557822224448 195 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 863616677 916427688190944 199 NB :=
  (chkN_sound [] sk_nil 2 863616677 916427688190944 199 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 4428347 4698785798400 201 NB :=
  (chkN_sound [] sk_nil 2 4428347 4698785798400 201 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 4695383 4980712946304 213 NB :=
  (chkN_sound [] sk_nil 2 4695383 4980712946304 213 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 1146674837 1215975282838944 229 NB :=
  (chkN_sound [] sk_nil 2 1146674837 1215975282838944 229 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 5095937 5403603668160 231 NB :=
  (chkN_sound [] sk_nil 2 5095937 5403603668160 231 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 1271113613 1347635260910112 241 NB :=
  (chkN_sound [] sk_nil 2 1271113613 1347635260910112 241 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 1610249333 1706387556617952 271 NB :=
  (chkN_sound [] sk_nil 2 1610249333 1706387556617952 271 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 6164081 6531312259776 279 NB :=
  (chkN_sound [] sk_nil 2 6164081 6531312259776 279 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 1757119133 1861729415113056 283 NB :=
  (chkN_sound [] sk_nil 2 1757119133 1861729415113056 283 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 6297599 6672275833728 285 NB :=
  (chkN_sound [] sk_nil 2 6297599 6672275833728 285 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 6431117 6813239407680 291 NB :=
  (chkN_sound [] sk_nil 2 6431117 6813239407680 291 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 1910397797 2023837525157856 295 NB :=
  (chkN_sound [] sk_nil 2 1910397797 2023837525157856 295 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 2152332413 2279686411880736 313 NB :=
  (chkN_sound [] sk_nil 2 2152332413 2279686411880736 313 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 6965189 7377093703488 315 NB :=
  (chkN_sound [] sk_nil 2 6965189 7377093703488 315 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 2772924077 2935871848627296 355 NB :=
  (chkN_sound [] sk_nil 2 2772924077 2935871848627296 355 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 8033333 8504802295104 363 NB :=
  (chkN_sound [] sk_nil 2 8033333 8504802295104 363 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 8166851 8645765869056 369 NB :=
  (chkN_sound [] sk_nil 2 8166851 8645765869056 369 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 8433887 8927693016960 381 NB :=
  (chkN_sound [] sk_nil 2 8433887 8927693016960 381 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 8834441 9350583738816 399 NB :=
  (chkN_sound [] sk_nil 2 8834441 9350583738816 399 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 9101477 9632510886720 411 NB :=
  (chkN_sound [] sk_nil 2 9101477 9632510886720 411 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 3906758933 4134485117941152 421 NB :=
  (chkN_sound [] sk_nil 2 3906758933 4134485117941152 421 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 9368513 9914438034624 423 NB :=
  (chkN_sound [] sk_nil 2 9368513 9914438034624 423 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 4249633157 4496902466571744 439 NB :=
  (chkN_sound [] sk_nil 2 4249633157 4496902466571744 439 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near29 : Good 3 22253 23493928992 19 NB :=
  (good_split (chkN_sound [(2, 3360203, 3571077206784, 153), (2, 3493721, 3712040780736, 159), (2, 3627239, 3853004354688, 165), (2, 620613917, 659169165728544, 169), (2, 666010037, 707237744446176, 175), (2, 4294829, 4557822224448, 195), (2, 863616677, 916427688190944, 199), (2, 4428347, 4698785798400, 201), (2, 4695383, 4980712946304, 213), (2, 1146674837, 1215975282838944, 229)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 22253 23493928992 19 229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5095937, 5403603668160, 231), (2, 1271113613, 1347635260910112, 241), (2, 1610249333, 1706387556617952, 271), (2, 6164081, 6531312259776, 279), (2, 1757119133, 1861729415113056, 283), (2, 6297599, 6672275833728, 285), (2, 6431117, 6813239407680, 291), (2, 1910397797, 2023837525157856, 295), (2, 2152332413, 2279686411880736, 313), (2, 6965189, 7377093703488, 315)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 sk_nil)))))))))) 3 22253 23493928992 229 315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2772924077, 2935871848627296, 355), (2, 8033333, 8504802295104, 363), (2, 8166851, 8645765869056, 369), (2, 8433887, 8927693016960, 381), (2, 8834441, 9350583738816, 399), (2, 9101477, 9632510886720, 411), (2, 3906758933, 4134485117941152, 421), (2, 9368513, 9914438034624, 423), (2, 4249633157, 4496902466571744, 439)] (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 sk_nil))))))))) 3 22253 23493928992 315 447 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22253 23493928992 447 NB (by decide +kernel) rfl (by decide)))))

private theorem near30 : Good 2 1009685369 1072997429717568 159 NB :=
  (chkN_sound [] sk_nil 2 1009685369 1072997429717568 159 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 1048272071 1113744167554944 165 NB :=
  (chkN_sound [] sk_nil 2 1048272071 1113744167554944 165 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 1241205581 1317477856741824 195 NB :=
  (chkN_sound [] sk_nil 2 1241205581 1317477856741824 195 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 1279792283 1358224594579200 201 NB :=
  (chkN_sound [] sk_nil 2 1279792283 1358224594579200 201 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 1356965687 1439718070253952 213 NB :=
  (chkN_sound [] sk_nil 2 1356965687 1439718070253952 213 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 1472725793 1561958283766080 231 NB :=
  (chkN_sound [] sk_nil 2 1472725793 1561958283766080 231 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 1858592813 1969425662139840 291 NB :=
  (chkN_sound [] sk_nil 2 1858592813 1969425662139840 291 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 2012939621 2132412613489344 315 NB :=
  (chkN_sound [] sk_nil 2 2012939621 2132412613489344 315 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 2128699727 2254652827001472 333 NB :=
  (chkN_sound [] sk_nil 2 2128699727 2254652827001472 333 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 2167286429 2295399564838848 339 NB :=
  (chkN_sound [] sk_nil 2 2167286429 2295399564838848 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near40 : Good 3 6431117 6791122972896 19 NB :=
  (good_split (chkN_sound [(2, 1009685369, 1072997429717568, 159), (2, 1048272071, 1113744167554944, 165), (2, 1241205581, 1317477856741824, 195), (2, 1279792283, 1358224594579200, 201), (2, 1356965687, 1439718070253952, 213), (2, 1472725793, 1561958283766080, 231), (2, 1858592813, 1969425662139840, 291), (2, 2012939621, 2132412613489344, 315), (2, 2128699727, 2254652827001472, 333), (2, 2167286429, 2295399564838848, 339)] (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 sk_nil)))))))))) 3 6431117 6791122972896 19 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6431117 6791122972896 339 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near41 : Good 2 98021 104077340160 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 98021 104077340160 69 1309 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 98021 104077340160 1309 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near42 : Good 2 440016269 467307257318400 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 440016269 467307257318400 69 1549 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 440016269 467307257318400 1549 NB (by decide +kernel) rfl (by decide)))

private theorem near43 : Good 2 7374983 7825697650560 73 NB :=
  (chkN_sound [] sk_nil 2 7374983 7825697650560 73 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 106799 113260634880 75 NB :=
  (chkN_sound [] sk_nil 2 106799 113260634880 75 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 569131871 603679183910400 75 NB :=
  (chkN_sound [] sk_nil 2 569131871 603679183910400 75 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 115577 122443929600 81 NB :=
  (chkN_sound [] sk_nil 2 115577 122443929600 81 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 11588423 12261229000320 91 NB :=
  (chkN_sound [] sk_nil 2 11588423 12261229000320 91 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 14924063 15769247583360 103 NB :=
  (chkN_sound [] sk_nil 2 14924063 15769247583360 103 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 150689 159177108480 105 NB :=
  (chkN_sound [] sk_nil 2 150689 159177108480 105 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 1598659601 1688869120972800 105 NB :=
  (chkN_sound [] sk_nil 2 1598659601 1688869120972800 105 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 43786127 46074120159360 175 NB :=
  (chkN_sound [] sk_nil 2 43786127 46074120159360 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near52 : Good 3 1463 1530549120 21 NB :=
  (good_split (chkN_sound [(2, 98021, 104077340160, 69), (2, 440016269, 467307257318400, 69), (2, 7374983, 7825697650560, 73), (2, 106799, 113260634880, 75), (2, 569131871, 603679183910400, 75), (2, 115577, 122443929600, 81), (2, 11588423, 12261229000320, 91), (2, 14924063, 15769247583360, 103), (2, 150689, 159177108480, 105), (2, 1598659601, 1688869120972800, 105)] (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 sk_nil)))))))))) 3 1463 1530549120 21 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 43786127, 46074120159360, 175)] (sk_cons near51 sk_nil) 3 1463 1530549120 105 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near53 : Good 2 41723297 44324702515200 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 41723297 44324702515200 81 1801 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41723297 44324702515200 1801 2837 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41723297 44324702515200 2837 3789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41723297 44324702515200 3789 NB (by decide +kernel) rfl (by decide)))))

private theorem near54 : Good 2 54398729 57622113269760 105 NB :=
  (chkN_sound [] sk_nil 2 54398729 57622113269760 105 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 6743857967 7137939281291520 115 NB :=
  (chkN_sound [] sk_nil 2 6743857967 7137939281291520 115 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 67074161 70919524024320 129 NB :=
  (chkN_sound [] sk_nil 2 67074161 70919524024320 129 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 9063462023 9581338507441920 133 NB :=
  (chkN_sound [] sk_nil 2 9063462023 9581338507441920 133 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 82918451 87541287467520 159 NB :=
  (chkN_sound [] sk_nil 2 82918451 87541287467520 159 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 86087309 90865640156160 165 NB :=
  (chkN_sound [] sk_nil 2 86087309 90865640156160 165 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 15806791847 16678831497688320 175 NB :=
  (chkN_sound [] sk_nil 2 15806791847 16678831497688320 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near61 : Good 3 528143 554058781440 21 NB :=
  (good_split (chkN_sound [(2, 41723297, 44324702515200, 81), (2, 54398729, 57622113269760, 105), (2, 6743857967, 7137939281291520, 115), (2, 67074161, 70919524024320, 129), (2, 9063462023, 9581338507441920, 133), (2, 82918451, 87541287467520, 159), (2, 86087309, 90865640156160, 165), (2, 15806791847, 16678831497688320, 175)] (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 sk_nil)))))))) 3 528143 554058781440 21 179 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 528143 554058781440 179 NB (by decide +kernel) rfl (by decide)))

private theorem near62 : Good 2 792742643 842175469985280 81 NB :=
  (chkN_sound [] sk_nil 2 792742643 842175469985280 81 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 1635658871 1726459713469824 165 NB :=
  (chkN_sound [] sk_nil 2 1635658871 1726459713469824 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near64 : Good 3 10034717 10527193374816 21 NB :=
  (good_split (chkN_sound [(2, 792742643, 842175469985280, 81), (2, 1635658871, 1726459713469824, 165)] (sk_cons near62 (sk_cons near63 sk_nil)) 3 10034717 10527193374816 21 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10034717 10527193374816 195 NB (by decide +kernel) rfl (by decide)))

private theorem near65 : Good 3 21547757 22388949054816 25 NB :=
  (chkN_sound [] sk_nil 3 21547757 22388949054816 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near66 : Good 2 2007467 2132973253632 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 2007467 2132973253632 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2007467 2132973253632 1753 3221 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2007467 2132973253632 3221 4173 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2007467 2132973253632 4173 5149 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2007467 2132973253632 5149 NB (by decide +kernel) rfl (by decide))))))

private theorem near67 : Good 2 143048213 150441269795232 49 NB :=
  (chkN_sound [] sk_nil 2 143048213 150441269795232 49 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 225419117 236026821597216 61 NB :=
  (chkN_sound [] sk_nil 2 225419117 236026821597216 61 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 3950177 4132635678912 63 NB :=
  (chkN_sound [] sk_nil 2 3950177 4132635678912 63 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 14698608617 15381669996910464 63 NB :=
  (chkN_sound [] sk_nil 2 14698608617 15381669996910464 63 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 326440037 340809132681888 73 NB :=
  (chkN_sound [] sk_nil 2 326440037 340809132681888 73 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 4727261 4932500649024 75 NB :=
  (chkN_sound [] sk_nil 2 4727261 4932500649024 75 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 5115803 5332433134080 81 NB :=
  (chkN_sound [] sk_nil 2 5115803 5332433134080 81 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 31927726523 33285047622927360 81 NB :=
  (chkN_sound [] sk_nil 2 31927726523 33285047622927360 81 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 446110973 464788203049248 85 NB :=
  (chkN_sound [] sk_nil 2 446110973 464788203049248 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near76 : Good 3 64757 66655414176 31 NB :=
  (good_split (chkN_sound [(2, 2007467, 2132973253632, 33), (2, 143048213, 150441269795232, 49), (2, 225419117, 236026821597216, 61), (2, 3950177, 4132635678912, 63), (2, 14698608617, 15381669996910464, 63), (2, 326440037, 340809132681888, 73), (2, 4727261, 4932500649024, 75), (2, 5115803, 5332433134080, 81), (2, 31927726523, 33285047622927360, 81), (2, 446110973, 464788203049248, 85)] (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 sk_nil)))))))))) 3 64757 66655414176 31 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 64757 66655414176 85 NB (by decide +kernel) rfl (by decide)))

private theorem near77 : Good 2 1688279747 1793903972662272 33 NB :=
  (chkN_sound [] sk_nil 2 1688279747 1793903972662272 33 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 3 54460637 56059499145696 31 NB :=
  (chkN_sound [(2, 1688279747, 1793903972662272, 33)] (sk_cons near77 sk_nil) 3 54460637 56059499145696 31 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 5272883 5527118982144 49 NB :=
  (chkN_sound [] sk_nil 2 5272883 5527118982144 49 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 33050022467 34471896632540160 63 NB :=
  (chkN_sound [] sk_nil 2 33050022467 34471896632540160 63 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 159929 166523744256 69 NB :=
  (chkN_sound [] sk_nil 2 159929 166523744256 69 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 717921281 747691611709440 69 NB :=
  (chkN_sound [] sk_nil 2 717921281 747691611709440 69 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 48100725827 50095340433411072 69 NB :=
  (chkN_sound [] sk_nil 2 48100725827 50095340433411072 69 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 12032867 12521116240896 73 NB :=
  (chkN_sound [] sk_nil 2 12032867 12521116240896 73 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 174251 181217015808 75 NB :=
  (chkN_sound [] sk_nil 2 174251 181217015808 75 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 928583579 965886694256640 75 NB :=
  (chkN_sound [] sk_nil 2 928583579 965886694256640 75 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 67786601267 70509731129613312 75 NB :=
  (chkN_sound [] sk_nil 2 67786601267 70509731129613312 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near88 : Good 3 2387 2448878592 33 NB :=
  (good_split (chkN_sound [(2, 5272883, 5527118982144, 49), (2, 33050022467, 34471896632540160, 63), (2, 159929, 166523744256, 69), (2, 717921281, 747691611709440, 69), (2, 48100725827, 50095340433411072, 69), (2, 12032867, 12521116240896, 73), (2, 174251, 181217015808, 75), (2, 928583579, 965886694256640, 75), (2, 67786601267, 70509731129613312, 75)] (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 sk_nil))))))))) 3 2387 2448878592 33 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2387 2448878592 77 NB (by decide +kernel) rfl (by decide)))

private theorem near89 : Good 3 2849 2908043328 39 NB :=
  (chkN_sound [] sk_nil 3 2849 2908043328 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near90 : Good 4 77 76527456 17 NB :=
  (good_split (chkN_sound [(3, 22253, 23493928992, 19), (3, 6431117, 6791122972896, 19), (3, 1463, 1530549120, 21), (3, 528143, 554058781440, 21), (3, 10034717, 10527193374816, 21), (3, 21547757, 22388949054816, 25), (3, 64757, 66655414176, 31), (3, 54460637, 56059499145696, 31), (3, 2387, 2448878592, 33), (3, 2849, 2908043328, 39)] (sk_cons near29 (sk_cons near40 (sk_cons near52 (sk_cons near61 (sk_cons near64 (sk_cons near65 (sk_cons near76 (sk_cons near78 (sk_cons near88 (sk_cons near89 sk_nil)))))))))) 4 77 76527456 17 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 77 76527456 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near91 : Good 2 27792611 29502864837120 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 27792611 29502864837120 159 1389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27792611 29502864837120 1389 NB (by decide +kernel) rfl (by decide)))

private theorem near92 : Good 2 28854749 30623226792960 165 NB :=
  (chkN_sound [] sk_nil 2 28854749 30623226792960 165 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 34165439 36225036572160 195 NB :=
  (chkN_sound [] sk_nil 2 34165439 36225036572160 195 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 35227577 37345398528000 201 NB :=
  (chkN_sound [] sk_nil 2 35227577 37345398528000 201 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 37351853 39586122439680 213 NB :=
  (chkN_sound [] sk_nil 2 37351853 39586122439680 213 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 40538267 42947208307200 231 NB :=
  (chkN_sound [] sk_nil 2 40538267 42947208307200 231 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 11152626023 11811042465457920 253 NB :=
  (chkN_sound [] sk_nil 2 11152626023 11811042465457920 253 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 51159647 54150827865600 291 NB :=
  (chkN_sound [] sk_nil 2 51159647 54150827865600 291 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 15197247527 16085223326987520 295 NB :=
  (chkN_sound [] sk_nil 2 15197247527 16085223326987520 295 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 55408199 58632275688960 315 NB :=
  (chkN_sound [] sk_nil 2 55408199 58632275688960 315 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 58594613 61993361556480 333 NB :=
  (chkN_sound [] sk_nil 2 58594613 61993361556480 333 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 59656751 63113723512320 339 NB :=
  (chkN_sound [] sk_nil 2 59656751 63113723512320 339 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 63905303 67595171335680 363 NB :=
  (chkN_sound [] sk_nil 2 63905303 67595171335680 363 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 64967441 68715533291520 369 NB :=
  (chkN_sound [] sk_nil 2 64967441 68715533291520 369 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near105 : Good 3 177023 186726992640 21 NB :=
  (good_split (chkN_sound [(2, 27792611, 29502864837120, 159), (2, 28854749, 30623226792960, 165), (2, 34165439, 36225036572160, 195), (2, 35227577, 37345398528000, 201), (2, 37351853, 39586122439680, 213), (2, 40538267, 42947208307200, 231), (2, 11152626023, 11811042465457920, 253)] (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 sk_nil))))))) 3 177023 186726992640 21 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 51159647, 54150827865600, 291), (2, 15197247527, 16085223326987520, 295), (2, 55408199, 58632275688960, 315), (2, 58594613, 61993361556480, 333), (2, 59656751, 63113723512320, 339), (2, 63905303, 67595171335680, 363), (2, 64967441, 68715533291520, 369)] (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 sk_nil))))))) 3 177023 186726992640 259 385 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 177023 186726992640 385 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near106 : Good 3 7835597 8131960529472 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 7835597 8131960529472 31 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7835597 8131960529472 115 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near107 : Good 2 10686599 11353001152512 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 10686599 11353001152512 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10686599 11353001152512 1759 2855 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10686599 11353001152512 2855 3825 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10686599 11353001152512 3825 NB (by decide +kernel) rfl (by decide)))))

private theorem near108 : Good 2 485518187 514768973309952 43 NB :=
  (chkN_sound [] sk_nil 2 485518187 514768973309952 43 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 1989729203 2083275711485952 85 NB :=
  (chkN_sound [] sk_nil 2 1989729203 2083275711485952 85 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 2287798667 2393391900862464 91 NB :=
  (chkN_sound [] sk_nil 2 2287798667 2393391900862464 91 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 2946324227 3078157128271872 103 NB :=
  (chkN_sound [] sk_nil 2 2946324227 3078157128271872 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near112 : Good 3 288827 298763188224 33 NB :=
  (good_split (chkN_sound [(2, 10686599, 11353001152512, 39), (2, 485518187, 514768973309952, 43), (2, 1989729203, 2083275711485952, 85), (2, 2287798667, 2393391900862464, 91), (2, 2946324227, 3078157128271872, 103)] (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 sk_nil))))) 3 288827 298763188224 33 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 288827 298763188224 105 NB (by decide +kernel) rfl (by decide)))

private theorem near113 : Good 3 344729 354781286016 39 NB :=
  (chkN_sound [] sk_nil 3 344729 354781286016 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near114 : Good 4 9317 9336349632 17 NB :=
  (good_split (chkN_sound [(3, 177023, 186726992640, 21), (3, 7835597, 8131960529472, 31), (3, 288827, 298763188224, 33), (3, 344729, 354781286016, 39)] (sk_cons near105 (sk_cons near106 (sk_cons near112 (sk_cons near113 sk_nil)))) 4 9317 9336349632 17 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 9317 9336349632 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 2 266773661 283469176142400 139 NB :=
  (good_split (chkN_sound [] sk_nil 2 266773661 283469176142400 139 1859 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 266773661 283469176142400 1859 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 2 290140697 308118669720000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 290140697 308118669720000 151 1547 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 290140697 308118669720000 1547 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near117 : Good 2 305718721 324551665438400 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 305718721 324551665438400 159 1279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 305718721 324551665438400 1279 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 2 317402239 336876412227200 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 317402239 336876412227200 165 1213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 317402239 336876412227200 1213 NB (by decide +kernel) rfl (by decide)))

private theorem near119 : Good 2 336874769 357417656875200 175 NB :=
  (chkN_sound [] sk_nil 2 336874769 357417656875200 175 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 371925323 394391897241600 193 NB :=
  (chkN_sound [] sk_nil 2 371925323 394391897241600 193 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 375819829 398500146171200 195 NB :=
  (chkN_sound [] sk_nil 2 375819829 398500146171200 195 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 387503347 410824892960000 201 NB :=
  (chkN_sound [] sk_nil 2 387503347 410824892960000 201 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 410870383 435474386537600 213 NB :=
  (chkN_sound [] sk_nil 2 410870383 435474386537600 213 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 547178093 579263099073600 283 NB :=
  (chkN_sound [] sk_nil 2 547178093 579263099073600 283 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 551072599 583371348003200 285 NB :=
  (chkN_sound [] sk_nil 2 551072599 583371348003200 285 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 562756117 595696094792000 291 NB :=
  (chkN_sound [] sk_nil 2 562756117 595696094792000 291 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 605595683 640886833017600 313 NB :=
  (chkN_sound [] sk_nil 2 605595683 640886833017600 313 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 609490189 644995081947200 315 NB :=
  (chkN_sound [] sk_nil 2 609490189 644995081947200 315 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 617279201 653211579806400 319 NB :=
  (chkN_sound [] sk_nil 2 617279201 653211579806400 319 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 644540743 681969322313600 333 NB :=
  (chkN_sound [] sk_nil 2 644540743 681969322313600 333 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 656224261 694294069102400 339 NB :=
  (chkN_sound [] sk_nil 2 656224261 694294069102400 339 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 675696791 714835313750400 349 NB :=
  (chkN_sound [] sk_nil 2 675696791 714835313750400 349 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near133 : Good 3 1947253 2054124464800 21 NB :=
  (good_split (chkN_sound [(2, 266773661, 283469176142400, 139), (2, 290140697, 308118669720000, 151), (2, 305718721, 324551665438400, 159), (2, 317402239, 336876412227200, 165), (2, 336874769, 357417656875200, 175), (2, 371925323, 394391897241600, 193), (2, 375819829, 398500146171200, 195), (2, 387503347, 410824892960000, 201), (2, 410870383, 435474386537600, 213)] (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 sk_nil))))))))) 3 1947253 2054124464800 21 245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 547178093, 579263099073600, 283), (2, 551072599, 583371348003200, 285), (2, 562756117, 595696094792000, 291), (2, 605595683, 640886833017600, 313), (2, 609490189, 644995081947200, 315), (2, 617279201, 653211579806400, 319), (2, 644540743, 681969322313600, 333), (2, 656224261, 694294069102400, 339), (2, 675696791, 714835313750400, 349)] (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 sk_nil))))))))) 3 1947253 2054124464800 245 351 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1947253 2054124464800 351 NB (by decide +kernel) rfl (by decide))))

private theorem near134 : Good 3 36997807 39131071054440 21 NB :=
  (chkN_sound [] sk_nil 3 36997807 39131071054440 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 2 143789261 152826860181120 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 143789261 152826860181120 63 1783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 143789261 152826860181120 1783 3503 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 143789261 152826860181120 3503 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near136 : Good 2 157932467 167616556327680 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 157932467 167616556327680 69 1309 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 157932467 167616556327680 1309 NB (by decide +kernel) rfl (by decide)))

private theorem near137 : Good 2 172075673 182406252474240 75 NB :=
  (chkN_sound [] sk_nil 2 172075673 182406252474240 75 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 24045807401 25396373233001280 103 NB :=
  (chkN_sound [] sk_nil 2 24045807401 25396373233001280 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near139 : Good 3 2357201 2464949357760 25 NB :=
  (good_split (chkN_sound [(2, 143789261, 152826860181120, 63), (2, 157932467, 167616556327680, 69), (2, 172075673, 182406252474240, 75), (2, 24045807401, 25396373233001280, 103)] (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 sk_nil)))) 3 2357201 2464949357760 25 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2357201 2464949357760 103 NB (by decide +kernel) rfl (by decide)))

private theorem near140 : Good 2 181299503 191033575226400 63 NB :=
  (chkN_sound [] sk_nil 2 181299503 191033575226400 63 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 199132241 209520695409600 69 NB :=
  (chkN_sound [] sk_nil 2 199132241 209520695409600 69 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 14982472043 15754107582783600 73 NB :=
  (chkN_sound [] sk_nil 2 14982472043 15754107582783600 73 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 216964979 228007815592800 75 NB :=
  (chkN_sound [] sk_nil 2 216964979 228007815592800 75 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 234797717 246494935776000 81 NB :=
  (chkN_sound [] sk_nil 2 234797717 246494935776000 81 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 23542186283 24683386631269200 91 NB :=
  (chkN_sound [] sk_nil 2 23542186283 24683386631269200 91 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 30318626723 31745466541251600 103 NB :=
  (chkN_sound [] sk_nil 2 30318626723 31745466541251600 103 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 306128669 320443416508800 105 NB :=
  (chkN_sound [] sk_nil 2 306128669 320443416508800 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near148 : Good 3 2972123 3081186697200 31 NB :=
  (good_split (chkN_sound [(2, 181299503, 191033575226400, 63), (2, 199132241, 209520695409600, 69), (2, 14982472043, 15754107582783600, 73), (2, 216964979, 228007815592800, 75), (2, 234797717, 246494935776000, 81), (2, 23542186283, 24683386631269200, 91), (2, 30318626723, 31745466541251600, 103), (2, 306128669, 320443416508800, 105)] (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 sk_nil)))))))) 3 2972123 3081186697200 31 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2972123 3081186697200 111 NB (by decide +kernel) rfl (by decide)))

private theorem near149 : Good 2 4051003649 4293941781217920 49 NB :=
  (chkN_sound [] sk_nil 2 4051003649 4293941781217920 49 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 3 86191567 89457120442040 31 NB :=
  (chkN_sound [(2, 4051003649, 4293941781217920, 49)] (sk_cons near149 sk_nil) 3 86191567 89457120442040 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near151 : Good 2 117552589 124890767459840 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 117552589 124890767459840 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 117552589 124890767459840 1759 2811 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 117552589 124890767459840 2811 3571 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 117552589 124890767459840 3571 NB (by decide +kernel) rfl (by decide)))))

private theorem near152 : Good 2 149323559 157756758896640 49 NB :=
  (chkN_sound [] sk_nil 2 149323559 157756758896640 49 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 7018207273 7417854267285760 49 NB :=
  (chkN_sound [] sk_nil 2 7018207273 7417854267285760 49 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 187448723 197195948620800 61 NB :=
  (chkN_sound [] sk_nil 2 187448723 197195948620800 61 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 11059474657 11637847567770880 61 NB :=
  (chkN_sound [] sk_nil 2 11059474657 11637847567770880 61 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 11821977937 12433204560541440 63 NB :=
  (chkN_sound [] sk_nil 2 11821977937 12433204560541440 63 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 212865499 223488741770240 69 NB :=
  (chkN_sound [] sk_nil 2 212865499 223488741770240 69 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 16015745977 16804381421635840 73 NB :=
  (chkN_sound [] sk_nil 2 16015745977 16804381421635840 73 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 231928081 243208336632320 75 NB :=
  (chkN_sound [] sk_nil 2 231928081 243208336632320 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near160 : Good 3 3177097 3286599143680 33 NB :=
  (good_split (chkN_sound [(2, 117552589, 124890767459840, 39), (2, 149323559, 157756758896640, 49), (2, 7018207273, 7417854267285760, 49), (2, 187448723, 197195948620800, 61), (2, 11059474657, 11637847567770880, 61), (2, 11821977937, 12433204560541440, 63), (2, 212865499, 223488741770240, 69), (2, 16015745977, 16804381421635840, 73), (2, 231928081, 243208336632320, 75)] (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 sk_nil))))))))) 3 3177097 3286599143680 33 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3177097 3286599143680 77 NB (by decide +kernel) rfl (by decide)))

private theorem near161 : Good 2 254065273 265392880852160 69 NB :=
  (chkN_sound [] sk_nil 2 254065273 265392880852160 69 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 20207669251 21087025518297360 75 NB :=
  (chkN_sound [] sk_nil 2 20207669251 21087025518297360 75 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 299569501 312226918649600 81 NB :=
  (chkN_sound [] sk_nil 2 299569501 312226918649600 81 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 26123218891 27214478796795760 85 NB :=
  (chkN_sound [] sk_nil 2 26123218891 27214478796795760 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near165 : Good 3 3792019 3902836483120 39 NB :=
  (good_split (chkN_sound [(2, 254065273, 265392880852160, 69), (2, 20207669251, 21087025518297360, 75), (2, 299569501, 312226918649600, 81), (2, 26123218891, 27214478796795760, 85)] (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 sk_nil)))) 3 3792019 3902836483120 39 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3792019 3902836483120 85 NB (by decide +kernel) rfl (by decide)))

private theorem near166 : Good 3 172280647 176962822642520 43 NB :=
  (chkN_sound [] sk_nil 3 172280647 176962822642520 43 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 3 189498463 194422880593320 45 NB :=
  (chkN_sound [] sk_nil 3 189498463 194422880593320 45 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 3 4816889 4929898715520 49 NB :=
  (chkN_sound [] sk_nil 3 4816889 4929898715520 49 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 3 226393783 231807945852680 49 NB :=
  (chkN_sound [] sk_nil 3 226393783 231807945852680 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near170 : Good 4 102487 102706223240 17 NB :=
  (good_split (chkN_sound [(3, 1947253, 2054124464800, 21), (3, 36997807, 39131071054440, 21), (3, 2357201, 2464949357760, 25), (3, 2972123, 3081186697200, 31), (3, 86191567, 89457120442040, 31), (3, 3177097, 3286599143680, 33), (3, 3792019, 3902836483120, 39), (3, 172280647, 176962822642520, 43), (3, 189498463, 194422880593320, 45), (3, 4816889, 4929898715520, 49), (3, 226393783, 231807945852680, 49)] (sk_cons near133 (sk_cons near134 (sk_cons near139 (sk_cons near148 (sk_cons near150 (sk_cons near160 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 sk_nil))))))))))) 4 102487 102706223240 17 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 102487 102706223240 49 NB (by decide +kernel) rfl (by decide)))

private theorem near171 : Good 2 46491075323 48914756267456256 165 NB :=
  (chkN_sound [] sk_nil 2 46491075323 48914756267456256 165 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 3 285221321 298260708947904 25 NB :=
  (chkN_sound [(2, 46491075323, 48914756267456256, 165)] (sk_cons near171 sk_nil) 3 285221321 298260708947904 25 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 3 359626883 372825886184880 31 NB :=
  (chkN_sound [] sk_nil 3 359626883 372825886184880 31 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 3 384428737 397680945263872 33 NB :=
  (chkN_sound [] sk_nil 3 384428737 397680945263872 33 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 4 12400927 12427529539496 17 NB :=
  (chkN_sound [(3, 285221321, 298260708947904, 25), (3, 359626883, 372825886184880, 31), (3, 384428737, 397680945263872, 33)] (sk_cons near172 (sk_cons near173 (sk_cons near174 sk_nil))) 4 12400927 12427529539496 17 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 4 136410197 136702831311744 17 NB :=
  (chkN_sound [] sk_nil 4 136410197 136702831311744 17 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 4 16505633837 16541042665248480 17 NB :=
  (chkN_sound [] sk_nil 4 16505633837 16541042665248480 17 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 3358191529 3559386872605440 153 NB :=
  (chkN_sound [] sk_nil 2 3358191529 3559386872605440 153 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 3625067677 3840391099390080 165 NB :=
  (chkN_sound [] sk_nil 2 3625067677 3840391099390080 165 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 6026953009 6369429140451840 273 NB :=
  (chkN_sound [] sk_nil 2 6026953009 6369429140451840 273 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 3 22239679 23417018898720 33 NB :=
  (good_split (chkN_sound [(2, 3358191529, 3559386872605440, 153), (2, 3625067677, 3840391099390080, 165)] (sk_cons near178 (sk_cons near179 sk_nil)) 3 22239679 23417018898720 33 183 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6026953009, 6369429140451840, 273)] (sk_cons near180 sk_nil) 3 22239679 23417018898720 183 279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22239679 23417018898720 279 NB (by decide +kernel) rfl (by decide))))

private theorem near182 : Good 2 2096986507 2224616795378400 81 NB :=
  (chkN_sound [] sk_nil 2 2096986507 2224616795378400 81 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 3 26544133 27807709942230 39 NB :=
  (chkN_sound [(2, 2096986507, 2224616795378400, 81)] (sk_cons near182 sk_nil) 3 26544133 27807709942230 39 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 3 48066403 49761165159780 69 NB :=
  (chkN_sound [] sk_nil 3 48066403 49761165159780 69 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 3 52370857 54151856203290 75 NB :=
  (chkN_sound [] sk_nil 3 52370857 54151856203290 75 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 4 717409 731781840585 17 NB :=
  (chkN_sound [(3, 22239679, 23417018898720, 33), (3, 26544133, 27807709942230, 39), (3, 48066403, 49761165159780, 69), (3, 52370857, 54151856203290, 75)] (sk_cons near181 (sk_cons near183 (sk_cons near184 (sk_cons near185 sk_nil)))) 4 717409 731781840585 17 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 4 86806489 88546147968909 17 NB :=
  (chkN_sound [] sk_nil 4 86806489 88546147968909 17 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 326828579 346608153715200 105 NB :=
  (chkN_sound [] sk_nil 2 326828579 346608153715200 105 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 498175601 526577771990400 159 NB :=
  (chkN_sound [] sk_nil 2 498175601 526577771990400 159 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 517214159 546574396243200 165 NB :=
  (chkN_sound [] sk_nil 2 517214159 546574396243200 165 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 612406949 646557517507200 195 NB :=
  (chkN_sound [] sk_nil 2 612406949 646557517507200 195 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 669522623 706547390265600 213 NB :=
  (chkN_sound [] sk_nil 2 669522623 706547390265600 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near193 : Good 3 3173093 3332770708800 31 NB :=
  (good_split (chkN_sound [(2, 326828579, 346608153715200, 105), (2, 498175601, 526577771990400, 159), (2, 517214159, 546574396243200, 165), (2, 612406949, 646557517507200, 195), (2, 669522623, 706547390265600, 213)] (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 sk_nil))))) 3 3173093 3332770708800 31 213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3173093 3332770708800 213 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near194 : Good 2 7836521 8326187212800 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 7836521 8326187212800 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7836521 8326187212800 1789 3149 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7836521 8326187212800 3149 4095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7836521 8326187212800 4095 5083 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7836521 8326187212800 5083 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near195 : Good 2 589610483 626055812044800 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 589610483 626055812044800 73 1421 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 589610483 626055812044800 1421 NB (by decide +kernel) rfl (by decide)))

private theorem near196 : Good 2 8538299 9060850790400 75 NB :=
  (chkN_sound [] sk_nil 2 8538299 9060850790400 75 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 9240077 9795514368000 81 NB :=
  (chkN_sound [] sk_nil 2 9240077 9795514368000 81 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 926463923 980898320025600 91 NB :=
  (chkN_sound [] sk_nil 2 926463923 980898320025600 91 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 12047189 12734168678400 105 NB :=
  (chkN_sound [] sk_nil 2 12047189 12734168678400 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near200 : Good 3 116963 122443929600 33 NB :=
  (good_split (chkN_sound [(2, 7836521, 8326187212800, 69), (2, 589610483, 626055812044800, 73), (2, 8538299, 9060850790400, 75), (2, 9240077, 9795514368000, 81), (2, 926463923, 980898320025600, 91), (2, 12047189, 12734168678400, 105)] (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 sk_nil)))))) 3 116963 122443929600 33 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 116963 122443929600 109 NB (by decide +kernel) rfl (by decide)))

private theorem near201 : Good 2 16972617893 17904241161830400 153 NB :=
  (chkN_sound [] sk_nil 2 16972617893 17904241161830400 153 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 17647026551 18610987523481600 159 NB :=
  (chkN_sound [] sk_nil 2 17647026551 18610987523481600 159 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 18321435209 19317733885132800 165 NB :=
  (chkN_sound [] sk_nil 2 18321435209 19317733885132800 165 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 21693478499 22851465693388800 195 NB :=
  (chkN_sound [] sk_nil 2 21693478499 22851465693388800 195 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 22367887157 23558212055040000 201 NB :=
  (chkN_sound [] sk_nil 2 22367887157 23558212055040000 201 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 3 112401443 117791060275200 33 NB :=
  (chkN_sound [(2, 16972617893, 17904241161830400, 153), (2, 17647026551, 18610987523481600, 159), (2, 18321435209, 19317733885132800, 165), (2, 21693478499, 22851465693388800, 195), (2, 22367887157, 23558212055040000, 201)] (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 sk_nil))))) 3 112401443 117791060275200 33 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 31686774581 33553585527129600 63 NB :=
  (chkN_sound [] sk_nil 2 31686774581 33553585527129600 63 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 9353267 9887347315200 69 NB :=
  (chkN_sound [] sk_nil 2 9353267 9887347315200 69 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 41986815563 44394189445248000 69 NB :=
  (chkN_sound [] sk_nil 2 41986815563 44394189445248000 69 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 703728641 743441276803200 73 NB :=
  (chkN_sound [] sk_nil 2 703728641 743441276803200 73 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 11028479 11632173312000 81 NB :=
  (chkN_sound [] sk_nil 2 11028479 11632173312000 81 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 68828737439 72608025813504000 81 NB :=
  (chkN_sound [] sk_nil 2 68828737439 72608025813504000 81 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 961711289 1013889306307200 85 NB :=
  (chkN_sound [] sk_nil 2 961711289 1013889306307200 85 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 1105779521 1164816755030400 91 NB :=
  (chkN_sound [] sk_nil 2 1105779521 1164816755030400 91 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 1424069801 1498078520419200 103 NB :=
  (chkN_sound [] sk_nil 2 1424069801 1498078520419200 103 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 14378903 15121825305600 105 NB :=
  (chkN_sound [] sk_nil 2 14378903 15121825305600 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near217 : Good 3 139601 145402166400 39 NB :=
  (good_split (chkN_sound [(2, 31686774581, 33553585527129600, 63), (2, 9353267, 9887347315200, 69), (2, 41986815563, 44394189445248000, 69), (2, 703728641, 743441276803200, 73), (2, 11028479, 11632173312000, 81), (2, 68828737439, 72608025813504000, 81), (2, 961711289, 1013889306307200, 85), (2, 1105779521, 1164816755030400, 91), (2, 1424069801, 1498078520419200, 103), (2, 14378903, 15121825305600, 105)] (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 sk_nil)))))))))) 3 139601 145402166400 39 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 139601 145402166400 105 NB (by decide +kernel) rfl (by decide)))

private theorem near218 : Good 3 191113769 199200967968000 39 NB :=
  (chkN_sound [] sk_nil 3 191113769 199200967968000 39 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 462996149 487870184745600 75 NB :=
  (chkN_sound [] sk_nil 2 462996149 487870184745600 75 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 501050627 527427226752000 81 NB :=
  (chkN_sound [] sk_nil 2 501050627 527427226752000 81 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 43692883157 45971875651771200 85 NB :=
  (chkN_sound [] sk_nil 2 43692883157 45971875651771200 85 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 50238253373 52815243918878400 91 NB :=
  (chkN_sound [] sk_nil 2 50238253373 52815243918878400 91 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 64698955013 67926033965323200 103 NB :=
  (chkN_sound [] sk_nil 2 64698955013 67926033965323200 103 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 653268539 685655394777600 105 NB :=
  (chkN_sound [] sk_nil 2 653268539 685655394777600 105 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 805486451 843883562803200 129 NB :=
  (chkN_sound [] sk_nil 2 805486451 843883562803200 129 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 3 6342413 6592840334400 43 NB :=
  (chkN_sound [(2, 462996149, 487870184745600, 75), (2, 501050627, 527427226752000, 81), (2, 43692883157, 45971875651771200, 85), (2, 50238253373, 52815243918878400, 91), (2, 64698955013, 67926033965323200, 103), (2, 653268539, 685655394777600, 105), (2, 805486451, 843883562803200, 129)] (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 sk_nil))))))) 3 6342413 6592840334400 43 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 3 8334557 8636123409600 49 NB :=
  (chkN_sound [] sk_nil 3 8334557 8636123409600 49 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 3 230153 237235113600 63 NB :=
  (chkN_sound [] sk_nil 3 230153 237235113600 63 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 3 1134778799 1168268143296000 69 NB :=
  (chkN_sound [] sk_nil 3 1134778799 1168268143296000 69 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 3 19019693 19564244126400 73 NB :=
  (chkN_sound [] sk_nil 3 19019693 19564244126400 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near231 : Good 4 3773 3826372800 17 NB :=
  (good_split (chkN_sound [(3, 3173093, 3332770708800, 31), (3, 116963, 122443929600, 33), (3, 112401443, 117791060275200, 33), (3, 139601, 145402166400, 39), (3, 191113769, 199200967968000, 39), (3, 6342413, 6592840334400, 43), (3, 8334557, 8636123409600, 49), (3, 230153, 237235113600, 63), (3, 1134778799, 1168268143296000, 69), (3, 19019693, 19564244126400, 73)] (sk_cons near193 (sk_cons near200 (sk_cons near206 (sk_cons near217 (sk_cons near218 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 sk_nil)))))))))) 4 3773 3826372800 17 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3773 3826372800 73 NB (by decide +kernel) rfl (by decide)))

private theorem near232 : Good 2 2306861249 2449858143436800 165 NB :=
  (chkN_sound [] sk_nil 2 2306861249 2449858143436800 165 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 2731436939 2898002925772800 195 NB :=
  (chkN_sound [] sk_nil 2 2731436939 2898002925772800 195 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 2816352077 2987631882240000 201 NB :=
  (chkN_sound [] sk_nil 2 2816352077 2987631882240000 201 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 2986182353 3166889795174400 213 NB :=
  (chkN_sound [] sk_nil 2 2986182353 3166889795174400 213 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 3920248871 4152808316313600 279 NB :=
  (chkN_sound [] sk_nil 2 3920248871 4152808316313600 279 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 4005164009 4242437272780800 285 NB :=
  (chkN_sound [] sk_nil 2 4005164009 4242437272780800 285 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 4090079147 4332066229248000 291 NB :=
  (chkN_sound [] sk_nil 2 4090079147 4332066229248000 291 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 4429739699 4690582055116800 315 NB :=
  (chkN_sound [] sk_nil 2 4429739699 4690582055116800 315 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 4684485113 4959468924518400 333 NB :=
  (chkN_sound [] sk_nil 2 4684485113 4959468924518400 333 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 4769400251 5049097880985600 339 NB :=
  (chkN_sound [] sk_nil 2 4769400251 5049097880985600 339 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 5109060803 5407613706854400 363 NB :=
  (chkN_sound [] sk_nil 2 5109060803 5407613706854400 363 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 5193975941 5497242663321600 369 NB :=
  (chkN_sound [] sk_nil 2 5193975941 5497242663321600 369 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near244 : Good 3 14152523 14938159411200 33 NB :=
  (good_split (chkN_sound [(2, 2306861249, 2449858143436800, 165), (2, 2731436939, 2898002925772800, 195), (2, 2816352077, 2987631882240000, 201)] (sk_cons near232 (sk_cons near233 (sk_cons near234 sk_nil))) 3 14152523 14938159411200 33 205 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2986182353, 3166889795174400, 213), (2, 3920248871, 4152808316313600, 279), (2, 4005164009, 4242437272780800, 285), (2, 4090079147, 4332066229248000, 291), (2, 4429739699, 4690582055116800, 315), (2, 4684485113, 4959468924518400, 333), (2, 4769400251, 5049097880985600, 339), (2, 5109060803, 5407613706854400, 363), (2, 5193975941, 5497242663321600, 369)] (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 sk_nil))))))))) 3 14152523 14938159411200 205 393 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14152523 14938159411200 393 NB (by decide +kernel) rfl (by decide))))

private theorem near245 : Good 2 1739847263 1844862687283200 105 NB :=
  (chkN_sound [] sk_nil 2 1739847263 1844862687283200 105 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 3260102153 3441378474355200 195 NB :=
  (chkN_sound [] sk_nil 2 3260102153 3441378474355200 195 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 3361452479 3547812860160000 201 NB :=
  (chkN_sound [] sk_nil 2 3361452479 3547812860160000 201 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 3564153131 3760681631769600 213 NB :=
  (chkN_sound [] sk_nil 2 3564153131 3760681631769600 213 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 3868204109 4079984789184000 231 NB :=
  (chkN_sound [] sk_nil 2 3868204109 4079984789184000 231 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near250 : Good 3 16891721 17739064300800 39 NB :=
  (good_split (chkN_sound [(2, 1739847263, 1844862687283200, 105), (2, 3260102153, 3441378474355200, 195), (2, 3361452479, 3547812860160000, 201), (2, 3564153131, 3760681631769600, 213), (2, 3868204109, 4079984789184000, 231)] (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 sk_nil))))) 3 16891721 17739064300800 39 231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 16891721 17739064300800 231 NB (by decide +kernel) rfl (by decide)))

private theorem near251 : Good 3 2301382853 2386837783420800 73 NB :=
  (chkN_sound [] sk_nil 3 2301382853 2386837783420800 73 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 3 33326909 34544493638400 75 NB :=
  (chkN_sound [] sk_nil 3 33326909 34544493638400 75 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 3 36066107 37345398528000 81 NB :=
  (chkN_sound [] sk_nil 3 36066107 37345398528000 81 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 4 456533 466817481600 17 NB :=
  (chkN_sound [(3, 14152523, 14938159411200, 33), (3, 16891721, 17739064300800, 39), (3, 2301382853, 2386837783420800, 73), (3, 33326909, 34544493638400, 75), (3, 36066107, 37345398528000, 81)] (sk_cons near244 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 sk_nil))))) 4 456533 466817481600 17 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 3 155677753 164329957184000 33 NB :=
  (chkN_sound [] sk_nil 3 155677753 164329957184000 33 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 30286855753 32003259161584000 165 NB :=
  (chkN_sound [] sk_nil 2 30286855753 32003259161584000 165 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 32144945063 33954677403144000 175 NB :=
  (chkN_sound [] sk_nil 2 32144945063 33954677403144000 175 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 35489505821 37467230237952000 193 NB :=
  (chkN_sound [] sk_nil 2 35489505821 37467230237952000 193 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 35861123683 37857513886264000 195 NB :=
  (chkN_sound [] sk_nil 2 35861123683 37857513886264000 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near260 : Good 3 185808931 195141824156000 39 NB :=
  (good_split (chkN_sound [(2, 30286855753, 32003259161584000, 165), (2, 32144945063, 33954677403144000, 175), (2, 35489505821, 37467230237952000, 193), (2, 35861123683, 37857513886264000, 195)] (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 sk_nil)))) 3 185808931 195141824156000 39 211 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 185808931 195141824156000 211 NB (by decide +kernel) rfl (by decide)))

private theorem near261 : Good 2 35640161711 37467230237952000 153 NB :=
  (chkN_sound [] sk_nil 2 35640161711 37467230237952000 153 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 37056327077 38946199852608000 159 NB :=
  (chkN_sound [] sk_nil 2 37056327077 38946199852608000 159 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 38472492443 40425169467264000 165 NB :=
  (chkN_sound [] sk_nil 2 38472492443 40425169467264000 165 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 3 236027561 246494935776000 49 NB :=
  (chkN_sound [(2, 35640161711, 37467230237952000, 153), (2, 37056327077, 38946199852608000, 159), (2, 38472492443, 40425169467264000, 165)] (sk_cons near261 (sk_cons near262 (sk_cons near263 sk_nil))) 3 236027561 246494935776000 49 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 3 296289917 308118669720000 61 NB :=
  (chkN_sound [] sk_nil 3 296289917 308118669720000 61 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 3 306333643 318389292044000 63 NB :=
  (chkN_sound [] sk_nil 3 306333643 318389292044000 63 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 4 5021863 5135311162000 17 NB :=
  (chkN_sound [(3, 155677753, 164329957184000, 33), (3, 185808931, 195141824156000, 39), (3, 236027561, 246494935776000, 49), (3, 296289917, 308118669720000, 61), (3, 306333643, 318389292044000, 63)] (sk_cons near255 (sk_cons near260 (sk_cons near264 (sk_cons near265 (sk_cons near266 sk_nil))))) 4 5021863 5135311162000 17 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 4 607645423 621376476974800 17 NB :=
  (chkN_sound [] sk_nil 4 607645423 621376476974800 17 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 4 6684099653 6835141565587200 17 NB :=
  (chkN_sound [] sk_nil 4 6684099653 6835141565587200 17 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 2287800053 2427123596390688 105 NB :=
  (chkN_sound [] sk_nil 2 2287800053 2427123596390688 105 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 3620499113 3827387209693008 165 NB :=
  (chkN_sound [] sk_nil 2 3620499113 3827387209693008 165 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 4286848643 4527519016344168 195 NB :=
  (chkN_sound [] sk_nil 2 4286848643 4527519016344168 195 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 4420118549 4667545377674400 201 NB :=
  (chkN_sound [] sk_nil 2 4420118549 4667545377674400 201 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 4686658361 4947598100334864 213 NB :=
  (chkN_sound [] sk_nil 2 4686658361 4947598100334864 213 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 3 22211651 23337726888372 31 NB :=
  (chkN_sound [(2, 2287800053, 2427123596390688, 105), (2, 3620499113, 3827387209693008, 165), (2, 4286848643, 4527519016344168, 195), (2, 4420118549, 4667545377674400, 201), (2, 4686658361, 4947598100334864, 213)] (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 sk_nil))))) 3 22211651 23337726888372 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near276 : Good 2 54855647 58304125957632 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 54855647 58304125957632 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 58304125957632 1789 3509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 58304125957632 3509 5229 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 54855647 58304125957632 5229 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near277 : Good 2 59768093 63448607659776 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 59768093 63448607659776 75 1339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 59768093 63448607659776 1339 NB (by decide +kernel) rfl (by decide)))

private theorem near278 : Good 2 64680539 68593089361920 81 NB :=
  (chkN_sound [] sk_nil 2 64680539 68593089361920 81 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 6485247461 6868740485979264 91 NB :=
  (chkN_sound [] sk_nil 2 6485247461 6868740485979264 91 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 8351976941 8833932496198272 103 NB :=
  (chkN_sound [] sk_nil 2 8351976941 8833932496198272 103 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 84330323 89171016170496 105 NB :=
  (chkN_sound [] sk_nil 2 84330323 89171016170496 105 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 103980107 109748942979072 129 NB :=
  (chkN_sound [] sk_nil 2 103980107 109748942979072 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near283 : Good 3 818741 857413617024 33 NB :=
  (good_split (chkN_sound [(2, 54855647, 58304125957632, 69), (2, 59768093, 63448607659776, 75), (2, 64680539, 68593089361920, 81), (2, 6485247461, 6868740485979264, 91), (2, 8351976941, 8833932496198272, 103), (2, 84330323, 89171016170496, 105), (2, 103980107, 109748942979072, 129)] (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 sk_nil))))))) 3 818741 857413617024 33 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 818741 857413617024 129 NB (by decide +kernel) rfl (by decide)))

private theorem near284 : Good 2 3401657567 3605370671234856 61 NB :=
  (chkN_sound [] sk_nil 2 3401657567 3605370671234856 61 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 4926100487 5205947540814408 73 NB :=
  (chkN_sound [] sk_nil 2 4926100487 5205947540814408 73 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 77199353 81454293617280 81 NB :=
  (chkN_sound [] sk_nil 2 77199353 81454293617280 81 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 7740456647 8156629327100376 91 NB :=
  (chkN_sound [] sk_nil 2 7740456647 8156629327100376 91 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 9968488607 10490294839235448 103 NB :=
  (chkN_sound [] sk_nil 2 9968488607 10490294839235448 103 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 100652321 105890581702464 105 NB :=
  (chkN_sound [] sk_nil 2 100652321 105890581702464 105 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 12477956183 13117195808392728 115 NB :=
  (chkN_sound [] sk_nil 2 12477956183 13117195808392728 115 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 124105289 130326869787648 129 NB :=
  (chkN_sound [] sk_nil 2 124105289 130326869787648 129 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 16769849327 17607363744045288 133 NB :=
  (chkN_sound [] sk_nil 2 16769849327 17607363744045288 133 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 3 977207 1018178670216 39 NB :=
  (chkN_sound [(2, 3401657567, 3605370671234856, 61), (2, 4926100487, 5205947540814408, 73), (2, 77199353, 81454293617280, 81), (2, 7740456647, 8156629327100376, 91), (2, 9968488607, 10490294839235448, 103), (2, 100652321, 105890581702464, 105), (2, 12477956183, 13117195808392728, 115), (2, 124105289, 130326869787648, 129), (2, 16769849327, 17607363744045288, 133)] (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 sk_nil))))))))) 3 977207 1018178670216 39 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 3 44396891 46166364441636 43 NB :=
  (chkN_sound [] sk_nil 3 44396891 46166364441636 43 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 3 91936691 94878175558812 61 NB :=
  (chkN_sound [] sk_nil 3 91936691 94878175558812 61 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 3 1611071 1661238882984 63 NB :=
  (chkN_sound [] sk_nil 3 1611071 1661238882984 63 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 3 133137851 136998619495116 73 NB :=
  (chkN_sound [] sk_nil 3 133137851 136998619495116 73 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 3 1928003 1982768989368 75 NB :=
  (chkN_sound [] sk_nil 3 1928003 1982768989368 75 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 3 2086469 2143534042560 81 NB :=
  (chkN_sound [] sk_nil 3 2086469 2143534042560 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near300 : Good 4 26411 26794175532 17 NB :=
  (good_split (chkN_sound [(3, 22211651, 23337726888372, 31), (3, 818741, 857413617024, 33), (3, 977207, 1018178670216, 39), (3, 44396891, 46166364441636, 43), (3, 91936691, 94878175558812, 61), (3, 1611071, 1661238882984, 63), (3, 133137851, 136998619495116, 73), (3, 1928003, 1982768989368, 75), (3, 2086469, 2143534042560, 81)] (sk_cons near275 (sk_cons near283 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 sk_nil))))))))) 4 26411 26794175532 17 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 26411 26794175532 81 NB (by decide +kernel) rfl (by decide)))

private theorem near301 : Good 3 99067661 104604461276928 33 NB :=
  (chkN_sound [] sk_nil 3 99067661 104604461276928 33 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 23530167353 24843559553270400 201 NB :=
  (chkN_sound [] sk_nil 2 23530167353 24843559553270400 201 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 24949071917 26334173126466624 213 NB :=
  (chkN_sound [] sk_nil 2 24949071917 26334173126466624 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near304 : Good 3 118242047 124217797766352 39 NB :=
  (good_split (chkN_sound [(2, 23530167353, 24843559553270400, 201), (2, 24949071917, 26334173126466624, 213)] (sk_cons near302 (sk_cons near303 sk_nil)) 3 118242047 124217797766352 39 225 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 118242047 124217797766352 225 NB (by decide +kernel) rfl (by decide)))

private theorem near305 : Good 4 3195731 3268889414904 17 NB :=
  (chkN_sound [(3, 99067661, 104604461276928, 33), (3, 118242047, 124217797766352, 39)] (sk_cons near301 (sk_cons near304 sk_nil)) 4 3195731 3268889414904 17 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 4 35153041 35960016411905 17 NB :=
  (chkN_sound [] sk_nil 4 35153041 35960016411905 17 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 4 4253517961 4351188780016037 17 NB :=
  (chkN_sound [] sk_nil 4 4253517961 4351188780016037 17 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 4 246071287 251732953161240 17 NB :=
  (chkN_sound [] sk_nil 4 246071287 251732953161240 17 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 3169346411 3361257289021440 81 NB :=
  (chkN_sound [] sk_nil 2 3169346411 3361257289021440 81 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 6057864659 6386388849140736 153 NB :=
  (chkN_sound [] sk_nil 2 6057864659 6386388849140736 153 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 6298574513 6638483145817344 159 NB :=
  (chkN_sound [] sk_nil 2 6298574513 6638483145817344 159 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 6539284367 6890577442493952 165 NB :=
  (chkN_sound [] sk_nil 2 6539284367 6890577442493952 165 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 3 40118309 42015716112768 33 NB :=
  (chkN_sound [(2, 3169346411, 3361257289021440, 81), (2, 6057864659, 6386388849140736, 153), (2, 6298574513, 6638483145817344, 159), (2, 6539284367, 6890577442493952, 165)] (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 sk_nil)))) 3 40118309 42015716112768 33 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 4931963729 5188940939926848 105 NB :=
  (chkN_sound [] sk_nil 2 4931963729 5188940939926848 105 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 3 47883143 49893662883912 39 NB :=
  (chkN_sound [(2, 4931963729, 5188940939926848, 105)] (sk_cons near314 sk_nil) 3 47883143 49893662883912 39 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 4 1294139 1312991128524 17 NB :=
  (chkN_sound [(3, 40118309, 42015716112768, 33), (3, 47883143, 49893662883912, 39)] (sk_cons near313 (sk_cons near315 sk_nil)) 4 1294139 1312991128524 17 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 4 156590819 160184917679928 17 NB :=
  (chkN_sound [] sk_nil 4 156590819 160184917679928 17 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 4 1722499009 1762143510406585 17 NB :=
  (chkN_sound [] sk_nil 4 1722499009 1762143510406585 17 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 3 280828163 294110318899200 33 NB :=
  (chkN_sound [] sk_nil 3 280828163 294110318899200 33 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 3 335182001 349256003692800 39 NB :=
  (chkN_sound [] sk_nil 3 335182001 349256003692800 39 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 4 9058973 9190947465600 17 NB :=
  (chkN_sound [(3, 280828163, 294110318899200, 33), (3, 335182001, 349256003692800, 39)] (sk_cons near319 (sk_cons near320 sk_nil)) 4 9058973 9190947465600 17 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 4 1096135733 1121295590803200 17 NB :=
  (chkN_sound [] sk_nil 4 1096135733 1121295590803200 17 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 4 12057493063 12335017411124000 17 NB :=
  (chkN_sound [] sk_nil 4 12057493063 12335017411124000 17 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 4 3107227739 3152495525958924 17 NB :=
  (chkN_sound [] sk_nil 4 3107227739 3152495525958924 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near325 : Good 2 10080609 10713236100096 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 10080609 10713236100096 153 1873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10080609 10713236100096 1873 3593 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10080609 10713236100096 3593 5313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10080609 10713236100096 5313 7033 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10080609 10713236100096 7033 8643 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10080609 10713236100096 8643 9639 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10080609 10713236100096 9639 10603 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10080609 10713236100096 10603 11591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10080609 10713236100096 11591 12579 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10080609 10713236100096 12579 13545 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10080609 10713236100096 13545 NB (by decide +kernel) rfl (by decide))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near326 : Good 2 10481163 11136126998784 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 10481163 11136126998784 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10481163 11136126998784 1879 3203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10481163 11136126998784 3203 4155 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10481163 11136126998784 4155 5121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10481163 11136126998784 5121 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near327 : Good 2 10881717 11559017897472 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 10881717 11559017897472 165 1785 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 10881717 11559017897472 1785 2773 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10881717 11559017897472 2773 NB (by decide +kernel) rfl (by decide))))

private theorem near328 : Good 2 1998030111 2121714120534144 175 NB :=
  (chkN_sound [] sk_nil 2 1998030111 2121714120534144 175 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 12884487 13673472390912 195 NB :=
  (chkN_sound [] sk_nil 2 12884487 13673472390912 195 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 2590850031 2749284214187136 199 NB :=
  (chkN_sound [] sk_nil 2 2590850031 2749284214187136 199 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 13285041 14096363289600 201 NB :=
  (chkN_sound [] sk_nil 2 13285041 14096363289600 201 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 14086149 14942145086976 213 NB :=
  (chkN_sound [] sk_nil 2 14086149 14942145086976 213 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 3440024511 3647927373899136 229 NB :=
  (chkN_sound [] sk_nil 2 3440024511 3647927373899136 229 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 15287811 16210817783040 231 NB :=
  (chkN_sound [] sk_nil 2 15287811 16210817783040 231 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 4409365191 4673437803217536 259 NB :=
  (chkN_sound [] sk_nil 2 4409365191 4673437803217536 259 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 4830747999 5119164810434688 271 NB :=
  (chkN_sound [] sk_nil 2 4830747999 5119164810434688 271 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 18492243 19593944972544 279 NB :=
  (chkN_sound [] sk_nil 2 18492243 19593944972544 279 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 5271357399 5585190580788864 283 NB :=
  (chkN_sound [] sk_nil 2 5271357399 5585190580788864 283 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 18892797 20016835871232 285 NB :=
  (chkN_sound [] sk_nil 2 18892797 20016835871232 285 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 19293351 20439726769920 291 NB :=
  (chkN_sound [] sk_nil 2 19293351 20439726769920 291 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 5731193391 6071515114280064 295 NB :=
  (chkN_sound [] sk_nil 2 5731193391 6071515114280064 295 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 6456997239 6839062095398784 313 NB :=
  (chkN_sound [] sk_nil 2 6456997239 6839062095398784 313 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 20895567 22131290364672 315 NB :=
  (chkN_sound [] sk_nil 2 20895567 22131290364672 315 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 6964899711 7376133536732544 325 NB :=
  (chkN_sound [] sk_nil 2 6964899711 7376133536732544 325 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 25301661 26783090250240 381 NB :=
  (chkN_sound [] sk_nil 2 25301661 26783090250240 381 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near346 : Good 3 66759 70481816448 19 NB :=
  (good_split (chkN_sound [(2, 10080609, 10713236100096, 153), (2, 10481163, 11136126998784, 159), (2, 10881717, 11559017897472, 165), (2, 1998030111, 2121714120534144, 175), (2, 12884487, 13673472390912, 195), (2, 2590850031, 2749284214187136, 199), (2, 13285041, 14096363289600, 201), (2, 14086149, 14942145086976, 213), (2, 3440024511, 3647927373899136, 229), (2, 15287811, 16210817783040, 231)] (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 sk_nil)))))))))) 3 66759 70481816448 19 231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4409365191, 4673437803217536, 259), (2, 4830747999, 5119164810434688, 271), (2, 18492243, 19593944972544, 279), (2, 5271357399, 5585190580788864, 283), (2, 18892797, 20016835871232, 285), (2, 19293351, 20439726769920, 291), (2, 5731193391, 6071515114280064, 295), (2, 6456997239, 6839062095398784, 313), (2, 20895567, 22131290364672, 315), (2, 6964899711, 7376133536732544, 325)] (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 sk_nil)))))))))) 3 66759 70481816448 231 325 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 25301661, 26783090250240, 381)] (sk_cons near345 sk_nil) 3 66759 70481816448 325 397 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 66759 70481816448 397 NB (by decide +kernel) rfl (by decide)))))

private theorem near347 : Good 2 3723616743 3952435222937856 195 NB :=
  (chkN_sound [] sk_nil 2 3723616743 3952435222937856 195 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 3839376849 4074675487564800 201 NB :=
  (chkN_sound [] sk_nil 2 3839376849 4074675487564800 201 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 4070897061 4319156016818688 213 NB :=
  (chkN_sound [] sk_nil 2 4070897061 4319156016818688 213 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 4418177379 4685876810699520 231 NB :=
  (chkN_sound [] sk_nil 2 4418177379 4685876810699520 231 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 5344258227 5663798927715072 279 NB :=
  (chkN_sound [] sk_nil 2 5344258227 5663798927715072 279 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 5460018333 5786039192342016 285 NB :=
  (chkN_sound [] sk_nil 2 5460018333 5786039192342016 285 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 5575778439 5908279456968960 291 NB :=
  (chkN_sound [] sk_nil 2 5575778439 5908279456968960 291 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 6038818863 6397240515476736 315 NB :=
  (chkN_sound [] sk_nil 2 6038818863 6397240515476736 315 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 6386099181 6763961309357568 333 NB :=
  (chkN_sound [] sk_nil 2 6386099181 6763961309357568 333 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 6501859287 6886201573984512 339 NB :=
  (chkN_sound [] sk_nil 2 6501859287 6886201573984512 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near357 : Good 3 19293351 20373377437824 19 NB :=
  (good_split (chkN_sound [(2, 3723616743, 3952435222937856, 195), (2, 3839376849, 4074675487564800, 201), (2, 4070897061, 4319156016818688, 213), (2, 4418177379, 4685876810699520, 231), (2, 5344258227, 5663798927715072, 279), (2, 5460018333, 5786039192342016, 285), (2, 5575778439, 5908279456968960, 291), (2, 6038818863, 6397240515476736, 315), (2, 6386099181, 6763961309357568, 333), (2, 6501859287, 6886201573984512, 339)] (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 sk_nil)))))))))) 3 19293351 20373377437824 19 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 19293351 20373377437824 339 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near358 : Good 2 294063 312232151040 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 294063 312232151040 69 1321 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 294063 312232151040 1321 NB (by decide +kernel) rfl (by decide)))

private theorem near359 : Good 2 1320048807 1401922358169600 69 NB :=
  (chkN_sound [] sk_nil 2 1320048807 1401922358169600 69 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 22124949 23477102768640 73 NB :=
  (chkN_sound [] sk_nil 2 22124949 23477102768640 73 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 320397 339782046720 75 NB :=
  (chkN_sound [] sk_nil 2 320397 339782046720 75 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 1707395613 1811038309017600 75 NB :=
  (chkN_sound [] sk_nil 2 1707395613 1811038309017600 75 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 346731 367331942400 81 NB :=
  (chkN_sound [] sk_nil 2 346731 367331942400 81 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 44772189 47307762531840 103 NB :=
  (chkN_sound [] sk_nil 2 44772189 47307762531840 103 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 452067 477531525120 105 NB :=
  (chkN_sound [] sk_nil 2 452067 477531525120 105 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 4795978803 5066609481523200 105 NB :=
  (chkN_sound [] sk_nil 2 4795978803 5066609481523200 105 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 56043141 59154217674240 115 NB :=
  (chkN_sound [] sk_nil 2 56043141 59154217674240 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near368 : Good 3 4389 4591649280 21 NB :=
  (good_split (chkN_sound [(2, 294063, 312232151040, 69), (2, 1320048807, 1401922358169600, 69), (2, 22124949, 23477102768640, 73), (2, 320397, 339782046720, 75), (2, 1707395613, 1811038309017600, 75), (2, 346731, 367331942400, 81), (2, 44772189, 47307762531840, 103), (2, 452067, 477531525120, 105), (2, 4795978803, 5066609481523200, 105), (2, 56043141, 59154217674240, 115)] (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 sk_nil)))))))))) 3 4389 4591649280 21 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4389 4591649280 115 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near369 : Good 2 125169891 132974163148800 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 125169891 132974163148800 81 1801 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 125169891 132974163148800 1801 2837 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 125169891 132974163148800 2837 3789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 125169891 132974163148800 3789 NB (by decide +kernel) rfl (by decide)))))

private theorem near370 : Good 2 201222483 212758661038080 129 NB :=
  (chkN_sound [] sk_nil 2 201222483 212758661038080 129 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 27190386069 28744027541652480 133 NB :=
  (chkN_sound [] sk_nil 2 27190386069 28744027541652480 133 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 248755353 262623972218880 159 NB :=
  (chkN_sound [] sk_nil 2 248755353 262623972218880 159 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 258261927 272597034455040 165 NB :=
  (chkN_sound [] sk_nil 2 258261927 272597034455040 165 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 47420375541 50036515415854080 175 NB :=
  (chkN_sound [] sk_nil 2 47420375541 50036515415854080 175 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 305794797 322462345635840 195 NB :=
  (chkN_sound [] sk_nil 2 305794797 322462345635840 195 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 315301371 332435407872000 201 NB :=
  (chkN_sound [] sk_nil 2 315301371 332435407872000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near377 : Good 3 1584429 1662177039360 21 NB :=
  (good_split (chkN_sound [(2, 125169891, 132974163148800, 81), (2, 201222483, 212758661038080, 129), (2, 27190386069, 28744027541652480, 133), (2, 248755353, 262623972218880, 159), (2, 258261927, 272597034455040, 165), (2, 47420375541, 50036515415854080, 175), (2, 305794797, 322462345635840, 195), (2, 315301371, 332435407872000, 201)] (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 sk_nil)))))))) 3 1584429 1662177039360 21 205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1584429 1662177039360 205 NB (by decide +kernel) rfl (by decide)))

private theorem near378 : Good 2 3823227177 4042443946278912 129 NB :=
  (chkN_sound [] sk_nil 2 3823227177 4042443946278912 129 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 4726351707 4989891746188032 159 NB :=
  (chkN_sound [] sk_nil 2 4726351707 4989891746188032 159 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 4906976613 5179381306169856 165 NB :=
  (chkN_sound [] sk_nil 2 4906976613 5179381306169856 165 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 5810101143 6126829106078976 195 NB :=
  (chkN_sound [] sk_nil 2 5810101143 6126829106078976 195 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 5990726049 6316318666060800 201 NB :=
  (chkN_sound [] sk_nil 2 5990726049 6316318666060800 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near383 : Good 3 30104151 31581593330304 21 NB :=
  (good_split (chkN_sound [(2, 3823227177, 4042443946278912, 129), (2, 4726351707, 4989891746188032, 159), (2, 4906976613, 5179381306169856, 165), (2, 5810101143, 6126829106078976, 195), (2, 5990726049, 6316318666060800, 201)] (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 sk_nil))))) 3 30104151 31581593330304 21 217 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 30104151 31581593330304 217 NB (by decide +kernel) rfl (by decide)))

private theorem near384 : Good 3 64643271 67166875250304 25 NB :=
  (chkN_sound [] sk_nil 3 64643271 67166875250304 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near385 : Good 2 6022401 6398922436608 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 6022401 6398922436608 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6022401 6398922436608 1753 3221 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6022401 6398922436608 3221 4173 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6022401 6398922436608 4173 5149 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6022401 6398922436608 5149 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near386 : Good 3 194271 199966326144 31 NB :=
  (good_split (chkN_sound [(2, 6022401, 6398922436608, 33)] (sk_cons near385 sk_nil) 3 194271 199966326144 31 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 194271 199966326144 59 NB (by decide +kernel) rfl (by decide)))

private theorem near387 : Good 3 163381911 168178567761024 31 NB :=
  (chkN_sound [] sk_nil 3 163381911 168178567761024 31 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 24927441 26014448160768 61 NB :=
  (chkN_sound [] sk_nil 2 24927441 26014448160768 61 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 99150067401 103415733140951040 63 NB :=
  (chkN_sound [] sk_nil 2 99150067401 103415733140951040 63 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 479787 499571441664 69 NB :=
  (chkN_sound [] sk_nil 2 479787 499571441664 69 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 2153763843 2243075773071360 69 NB :=
  (chkN_sound [] sk_nil 2 2153763843 2243075773071360 69 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 144302177481 150286084142419968 69 NB :=
  (chkN_sound [] sk_nil 2 144302177481 150286084142419968 69 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 36098601 37563364429824 73 NB :=
  (chkN_sound [] sk_nil 2 36098601 37563364429824 73 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 522753 543651274752 75 NB :=
  (chkN_sound [] sk_nil 2 522753 543651274752 75 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 2785750737 2897661294428160 75 NB :=
  (chkN_sound [] sk_nil 2 2785750737 2897661294428160 75 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 203359803801 211529281839894528 75 NB :=
  (chkN_sound [] sk_nil 2 203359803801 211529281839894528 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near397 : Good 3 7161 7346638848 33 NB :=
  (good_split (chkN_sound [(2, 24927441, 26014448160768, 61), (2, 99150067401, 103415733140951040, 63), (2, 479787, 499571441664, 69), (2, 2153763843, 2243075773071360, 69), (2, 144302177481, 150286084142419968, 69), (2, 36098601, 37563364429824, 73), (2, 522753, 543651274752, 75), (2, 2785750737, 2897661294428160, 75), (2, 203359803801, 211529281839894528, 75)] (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 sk_nil))))))))) 3 7161 7346638848 33 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7161 7346638848 79 NB (by decide +kernel) rfl (by decide)))

private theorem near398 : Good 3 8547 8724133632 39 NB :=
  (chkN_sound [] sk_nil 3 8547 8724133632 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near399 : Good 4 231 229582464 17 NB :=
  (good_split (chkN_sound [(3, 66759, 70481816448, 19), (3, 19293351, 20373377437824, 19), (3, 4389, 4591649280, 21), (3, 1584429, 1662177039360, 21), (3, 30104151, 31581593330304, 21), (3, 64643271, 67166875250304, 25), (3, 194271, 199966326144, 31), (3, 163381911, 168178567761024, 31), (3, 7161, 7346638848, 33), (3, 8547, 8724133632, 39)] (sk_cons near346 (sk_cons near357 (sk_cons near368 (sk_cons near377 (sk_cons near383 (sk_cons near384 (sk_cons near386 (sk_cons near387 (sk_cons near397 (sk_cons near398 sk_nil)))))))))) 4 231 229582464 17 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 231 229582464 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near400 : Good 2 83377833 88508631521280 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 83377833 88508631521280 159 1399 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 83377833 88508631521280 1399 NB (by decide +kernel) rfl (by decide)))

private theorem near401 : Good 2 86564247 91869718794240 165 NB :=
  (chkN_sound [] sk_nil 2 86564247 91869718794240 165 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 102496317 108675155159040 195 NB :=
  (chkN_sound [] sk_nil 2 102496317 108675155159040 195 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 112055559 118758416977920 213 NB :=
  (chkN_sound [] sk_nil 2 112055559 118758416977920 213 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 121614801 128841678796800 231 NB :=
  (chkN_sound [] sk_nil 2 121614801 128841678796800 231 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 143919699 152369289707520 273 NB :=
  (chkN_sound [] sk_nil 2 143919699 152369289707520 273 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 147106113 155730376980480 279 NB :=
  (chkN_sound [] sk_nil 2 147106113 155730376980480 279 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 150292527 159091464253440 285 NB :=
  (chkN_sound [] sk_nil 2 150292527 159091464253440 285 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 153478941 162452551526400 291 NB :=
  (chkN_sound [] sk_nil 2 153478941 162452551526400 291 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 166224597 175896900618240 315 NB :=
  (chkN_sound [] sk_nil 2 166224597 175896900618240 315 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near410 : Good 3 531069 560181212160 21 NB :=
  (good_split (chkN_sound [(2, 83377833, 88508631521280, 159), (2, 86564247, 91869718794240, 165), (2, 102496317, 108675155159040, 195), (2, 112055559, 118758416977920, 213), (2, 121614801, 128841678796800, 231), (2, 143919699, 152369289707520, 273), (2, 147106113, 155730376980480, 279), (2, 150292527, 159091464253440, 285), (2, 153478941, 162452551526400, 291), (2, 166224597, 175896900618240, 315)] (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 sk_nil)))))))))) 3 531069 560181212160 21 315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 531069 560181212160 315 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near411 : Good 2 32059797 34059017699328 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 32059797 34059017699328 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32059797 34059017699328 1759 2855 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32059797 34059017699328 2855 3825 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 32059797 34059017699328 3825 NB (by decide +kernel) rfl (by decide)))))

private theorem near412 : Good 2 1456554561 1544307565682688 43 NB :=
  (chkN_sound [] sk_nil 2 1456554561 1544307565682688 43 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 3 866481 896289939456 33 NB :=
  (chkN_sound [(2, 32059797, 34059017699328, 39), (2, 1456554561, 1544307565682688, 43)] (sk_cons near411 (sk_cons near412 sk_nil)) 3 866481 896289939456 33 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 3 1034187 1064344303104 39 NB :=
  (chkN_sound [] sk_nil 3 1034187 1064344303104 39 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 3 1415802003 1458151695252480 39 NB :=
  (chkN_sound [] sk_nil 3 1415802003 1458151695252480 39 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 3 46985631 48259611427584 43 NB :=
  (chkN_sound [] sk_nil 3 46985631 48259611427584 43 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 3 61743759 63216449792256 49 NB :=
  (chkN_sound [] sk_nil 3 61743759 63216449792256 49 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 3 97297431 99180083612928 61 NB :=
  (chkN_sound [] sk_nil 3 97297431 99180083612928 61 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 4 27951 28009060608 17 NB :=
  (chkN_sound [(3, 531069, 560181212160, 21), (3, 866481, 896289939456, 33), (3, 1034187, 1064344303104, 39), (3, 1415802003, 1458151695252480, 39), (3, 46985631, 48259611427584, 43), (3, 61743759, 63216449792256, 49), (3, 97297431, 99180083612928, 61)] (sk_cons near410 (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 sk_nil))))))) 4 27951 28009060608 17 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 800320983 850407884025600 139 NB :=
  (chkN_sound [] sk_nil 2 800320983 850407884025600 139 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 870422091 924356395680000 151 NB :=
  (chkN_sound [] sk_nil 2 870422091 924356395680000 151 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near422 : Good 2 917156163 973655403449600 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 917156163 973655403449600 159 1281 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 917156163 973655403449600 1281 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near423 : Good 2 952206717 1010629659276800 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 952206717 1010629659276800 165 1215 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 952206717 1010629659276800 1215 NB (by decide +kernel) rfl (by decide)))

private theorem near424 : Good 2 1010624307 1072253418988800 175 NB :=
  (chkN_sound [] sk_nil 2 1010624307 1072253418988800 175 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 1115775969 1183176186470400 193 NB :=
  (chkN_sound [] sk_nil 2 1115775969 1183176186470400 193 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 1127459487 1195500938412800 195 NB :=
  (chkN_sound [] sk_nil 2 1127459487 1195500938412800 195 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 1162510041 1232475194240000 201 NB :=
  (chkN_sound [] sk_nil 2 1162510041 1232475194240000 201 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 1232611149 1306423705894400 213 NB :=
  (chkN_sound [] sk_nil 2 1232611149 1306423705894400 213 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 1501332063 1589893000569600 259 NB :=
  (chkN_sound [] sk_nil 2 1501332063 1589893000569600 259 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 1653217797 1750114775820800 285 NB :=
  (chkN_sound [] sk_nil 2 1653217797 1750114775820800 285 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 1688268351 1787089031648000 291 NB :=
  (chkN_sound [] sk_nil 2 1688268351 1787089031648000 291 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 1816787049 1922661303014400 313 NB :=
  (chkN_sound [] sk_nil 2 1816787049 1922661303014400 313 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 1828470567 1934986054956800 315 NB :=
  (chkN_sound [] sk_nil 2 1828470567 1934986054956800 315 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 1851837603 1959635558841600 319 NB :=
  (chkN_sound [] sk_nil 2 1851837603 1959635558841600 319 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 1933622229 2045908822438400 333 NB :=
  (chkN_sound [] sk_nil 2 1933622229 2045908822438400 333 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 1968672783 2082883078265600 339 NB :=
  (chkN_sound [] sk_nil 2 1968672783 2082883078265600 339 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 2027090373 2144506837977600 349 NB :=
  (chkN_sound [] sk_nil 2 2027090373 2144506837977600 349 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 2062140927 2181481093804800 355 NB :=
  (chkN_sound [] sk_nil 2 2062140927 2181481093804800 355 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 2108874999 2230780101574400 363 NB :=
  (chkN_sound [] sk_nil 2 2108874999 2230780101574400 363 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near440 : Good 3 5841759 6162375971200 21 NB :=
  (good_split (chkN_sound [(2, 800320983, 850407884025600, 139), (2, 870422091, 924356395680000, 151), (2, 917156163, 973655403449600, 159), (2, 952206717, 1010629659276800, 165), (2, 1010624307, 1072253418988800, 175), (2, 1115775969, 1183176186470400, 193), (2, 1127459487, 1195500938412800, 195), (2, 1162510041, 1232475194240000, 201), (2, 1232611149, 1306423705894400, 213), (2, 1501332063, 1589893000569600, 259)] (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 sk_nil)))))))))) 3 5841759 6162375971200 21 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1653217797, 1750114775820800, 285), (2, 1688268351, 1787089031648000, 291), (2, 1816787049, 1922661303014400, 313), (2, 1828470567, 1934986054956800, 315), (2, 1851837603, 1959635558841600, 319), (2, 1933622229, 2045908822438400, 333), (2, 1968672783, 2082883078265600, 339), (2, 2027090373, 2144506837977600, 349), (2, 2062140927, 2181481093804800, 355), (2, 2108874999, 2230780101574400, 363)] (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 sk_nil)))))))))) 3 5841759 6162375971200 259 363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5841759 6162375971200 363 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near441 : Good 2 431367783 458480772257280 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 431367783 458480772257280 63 1783 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 431367783 458480772257280 1783 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near442 : Good 2 473797401 502849879249920 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 473797401 502849879249920 69 1321 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 473797401 502849879249920 1321 NB (by decide +kernel) rfl (by decide)))

private theorem near443 : Good 2 516227019 547218986242560 75 NB :=
  (chkN_sound [] sk_nil 2 516227019 547218986242560 75 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 898093581 946540949176320 129 NB :=
  (chkN_sound [] sk_nil 2 898093581 946540949176320 129 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 1110241671 1168386484139520 159 NB :=
  (chkN_sound [] sk_nil 2 1110241671 1168386484139520 159 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 1152671289 1212755591132160 165 NB :=
  (chkN_sound [] sk_nil 2 1152671289 1212755591132160 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near447 : Good 3 7071603 7394851165440 25 NB :=
  (good_split (chkN_sound [(2, 431367783, 458480772257280, 63), (2, 473797401, 502849879249920, 69), (2, 516227019, 547218986242560, 75), (2, 898093581, 946540949176320, 129), (2, 1110241671, 1168386484139520, 159), (2, 1152671289, 1212755591132160, 165)] (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 sk_nil)))))) 3 7071603 7394851165440 25 183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7071603 7394851165440 183 NB (by decide +kernel) rfl (by decide)))

private theorem near448 : Good 2 650894937 684023732803200 75 NB :=
  (chkN_sound [] sk_nil 2 650894937 684023732803200 75 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 704393151 739485116544000 81 NB :=
  (chkN_sound [] sk_nil 2 704393151 739485116544000 81 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 70626558849 74050190857924800 91 NB :=
  (chkN_sound [] sk_nil 2 70626558849 74050190857924800 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near451 : Good 3 8916369 9243563956800 31 NB :=
  (good_split (chkN_sound [(2, 650894937, 684023732803200, 75), (2, 704393151, 739485116544000, 81), (2, 70626558849, 74050190857924800, 91)] (sk_cons near448 (sk_cons near449 (sk_cons near450 sk_nil))) 3 8916369 9243563956800 31 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8916369 9243563956800 99 NB (by decide +kernel) rfl (by decide)))

private theorem near452 : Good 2 26633194203 27910633248759040 105 NB :=
  (chkN_sound [] sk_nil 2 26633194203 27910633248759040 105 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 29218941213 30594347984216640 115 NB :=
  (chkN_sound [] sk_nil 2 29218941213 30594347984216640 115 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 3 258574701 268371473545760 31 NB :=
  (chkN_sound [(2, 26633194203, 27910633248759040, 105), (2, 29218941213, 30594347984216640, 115)] (sk_cons near452 (sk_cons near453 sk_nil)) 3 258574701 268371473545760 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near455 : Good 2 352657767 374672459048960 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 352657767 374672459048960 39 1759 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 352657767 374672459048960 1759 NB (by decide +kernel) rfl (by decide)))

private theorem near456 : Good 2 33178423971 34913557302430720 61 NB :=
  (chkN_sound [] sk_nil 2 33178423971 34913557302430720 61 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 35465933811 37299629278479360 63 NB :=
  (chkN_sound [] sk_nil 2 35465933811 37299629278479360 63 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 638596497 670466505666560 69 NB :=
  (chkN_sound [] sk_nil 2 638596497 670466505666560 69 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 48047237931 50413165345192960 73 NB :=
  (chkN_sound [] sk_nil 2 48047237931 50413165345192960 73 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 695784243 729625314990080 75 NB :=
  (chkN_sound [] sk_nil 2 695784243 729625314990080 75 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 50792249739 53272507795829760 75 NB :=
  (chkN_sound [] sk_nil 2 50792249739 53272507795829760 75 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 752971989 788784124313600 81 NB :=
  (chkN_sound [] sk_nil 2 752971989 788784124313600 81 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 65661063699 68752396235484160 85 NB :=
  (chkN_sound [] sk_nil 2 65661063699 68752396235484160 85 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 75497356011 78986870248453120 91 NB :=
  (chkN_sound [] sk_nil 2 75497356011 78986870248453120 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near465 : Good 3 9531291 9859801553920 33 NB :=
  (good_split (chkN_sound [(2, 352657767, 374672459048960, 39), (2, 33178423971, 34913557302430720, 61), (2, 35465933811, 37299629278479360, 63), (2, 638596497, 670466505666560, 69), (2, 48047237931, 50413165345192960, 73), (2, 695784243, 729625314990080, 75), (2, 50792249739, 53272507795829760, 75), (2, 752971989, 788784124313600, 81), (2, 65661063699, 68752396235484160, 85), (2, 75497356011, 78986870248453120, 91)] (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 sk_nil)))))))))) 3 9531291 9859801553920 33 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9531291 9859801553920 91 NB (by decide +kernel) rfl (by decide)))

private theorem near466 : Good 2 762195819 796178975479040 69 NB :=
  (chkN_sound [] sk_nil 2 762195819 796178975479040 69 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 60623007753 63261103007547840 75 NB :=
  (chkN_sound [] sk_nil 2 60623007753 63261103007547840 75 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 898708503 936681147622400 81 NB :=
  (chkN_sound [] sk_nil 2 898708503 936681147622400 81 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 3 11376057 11708514345280 39 NB :=
  (chkN_sound [(2, 762195819, 796178975479040, 69), (2, 60623007753, 63261103007547840, 75), (2, 898708503, 936681147622400, 81)] (sk_cons near466 (sk_cons near467 (sk_cons near468 sk_nil))) 3 11376057 11708514345280 39 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 3 568495389 583268885674080 45 NB :=
  (chkN_sound [] sk_nil 3 568495389 583268885674080 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near471 : Good 4 307461 308118798560 17 NB :=
  (good_split (chkN_sound [(3, 5841759, 6162375971200, 21), (3, 7071603, 7394851165440, 25), (3, 8916369, 9243563956800, 31), (3, 258574701, 268371473545760, 31), (3, 9531291, 9859801553920, 33), (3, 11376057, 11708514345280, 39), (3, 568495389, 583268885674080, 45)] (sk_cons near440 (sk_cons near447 (sk_cons near451 (sk_cons near454 (sk_cons near465 (sk_cons near469 (sk_cons near470 sk_nil))))))) 4 307461 308118798560 17 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 307461 308118798560 47 NB (by decide +kernel) rfl (by decide)))

private theorem near472 : Good 3 1153286211 1193043334663168 33 NB :=
  (chkN_sound [] sk_nil 3 1153286211 1193043334663168 33 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 3 1376502897 1416738959912512 39 NB :=
  (chkN_sound [] sk_nil 3 1376502897 1416738959912512 39 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 4 37202781 37282604208224 17 NB :=
  (chkN_sound [(3, 1153286211, 1193043334663168, 33), (3, 1376502897, 1416738959912512, 39)] (sk_cons near472 (sk_cons near473 sk_nil)) 4 37202781 37282604208224 17 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 4 409230591 410108665422336 17 NB :=
  (chkN_sound [] sk_nil 4 409230591 410108665422336 17 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 12876774141 13628710697905920 195 NB :=
  (chkN_sound [] sk_nil 2 12876774141 13628710697905920 195 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 13277088363 14050217214336000 201 NB :=
  (chkN_sound [] sk_nil 2 13277088363 14050217214336000 201 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 14077716807 14893230247196160 213 NB :=
  (chkN_sound [] sk_nil 2 14077716807 14893230247196160 213 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 15278659473 16157749796486400 231 NB :=
  (chkN_sound [] sk_nil 2 15278659473 16157749796486400 231 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 18481173249 19529801927927040 279 NB :=
  (chkN_sound [] sk_nil 2 18481173249 19529801927927040 279 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 18881487471 19951308444357120 285 NB :=
  (chkN_sound [] sk_nil 2 18881487471 19951308444357120 285 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 19281801693 20372814960787200 291 NB :=
  (chkN_sound [] sk_nil 2 19281801693 20372814960787200 291 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near483 : Good 3 66719037 70251086071680 33 NB :=
  (good_split (chkN_sound [(2, 12876774141, 13628710697905920, 195), (2, 13277088363, 14050217214336000, 201), (2, 14077716807, 14893230247196160, 213), (2, 15278659473, 16157749796486400, 231), (2, 18481173249, 19529801927927040, 279), (2, 18881487471, 19951308444357120, 285), (2, 19281801693, 20372814960787200, 291)] (sk_cons near476 (sk_cons near477 (sk_cons near478 (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 sk_nil))))))) 3 66719037 70251086071680 33 297 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 66719037 70251086071680 297 NB (by decide +kernel) rfl (by decide)))

private theorem near484 : Good 2 12980081037 13681399012459680 165 NB :=
  (chkN_sound [] sk_nil 2 12980081037 13681399012459680 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near485 : Good 3 79632399 83423164710120 39 NB :=
  (good_split (chkN_sound [(2, 12980081037, 13681399012459680, 165)] (sk_cons near484 sk_nil) 3 79632399 83423164710120 39 173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 79632399 83423164710120 173 NB (by decide +kernel) rfl (by decide)))

private theorem near486 : Good 4 2152227 2195346439740 17 NB :=
  (chkN_sound [(3, 66719037, 70251086071680, 33), (3, 79632399, 83423164710120, 39)] (sk_cons near483 (sk_cons near485 sk_nil)) 4 2152227 2195346439740 17 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 4 260419467 265638554983596 17 NB :=
  (chkN_sound [] sk_nil 4 260419467 265638554983596 17 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 980485737 1039824895948800 105 NB :=
  (chkN_sound [] sk_nil 2 980485737 1039824895948800 105 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 1551642477 1639723874380800 165 NB :=
  (chkN_sound [] sk_nil 2 1551642477 1639723874380800 165 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 1894336521 1999663261440000 201 NB :=
  (chkN_sound [] sk_nil 2 1894336521 1999663261440000 201 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 2008567869 2119643057126400 213 NB :=
  (chkN_sound [] sk_nil 2 2008567869 2119643057126400 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near492 : Good 3 9519279 9998316307200 31 NB :=
  (good_split (chkN_sound [(2, 980485737, 1039824895948800, 105), (2, 1551642477, 1639723874380800, 165), (2, 1894336521, 1999663261440000, 201), (2, 2008567869, 2119643057126400, 213)] (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 sk_nil)))) 3 9519279 9998316307200 31 229 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9519279 9998316307200 229 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near493 : Good 2 23509563 24978572083200 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 23509563 24978572083200 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23509563 24978572083200 1789 3149 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23509563 24978572083200 3149 4095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23509563 24978572083200 4095 5083 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23509563 24978572083200 5083 NB (by decide +kernel) rfl (by decide))))))

private theorem near494 : Good 2 1768831449 1878168221491200 73 NB :=
  (chkN_sound [] sk_nil 2 1768831449 1878168221491200 73 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 25614897 27182563737600 75 NB :=
  (chkN_sound [] sk_nil 2 25614897 27182563737600 75 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 27720231 29386555392000 81 NB :=
  (chkN_sound [] sk_nil 2 27720231 29386555392000 81 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 3579418689 3784621002547200 103 NB :=
  (chkN_sound [] sk_nil 2 3579418689 3784621002547200 103 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 36141567 38202522009600 105 NB :=
  (chkN_sound [] sk_nil 2 36141567 38202522009600 105 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 4480501641 4732337413939200 115 NB :=
  (chkN_sound [] sk_nil 2 4480501641 4732337413939200 115 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 44562903 47018488627200 129 NB :=
  (chkN_sound [] sk_nil 2 44562903 47018488627200 129 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 6021606129 6352271279923200 133 NB :=
  (chkN_sound [] sk_nil 2 6021606129 6352271279923200 133 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 52984239 55834455244800 153 NB :=
  (chkN_sound [] sk_nil 2 52984239 55834455244800 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near503 : Good 3 350889 367331942400 33 NB :=
  (good_split (chkN_sound [(2, 23509563, 24978572083200, 69), (2, 1768831449, 1878168221491200, 73), (2, 25614897, 27182563737600, 75), (2, 27720231, 29386555392000, 81), (2, 3579418689, 3784621002547200, 103), (2, 36141567, 38202522009600, 105), (2, 4480501641, 4732337413939200, 115), (2, 44562903, 47018488627200, 129), (2, 6021606129, 6352271279923200, 133), (2, 52984239, 55834455244800, 153)] (sk_cons near493 (sk_cons near494 (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 (sk_cons near502 sk_nil)))))))))) 3 350889 367331942400 33 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 350889 367331942400 153 NB (by decide +kernel) rfl (by decide)))

private theorem near504 : Good 3 337204329 353373328588800 33 NB :=
  (chkN_sound [] sk_nil 3 337204329 353373328588800 33 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 28059801 29662054348800 69 NB :=
  (chkN_sound [] sk_nil 2 28059801 29662054348800 69 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 2111185923 2230324763020800 73 NB :=
  (chkN_sound [] sk_nil 2 2111185923 2230324763020800 73 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 33085437 34896534528000 81 NB :=
  (chkN_sound [] sk_nil 2 33085437 34896534528000 81 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 2 2885133867 3041669190796800 85 NB :=
  (chkN_sound [] sk_nil 2 2885133867 3041669190796800 85 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 2 3317338563 3494451726297600 91 NB :=
  (chkN_sound [] sk_nil 2 3317338563 3494451726297600 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near510 : Good 3 418803 436206681600 39 NB :=
  (good_split (chkN_sound [(2, 28059801, 29662054348800, 69), (2, 2111185923, 2230324763020800, 73), (2, 33085437, 34896534528000, 81), (2, 2885133867, 3041669190796800, 85), (2, 3317338563, 3494451726297600, 91)] (sk_cons near505 (sk_cons near506 (sk_cons near507 (sk_cons near508 (sk_cons near509 sk_nil))))) 3 418803 436206681600 39 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 418803 436206681600 99 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near511 : Good 3 19027239 19778529273600 43 NB :=
  (good_split (chkN_sound [] sk_nil 3 19027239 19778529273600 43 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 19027239 19778529273600 129 NB (by decide +kernel) rfl (by decide)))

private theorem near512 : Good 3 25003671 25908381062400 49 NB :=
  (chkN_sound [] sk_nil 3 25003671 25908381062400 49 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 3 690459 711705638400 63 NB :=
  (chkN_sound [] sk_nil 3 690459 711705638400 63 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 3 758373 780580377600 69 NB :=
  (chkN_sound [] sk_nil 3 758373 780580377600 69 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 3 57059079 58692756921600 73 NB :=
  (chkN_sound [] sk_nil 3 57059079 58692756921600 73 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 3 826287 849455116800 75 NB :=
  (chkN_sound [] sk_nil 3 826287 849455116800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near517 : Good 4 11319 11479123200 17 NB :=
  (good_split (chkN_sound [(3, 9519279, 9998316307200, 31), (3, 350889, 367331942400, 33), (3, 337204329, 353373328588800, 33), (3, 418803, 436206681600, 39), (3, 19027239, 19778529273600, 43), (3, 25003671, 25908381062400, 49), (3, 690459, 711705638400, 63), (3, 758373, 780580377600, 69), (3, 57059079, 58692756921600, 73), (3, 826287, 849455116800, 75)] (sk_cons near492 (sk_cons near503 (sk_cons near504 (sk_cons near510 (sk_cons near511 (sk_cons near512 (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 sk_nil)))))))))) 4 11319 11479123200 17 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 11319 11479123200 75 NB (by decide +kernel) rfl (by decide)))

private theorem near518 : Good 2 8449056231 8962899394560000 201 NB :=
  (chkN_sound [] sk_nil 2 8449056231 8962899394560000 201 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 8958547059 9500673358233600 213 NB :=
  (chkN_sound [] sk_nil 2 8958547059 9500673358233600 213 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 9722783301 10307334303744000 231 NB :=
  (chkN_sound [] sk_nil 2 9722783301 10307334303744000 231 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 11506001199 12189543176601600 273 NB :=
  (chkN_sound [] sk_nil 2 11506001199 12189543176601600 273 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 2 11760746613 12458430158438400 279 NB :=
  (chkN_sound [] sk_nil 2 11760746613 12458430158438400 279 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 2 12015492027 12727317140275200 285 NB :=
  (chkN_sound [] sk_nil 2 12015492027 12727317140275200 285 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 12270237441 12996204122112000 291 NB :=
  (chkN_sound [] sk_nil 2 12270237441 12996204122112000 291 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 13289219097 14071752049459200 315 NB :=
  (chkN_sound [] sk_nil 2 13289219097 14071752049459200 315 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 14053455339 14878412994969600 333 NB :=
  (chkN_sound [] sk_nil 2 14053455339 14878412994969600 333 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 14308200753 15147299976806400 339 NB :=
  (chkN_sound [] sk_nil 2 14308200753 15147299976806400 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near528 : Good 3 42457569 44814496972800 33 NB :=
  (good_split (chkN_sound [(2, 8449056231, 8962899394560000, 201), (2, 8958547059, 9500673358233600, 213), (2, 9722783301, 10307334303744000, 231), (2, 11506001199, 12189543176601600, 273), (2, 11760746613, 12458430158438400, 279), (2, 12015492027, 12727317140275200, 285), (2, 12270237441, 12996204122112000, 291), (2, 13289219097, 14071752049459200, 315), (2, 14053455339, 14878412994969600, 333), (2, 14308200753, 15147299976806400, 339)] (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 (sk_cons near522 (sk_cons near523 (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 sk_nil)))))))))) 3 42457569 44814496972800 33 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 42457569 44814496972800 339 NB (by decide +kernel) rfl (by decide)))

private theorem near529 : Good 2 7956000591 8408319994521600 159 NB :=
  (chkN_sound [] sk_nil 2 7956000591 8408319994521600 159 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 8260051569 8727623285452800 165 NB :=
  (chkN_sound [] sk_nil 2 8260051569 8727623285452800 165 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 2 9780306459 10324139740108800 195 NB :=
  (chkN_sound [] sk_nil 2 9780306459 10324139740108800 195 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 2 10084357437 10643443031040000 201 NB :=
  (chkN_sound [] sk_nil 2 10084357437 10643443031040000 201 NB (by decide +kernel) rfl (by decide))

private theorem near533 : Good 2 10692459393 11282049612902400 213 NB :=
  (chkN_sound [] sk_nil 2 10692459393 11282049612902400 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near534 : Good 3 50675163 53217215155200 39 NB :=
  (good_split (chkN_sound [(2, 7956000591, 8408319994521600, 159), (2, 8260051569, 8727623285452800, 165), (2, 9780306459, 10324139740108800, 195), (2, 10084357437, 10643443031040000, 201), (2, 10692459393, 11282049612902400, 213)] (sk_cons near529 (sk_cons near530 (sk_cons near531 (sk_cons near532 (sk_cons near533 sk_nil))))) 3 50675163 53217215155200 39 235 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 50675163 53217215155200 235 NB (by decide +kernel) rfl (by decide)))

private theorem near535 : Good 4 1369599 1400453030400 17 NB :=
  (chkN_sound [(3, 42457569, 44814496972800, 33), (3, 50675163, 53217215155200, 39)] (sk_cons near528 (sk_cons near534 sk_nil)) 4 1369599 1400453030400 17 NB (by decide +kernel) rfl (by decide))

private theorem near536 : Good 3 888869751 924356395680000 61 NB :=
  (chkN_sound [] sk_nil 3 888869751 924356395680000 61 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 3 919000929 955168275536000 63 NB :=
  (chkN_sound [] sk_nil 3 919000929 955168275536000 63 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 3 1009394463 1047603915104000 69 NB :=
  (chkN_sound [] sk_nil 3 1009394463 1047603915104000 69 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 3 1099787997 1140039554672000 75 NB :=
  (chkN_sound [] sk_nil 3 1099787997 1140039554672000 75 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 4 15065589 15405939928000 17 NB :=
  (chkN_sound [(3, 888869751, 924356395680000, 61), (3, 919000929, 955168275536000, 63), (3, 1009394463, 1047603915104000, 69), (3, 1099787997, 1140039554672000, 75)] (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 sk_nil)))) 4 15065589 15405939928000 17 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 4 1822936269 1864130210411200 17 NB :=
  (chkN_sound [] sk_nil 4 1822936269 1864130210411200 17 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 4 20052298959 20505433271116800 17 NB :=
  (chkN_sound [] sk_nil 4 20052298959 20505433271116800 17 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 10461687621 11062087170704544 159 NB :=
  (chkN_sound [] sk_nil 2 10461687621 11062087170704544 159 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 10861497339 11482166430351552 165 NB :=
  (chkN_sound [] sk_nil 2 10861497339 11482166430351552 165 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 13260355647 14002641988233600 201 NB :=
  (chkN_sound [] sk_nil 2 13260355647 14002641988233600 201 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 2 14059975083 14842800507527616 213 NB :=
  (chkN_sound [] sk_nil 2 14059975083 14842800507527616 213 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 2 15259404237 16103038286468640 231 NB :=
  (chkN_sound [] sk_nil 2 15259404237 16103038286468640 231 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near548 : Good 3 66634953 70013209941168 31 NB :=
  (good_split (chkN_sound [(2, 10461687621, 11062087170704544, 159), (2, 10861497339, 11482166430351552, 165), (2, 13260355647, 14002641988233600, 201), (2, 14059975083, 14842800507527616, 213), (2, 15259404237, 16103038286468640, 231)] (sk_cons near543 (sk_cons near544 (sk_cons near545 (sk_cons near546 (sk_cons near547 sk_nil))))) 3 66634953 70013209941168 31 241 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 66634953 70013209941168 241 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near549 : Good 2 164566941 174912451012608 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 164566941 174912451012608 69 1789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 164566941 174912451012608 1789 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near550 : Good 2 179304279 190345902572544 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 179304279 190345902572544 75 1351 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 179304279 190345902572544 1351 NB (by decide +kernel) rfl (by decide)))

private theorem near551 : Good 2 194041617 205779354132480 81 NB :=
  (chkN_sound [] sk_nil 2 194041617 205779354132480 81 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 31363511487 33138192741109248 115 NB :=
  (chkN_sound [] sk_nil 2 31363511487 33138192741109248 115 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 311940321 329246966611968 129 NB :=
  (chkN_sound [] sk_nil 2 311940321 329246966611968 129 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 2 42151242903 44481779637662208 133 NB :=
  (chkN_sound [] sk_nil 2 42151242903 44481779637662208 133 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 370889673 390980772851712 153 NB :=
  (chkN_sound [] sk_nil 2 370889673 390980772851712 153 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 2 385627011 406414224411648 159 NB :=
  (chkN_sound [] sk_nil 2 385627011 406414224411648 159 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 2 400364349 421847675971584 165 NB :=
  (chkN_sound [] sk_nil 2 400364349 421847675971584 165 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 3 2456223 2572241926656 33 NB :=
  (chkN_sound [(2, 164566941, 174912451012608, 69), (2, 179304279, 190345902572544, 75), (2, 194041617, 205779354132480, 81), (2, 31363511487, 33138192741109248, 115), (2, 311940321, 329246966611968, 129), (2, 42151242903, 44481779637662208, 133), (2, 370889673, 390980772851712, 153), (2, 385627011, 406414224411648, 159), (2, 400364349, 421847675971584, 165)] (sk_cons near549 (sk_cons near550 (sk_cons near551 (sk_cons near552 (sk_cons near553 (sk_cons near554 (sk_cons near555 (sk_cons near556 (sk_cons near557 sk_nil))))))))) 3 2456223 2572241926656 33 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 2 14778301461 15617849153053152 73 NB :=
  (chkN_sound [] sk_nil 2 14778301461 15617849153053152 73 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 2 231598059 244362983032320 81 NB :=
  (chkN_sound [] sk_nil 2 231598059 244362983032320 81 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 2 20195937069 21299288508554592 85 NB :=
  (chkN_sound [] sk_nil 2 20195937069 21299288508554592 85 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 2 23221369941 24469898213398944 91 NB :=
  (chkN_sound [] sk_nil 2 23221369941 24469898213398944 91 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 2 29905465821 31470897677274912 103 NB :=
  (chkN_sound [] sk_nil 2 29905465821 31470897677274912 103 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 2 301956963 317671877942016 105 NB :=
  (chkN_sound [] sk_nil 2 301956963 317671877942016 105 NB (by decide +kernel) rfl (by decide))

private theorem near565 : Good 2 37433868549 39351603880067232 115 NB :=
  (chkN_sound [] sk_nil 2 37433868549 39351603880067232 115 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 2 372315867 390980772851712 129 NB :=
  (chkN_sound [] sk_nil 2 372315867 390980772851712 129 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 50309547981 52822113319723872 133 NB :=
  (chkN_sound [] sk_nil 2 50309547981 52822113319723872 133 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 3 2931621 3054537287904 39 NB :=
  (chkN_sound [(2, 14778301461, 15617849153053152, 73), (2, 231598059, 244362983032320, 81), (2, 20195937069, 21299288508554592, 85), (2, 23221369941, 24469898213398944, 91), (2, 29905465821, 31470897677274912, 103), (2, 301956963, 317671877942016, 105), (2, 37433868549, 39351603880067232, 115), (2, 372315867, 390980772851712, 129), (2, 50309547981, 52822113319723872, 133)] (sk_cons near559 (sk_cons near560 (sk_cons near561 (sk_cons near562 (sk_cons near563 (sk_cons near564 (sk_cons near565 (sk_cons near566 (sk_cons near567 sk_nil))))))))) 3 2931621 3054537287904 39 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 3 133190673 138499151238384 43 NB :=
  (chkN_sound [] sk_nil 3 133190673 138499151238384 43 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 3 4833213 4983718732896 63 NB :=
  (chkN_sound [] sk_nil 3 4833213 4983718732896 63 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 3 5784009 5948309455392 75 NB :=
  (chkN_sound [] sk_nil 3 5784009 5948309455392 75 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 4 79233 80382560208 17 NB :=
  (chkN_sound [(3, 66634953, 70013209941168, 31), (3, 2456223, 2572241926656, 33), (3, 2931621, 3054537287904, 39), (3, 133190673, 138499151238384, 43), (3, 4833213, 4983718732896, 63), (3, 5784009, 5948309455392, 75)] (sk_cons near548 (sk_cons near558 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 sk_nil)))))) 4 79233 80382560208 17 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 4 9587193 9806672345376 17 NB :=
  (chkN_sound [] sk_nil 4 9587193 9806672345376 17 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 4 105459123 107880094345820 17 NB :=
  (chkN_sound [] sk_nil 4 105459123 107880094345820 17 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 4 12760553883 13053571798404428 17 NB :=
  (chkN_sound [] sk_nil 4 12760553883 13053571798404428 17 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 4 738213861 755199175270560 17 NB :=
  (chkN_sound [] sk_nil 4 738213861 755199175270560 17 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 2 18173593977 19159174558838784 153 NB :=
  (chkN_sound [] sk_nil 2 18173593977 19159174558838784 153 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 2 18895723539 19915457765108736 159 NB :=
  (chkN_sound [] sk_nil 2 18895723539 19915457765108736 159 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 2 19617853101 20671740971378688 165 NB :=
  (chkN_sound [] sk_nil 2 19617853101 20671740971378688 165 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 3 120354927 126047201044992 33 NB :=
  (chkN_sound [(2, 18173593977, 19159174558838784, 153), (2, 18895723539, 19915457765108736, 159), (2, 19617853101, 20671740971378688, 165)] (sk_cons near577 (sk_cons near578 (sk_cons near579 sk_nil))) 3 120354927 126047201044992 33 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 3 143649429 149681051240928 39 NB :=
  (chkN_sound [] sk_nil 3 143649429 149681051240928 39 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 4 3882417 3938975032656 17 NB :=
  (chkN_sound [(3, 120354927, 126047201044992, 33), (3, 143649429, 149681051240928, 39)] (sk_cons near580 (sk_cons near581 sk_nil)) 4 3882417 3938975032656 17 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 4 469772457 480554953984032 17 NB :=
  (chkN_sound [] sk_nil 4 469772457 480554953984032 17 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 4 5167497027 5286432741743740 17 NB :=
  (chkN_sound [] sk_nil 4 5167497027 5286432741743740 17 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 4 27176919 27572853926400 17 NB :=
  (chkN_sound [] sk_nil 4 27176919 27572853926400 17 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 4 3288407199 3363888179020800 17 NB :=
  (chkN_sound [] sk_nil 4 3288407199 3363888179020800 17 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 4 9321683217 9457490532530256 17 NB :=
  (chkN_sound [] sk_nil 4 9321683217 9457490532530256 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near588 : Good 2 2646567 2810089881600 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 2646567 2810089881600 69 1441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2646567 2810089881600 1441 NB (by decide +kernel) rfl (by decide)))

private theorem near589 : Good 2 199124541 211293964185600 73 NB :=
  (chkN_sound [] sk_nil 2 199124541 211293964185600 73 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 2883573 3058038988800 75 NB :=
  (chkN_sound [] sk_nil 2 2883573 3058038988800 75 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 3120579 3305988096000 81 NB :=
  (chkN_sound [] sk_nil 2 3120579 3305988096000 81 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 402949701 425769941913600 103 NB :=
  (chkN_sound [] sk_nil 2 402949701 425769941913600 103 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 4068603 4297784524800 105 NB :=
  (chkN_sound [] sk_nil 2 4068603 4297784524800 105 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 2 504388269 532388058009600 115 NB :=
  (chkN_sound [] sk_nil 2 504388269 532388058009600 115 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 2 5016627 5289580953600 129 NB :=
  (chkN_sound [] sk_nil 2 5016627 5289580953600 129 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 2 677876661 714630651801600 133 NB :=
  (chkN_sound [] sk_nil 2 677876661 714630651801600 133 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 6201657 6529326489600 159 NB :=
  (chkN_sound [] sk_nil 2 6201657 6529326489600 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near598 : Good 3 39501 41324851200 21 NB :=
  (good_split (chkN_sound [(2, 2646567, 2810089881600, 69), (2, 199124541, 211293964185600, 73), (2, 2883573, 3058038988800, 75), (2, 3120579, 3305988096000, 81), (2, 402949701, 425769941913600, 103), (2, 4068603, 4297784524800, 105), (2, 504388269, 532388058009600, 115), (2, 5016627, 5289580953600, 129), (2, 677876661, 714630651801600, 133), (2, 6201657, 6529326489600, 159)] (sk_cons near588 (sk_cons near589 (sk_cons near590 (sk_cons near591 (sk_cons near592 (sk_cons near593 (sk_cons near594 (sk_cons near595 (sk_cons near596 (sk_cons near597 sk_nil)))))))))) 3 39501 41324851200 21 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39501 41324851200 159 NB (by decide +kernel) rfl (by decide)))

private theorem near599 : Good 2 1126529019 1196767690752000 81 NB :=
  (chkN_sound [] sk_nil 2 1126529019 1196767690752000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near600 : Good 3 14259861 14959596134400 21 NB :=
  (good_split (chkN_sound [(2, 1126529019, 1196767690752000, 81)] (sk_cons near599 sk_nil) 3 14259861 14959596134400 21 197 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14259861 14959596134400 197 NB (by decide +kernel) rfl (by decide)))

private theorem near601 : Good 3 581789439 604501989596160 25 NB :=
  (chkN_sound [] sk_nil 3 581789439 604501989596160 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near602 : Good 2 54201609 57590312632320 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 54201609 57590312632320 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54201609 57590312632320 1753 3233 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54201609 57590312632320 3233 4221 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54201609 57590312632320 4221 5245 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 54201609 57590312632320 5245 NB (by decide +kernel) rfl (by decide))))))

private theorem near603 : Good 3 1748439 1799697269760 31 NB :=
  (chkN_sound [(2, 54201609, 57590312632320, 33)] (sk_cons near602 sk_nil) 3 1748439 1799697269760 31 NB (by decide +kernel) rfl (by decide))

private theorem near604 : Good 3 64449 66119761920 33 NB :=
  (chkN_sound [] sk_nil 3 64449 66119761920 33 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 3 61935489 63607210967040 33 NB :=
  (chkN_sound [] sk_nil 3 61935489 63607210967040 33 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 3 76923 78517217280 39 NB :=
  (chkN_sound [] sk_nil 3 76923 78517217280 39 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 3 4592511 4663509457920 49 NB :=
  (chkN_sound [] sk_nil 3 4592511 4663509457920 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near608 : Good 4 2079 2066242560 17 NB :=
  (good_split (chkN_sound [(3, 39501, 41324851200, 21), (3, 14259861, 14959596134400, 21), (3, 581789439, 604501989596160, 25), (3, 1748439, 1799697269760, 31), (3, 64449, 66119761920, 33), (3, 61935489, 63607210967040, 33), (3, 76923, 78517217280, 39), (3, 4592511, 4663509457920, 49)] (sk_cons near598 (sk_cons near600 (sk_cons near601 (sk_cons near603 (sk_cons near604 (sk_cons near605 (sk_cons near606 (sk_cons near607 sk_nil)))))))) 4 2079 2066242560 17 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2079 2066242560 59 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near609 : Good 2 750400497 796577831731200 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 750400497 796577831731200 159 1425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 750400497 796577831731200 1425 NB (by decide +kernel) rfl (by decide)))

private theorem near610 : Good 2 779078223 826827622809600 165 NB :=
  (chkN_sound [] sk_nil 2 779078223 826827622809600 165 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 2 1008500031 1068825951436800 213 NB :=
  (chkN_sound [] sk_nil 2 1008500031 1068825951436800 213 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 2 1295277291 1371323862220800 273 NB :=
  (chkN_sound [] sk_nil 2 1295277291 1371323862220800 273 NB (by decide +kernel) rfl (by decide))

private theorem near613 : Good 2 1323955017 1401573653299200 279 NB :=
  (chkN_sound [] sk_nil 2 1323955017 1401573653299200 279 NB (by decide +kernel) rfl (by decide))

private theorem near614 : Good 2 1352632743 1431823444377600 285 NB :=
  (chkN_sound [] sk_nil 2 1352632743 1431823444377600 285 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near615 : Good 3 4779621 5041631846400 21 NB :=
  (good_split (chkN_sound [(2, 750400497, 796577831731200, 159), (2, 779078223, 826827622809600, 165), (2, 1008500031, 1068825951436800, 213), (2, 1295277291, 1371323862220800, 273), (2, 1323955017, 1401573653299200, 279), (2, 1352632743, 1431823444377600, 285)] (sk_cons near609 (sk_cons near610 (sk_cons near611 (sk_cons near612 (sk_cons near613 (sk_cons near614 sk_nil)))))) 3 4779621 5041631846400 21 297 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4779621 5041631846400 297 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near616 : Good 2 288538173 306531216261120 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 288538173 306531216261120 39 1759 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 288538173 306531216261120 1759 NB (by decide +kernel) rfl (by decide)))

private theorem near617 : Good 3 7798329 8066610954240 33 NB :=
  (chkN_sound [(2, 288538173, 306531216261120, 39)] (sk_cons near616 sk_nil) 3 7798329 8066610954240 33 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 4 251559 252081592320 17 NB :=
  (chkN_sound [(3, 4779621, 5041631846400, 21), (3, 7798329, 8066610954240, 33)] (sk_cons near615 (sk_cons near617 sk_nil)) 4 251559 252081592320 17 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 2 9095618763 9650282564352000 175 NB :=
  (chkN_sound [] sk_nil 2 9095618763 9650282564352000 175 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 2 10041983721 10648587657216000 193 NB :=
  (chkN_sound [] sk_nil 2 10041983721 10648587657216000 193 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 2 10462590369 11092278809600000 201 NB :=
  (chkN_sound [] sk_nil 2 10462590369 11092278809600000 201 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 2 11093500341 11757815538176000 213 NB :=
  (chkN_sound [] sk_nil 2 11093500341 11757815538176000 213 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 2 12039865299 12756120631040000 231 NB :=
  (chkN_sound [] sk_nil 2 12039865299 12756120631040000 231 NB (by decide +kernel) rfl (by decide))

private theorem near624 : Good 2 12565623609 13310734571520000 241 NB :=
  (chkN_sound [] sk_nil 2 12565623609 13310734571520000 241 NB (by decide +kernel) rfl (by decide))

private theorem near625 : Good 2 13511988567 14309039664384000 259 NB :=
  (chkN_sound [] sk_nil 2 13511988567 14309039664384000 259 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 2 14248050201 15085499181056000 273 NB :=
  (chkN_sound [] sk_nil 2 14248050201 15085499181056000 273 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 2 14563505187 15418267545344000 279 NB :=
  (chkN_sound [] sk_nil 2 14563505187 15418267545344000 279 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 2 14773808511 15640113121536000 283 NB :=
  (chkN_sound [] sk_nil 2 14773808511 15640113121536000 283 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near629 : Good 3 52575831 55461394048000 21 NB :=
  (good_split (chkN_sound [(2, 9095618763, 9650282564352000, 175), (2, 10041983721, 10648587657216000, 193), (2, 10462590369, 11092278809600000, 201), (2, 11093500341, 11757815538176000, 213), (2, 12039865299, 12756120631040000, 231), (2, 12565623609, 13310734571520000, 241), (2, 13511988567, 14309039664384000, 259), (2, 14248050201, 15085499181056000, 273), (2, 14563505187, 15418267545344000, 279), (2, 14773808511, 15640113121536000, 283)] (sk_cons near619 (sk_cons near620 (sk_cons near621 (sk_cons near622 (sk_cons near623 (sk_cons near624 (sk_cons near625 (sk_cons near626 (sk_cons near627 (sk_cons near628 sk_nil)))))))))) 3 52575831 55461394048000 21 283 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 52575831 55461394048000 283 NB (by decide +kernel) rfl (by decide)))

private theorem near630 : Good 2 4646043171 4924971791462400 75 NB :=
  (chkN_sound [] sk_nil 2 4646043171 4924971791462400 75 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 2 5027909733 5324293828608000 81 NB :=
  (chkN_sound [] sk_nil 2 5027909733 5324293828608000 81 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 2 8082842229 8518870125772800 129 NB :=
  (chkN_sound [] sk_nil 2 8082842229 8518870125772800 129 NB (by decide +kernel) rfl (by decide))

private theorem near633 : Good 2 9610308477 10116158274355200 153 NB :=
  (chkN_sound [] sk_nil 2 9610308477 10116158274355200 153 NB (by decide +kernel) rfl (by decide))

private theorem near634 : Good 2 9992175039 10515480311500800 159 NB :=
  (chkN_sound [] sk_nil 2 9992175039 10515480311500800 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near635 : Good 3 63644427 66553672857600 25 NB :=
  (good_split (chkN_sound [(2, 4646043171, 4924971791462400, 75), (2, 5027909733, 5324293828608000, 81), (2, 8082842229, 8518870125772800, 129), (2, 9610308477, 10116158274355200, 153), (2, 9992175039, 10515480311500800, 159)] (sk_cons near630 (sk_cons near631 (sk_cons near632 (sk_cons near633 (sk_cons near634 sk_nil))))) 3 63644427 66553672857600 25 183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 63644427 66553672857600 183 NB (by decide +kernel) rfl (by decide)))

private theorem near636 : Good 3 80247321 83192091072000 31 NB :=
  (chkN_sound [] sk_nil 3 80247321 83192091072000 31 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 2 6262058187 6566629055283200 75 NB :=
  (chkN_sound [] sk_nil 2 6262058187 6566629055283200 75 NB (by decide +kernel) rfl (by decide))

private theorem near638 : Good 2 6776747901 7099058438144000 81 NB :=
  (chkN_sound [] sk_nil 2 6776747901 7099058438144000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near639 : Good 3 85781619 88738230476800 33 NB :=
  (good_split (chkN_sound [(2, 6262058187, 6566629055283200, 75), (2, 6776747901, 7099058438144000, 81)] (sk_cons near637 (sk_cons near638 sk_nil)) 3 85781619 88738230476800 33 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 85781619 88738230476800 93 NB (by decide +kernel) rfl (by decide)))

private theorem near640 : Good 3 163261791 166384182144000 61 NB :=
  (chkN_sound [] sk_nil 3 163261791 166384182144000 61 NB (by decide +kernel) rfl (by decide))

private theorem near641 : Good 4 2767149 2773069702400 17 NB :=
  (chkN_sound [(3, 52575831, 55461394048000, 21), (3, 63644427, 66553672857600, 25), (3, 80247321, 83192091072000, 31), (3, 85781619, 88738230476800, 33), (3, 163261791, 166384182144000, 61)] (sk_cons near629 (sk_cons near635 (sk_cons near636 (sk_cons near639 (sk_cons near640 sk_nil))))) 4 2767149 2773069702400 17 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 4 334825029 335543500232960 17 NB :=
  (chkN_sound [] sk_nil 4 334825029 335543500232960 17 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 4 3683075319 3690978674749440 17 NB :=
  (chkN_sound [] sk_nil 4 3683075319 3690978674749440 17 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 4 19370043 19758121629600 17 NB :=
  (chkN_sound [] sk_nil 4 19370043 19758121629600 17 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 4 2343775203 2390747439159840 17 NB :=
  (chkN_sound [] sk_nil 4 2343775203 2390747439159840 17 NB (by decide +kernel) rfl (by decide))

private theorem near646 : Good 2 13964782293 14757517612032000 165 NB :=
  (chkN_sound [] sk_nil 2 13964782293 14757517612032000 165 NB (by decide +kernel) rfl (by decide))

private theorem near647 : Good 2 17049028689 17996972697600000 201 NB :=
  (chkN_sound [] sk_nil 2 17049028689 17996972697600000 201 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 2 18077110821 19076791059456000 213 NB :=
  (chkN_sound [] sk_nil 2 18077110821 19076791059456000 213 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 3 85673511 89984863488000 31 NB :=
  (chkN_sound [(2, 13964782293, 14757517612032000, 165), (2, 17049028689, 17996972697600000, 201), (2, 18077110821, 19076791059456000, 213)] (sk_cons near646 (sk_cons near647 (sk_cons near648 sk_nil))) 3 85673511 89984863488000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near650 : Good 2 211586067 224807190528000 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 211586067 224807190528000 69 1789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 211586067 224807190528000 1789 NB (by decide +kernel) rfl (by decide)))

private theorem near651 : Good 2 230534073 244643119104000 75 NB :=
  (chkN_sound [] sk_nil 2 230534073 244643119104000 75 NB (by decide +kernel) rfl (by decide))

private theorem near652 : Good 2 249482079 264479047680000 81 NB :=
  (chkN_sound [] sk_nil 2 249482079 264479047680000 81 NB (by decide +kernel) rfl (by decide))

private theorem near653 : Good 2 54194455161 57170452144128000 133 NB :=
  (chkN_sound [] sk_nil 2 54194455161 57170452144128000 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near654 : Good 3 3158001 3305988096000 33 NB :=
  (good_split (chkN_sound [(2, 211586067, 224807190528000, 69), (2, 230534073, 244643119104000, 75), (2, 249482079, 264479047680000, 81), (2, 54194455161, 57170452144128000, 133)] (sk_cons near650 (sk_cons near651 (sk_cons near652 (sk_cons near653 sk_nil)))) 3 3158001 3305988096000 33 143 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3158001 3305988096000 143 NB (by decide +kernel) rfl (by decide)))

private theorem near655 : Good 2 19000673307 20072926597632000 73 NB :=
  (chkN_sound [] sk_nil 2 19000673307 20072926597632000 73 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 2 25966204803 27375027804672000 85 NB :=
  (chkN_sound [] sk_nil 2 25966204803 27375027804672000 85 NB (by decide +kernel) rfl (by decide))

private theorem near657 : Good 2 29856047067 31450071381504000 91 NB :=
  (chkN_sound [] sk_nil 2 29856047067 31450071381504000 91 NB (by decide +kernel) rfl (by decide))

private theorem near658 : Good 2 38449884627 40448144481792000 103 NB :=
  (chkN_sound [] sk_nil 2 38449884627 40448144481792000 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near659 : Good 3 3769227 3925860864000 39 NB :=
  (good_split (chkN_sound [(2, 19000673307, 20072926597632000, 73), (2, 25966204803, 27375027804672000, 85), (2, 29856047067, 31450071381504000, 91), (2, 38449884627, 40448144481792000, 103)] (sk_cons near655 (sk_cons near656 (sk_cons near657 (sk_cons near658 sk_nil)))) 3 3769227 3925860864000 39 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3769227 3925860864000 103 NB (by decide +kernel) rfl (by decide)))

private theorem near660 : Good 3 6825357 7025224704000 69 NB :=
  (chkN_sound [] sk_nil 3 6825357 7025224704000 69 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 3 513531711 528234910464000 73 NB :=
  (chkN_sound [] sk_nil 3 513531711 528234910464000 73 NB (by decide +kernel) rfl (by decide))

private theorem near662 : Good 3 7436583 7645097472000 75 NB :=
  (chkN_sound [] sk_nil 3 7436583 7645097472000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near663 : Good 4 101871 103312128000 17 NB :=
  (good_split (chkN_sound [(3, 85673511, 89984863488000, 31), (3, 3158001, 3305988096000, 33), (3, 3769227, 3925860864000, 39), (3, 6825357, 7025224704000, 69), (3, 513531711, 528234910464000, 73), (3, 7436583, 7645097472000, 75)] (sk_cons near649 (sk_cons near654 (sk_cons near659 (sk_cons near660 (sk_cons near661 (sk_cons near662 sk_nil)))))) 4 101871 103312128000 17 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 101871 103312128000 83 NB (by decide +kernel) rfl (by decide)))

private theorem near664 : Good 4 12326391 12604079616000 17 NB :=
  (chkN_sound [] sk_nil 4 12326391 12604079616000 17 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 4 135590301 138653485120000 17 NB :=
  (chkN_sound [] sk_nil 4 135590301 138653485120000 17 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 4 16406426421 16777175011648000 17 NB :=
  (chkN_sound [] sk_nil 4 16406426421 16777175011648000 17 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 2 1481102469 1574212351672320 69 NB :=
  (chkN_sound [] sk_nil 2 1481102469 1574212351672320 69 NB (by decide +kernel) rfl (by decide))

private theorem near668 : Good 2 1613738511 1713113441525760 75 NB :=
  (chkN_sound [] sk_nil 2 1613738511 1713113441525760 75 NB (by decide +kernel) rfl (by decide))

private theorem near669 : Good 2 1746374553 1852014531379200 81 NB :=
  (chkN_sound [] sk_nil 2 1746374553 1852014531379200 81 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 3 22106007 23150181642240 33 NB :=
  (chkN_sound [(2, 1481102469, 1574212351672320, 69), (2, 1613738511, 1713113441525760, 75), (2, 1746374553, 1852014531379200, 81)] (sk_cons near667 (sk_cons near668 (sk_cons near669 sk_nil))) 3 22106007 23150181642240 33 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 2 2717612667 2859047432816640 105 NB :=
  (chkN_sound [] sk_nil 2 2717612667 2859047432816640 105 NB (by decide +kernel) rfl (by decide))

private theorem near672 : Good 2 3350842803 3518827609620480 129 NB :=
  (chkN_sound [] sk_nil 2 3350842803 3518827609620480 129 NB (by decide +kernel) rfl (by decide))

private theorem near673 : Good 3 26384589 27490840700160 39 NB :=
  (chkN_sound [(2, 2717612667, 2859047432816640, 105), (2, 3350842803, 3518827609620480, 129)] (sk_cons near671 (sk_cons near672 sk_nil)) 3 26384589 27490840700160 39 NB (by decide +kernel) rfl (by decide))

private theorem near674 : Good 4 713097 723443176320 17 NB :=
  (chkN_sound [(3, 22106007, 23150181642240, 33), (3, 26384589, 27490840700160, 39)] (sk_cons near670 (sk_cons near673 sk_nil)) 4 713097 723443176320 17 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 4 86284737 88260067511040 17 NB :=
  (chkN_sound [] sk_nil 4 86284737 88260067511040 17 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 4 949132107 970921029552800 17 NB :=
  (chkN_sound [] sk_nil 4 949132107 970921029552800 17 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 4 6643924749 6796793840582400 17 NB :=
  (chkN_sound [] sk_nil 4 6643924749 6796793840582400 17 NB (by decide +kernel) rfl (by decide))

private theorem near678 : Good 4 34941753 35450781882240 17 NB :=
  (chkN_sound [] sk_nil 4 34941753 35450781882240 17 NB (by decide +kernel) rfl (by decide))

private theorem near679 : Good 4 4227952113 4324995389633280 17 NB :=
  (chkN_sound [] sk_nil 4 4227952113 4324995389633280 17 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 4 244592271 248155731456000 17 NB :=
  (chkN_sound [] sk_nil 4 244592271 248155731456000 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near681 : Good 2 272176443 289257432939264 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 272176443 289257432939264 153 1873 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 272176443 289257432939264 1873 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near682 : Good 2 282991401 300675489502656 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 282991401 300675489502656 159 1879 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 282991401 300675489502656 1879 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near683 : Good 2 293806359 312093546066048 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 293806359 312093546066048 165 1785 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 293806359 312093546066048 1785 NB (by decide +kernel) rfl (by decide)))

private theorem near684 : Good 2 347881149 369183828883008 195 NB :=
  (chkN_sound [] sk_nil 2 347881149 369183828883008 195 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 2 358696107 380601885446400 201 NB :=
  (chkN_sound [] sk_nil 2 358696107 380601885446400 201 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 2 380326023 403437998573184 213 NB :=
  (chkN_sound [] sk_nil 2 380326023 403437998573184 213 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 2 412770897 437692168263360 231 NB :=
  (chkN_sound [] sk_nil 2 412770897 437692168263360 231 NB (by decide +kernel) rfl (by decide))

private theorem near688 : Good 2 520920477 551872733897280 291 NB :=
  (chkN_sound [] sk_nil 2 520920477 551872733897280 291 NB (by decide +kernel) rfl (by decide))

private theorem near689 : Good 2 564180309 597544960150848 315 NB :=
  (chkN_sound [] sk_nil 2 564180309 597544960150848 315 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 2 596625183 631799129841024 333 NB :=
  (chkN_sound [] sk_nil 2 596625183 631799129841024 333 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near691 : Good 3 1802493 1903009427232 19 NB :=
  (good_split (chkN_sound [(2, 272176443, 289257432939264, 153), (2, 282991401, 300675489502656, 159), (2, 293806359, 312093546066048, 165), (2, 347881149, 369183828883008, 195), (2, 358696107, 380601885446400, 201), (2, 380326023, 403437998573184, 213), (2, 412770897, 437692168263360, 231), (2, 520920477, 551872733897280, 291), (2, 564180309, 597544960150848, 315), (2, 596625183, 631799129841024, 333)] (sk_cons near681 (sk_cons near682 (sk_cons near683 (sk_cons near684 (sk_cons near685 (sk_cons near686 (sk_cons near687 (sk_cons near688 (sk_cons near689 (sk_cons near690 sk_nil)))))))))) 3 1802493 1903009427232 19 333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1802493 1903009427232 333 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near692 : Good 2 7939701 8430269775360 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 7939701 8430269775360 69 1441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7939701 8430269775360 1441 NB (by decide +kernel) rfl (by decide)))

private theorem near693 : Good 2 597373623 633881902373760 73 NB :=
  (chkN_sound [] sk_nil 2 597373623 633881902373760 73 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 2 8650719 9174117108480 75 NB :=
  (chkN_sound [] sk_nil 2 8650719 9174117108480 75 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 2 9361737 9917964441600 81 NB :=
  (chkN_sound [] sk_nil 2 9361737 9917964441600 81 NB (by decide +kernel) rfl (by decide))

private theorem near696 : Good 2 12205809 12893353774080 105 NB :=
  (chkN_sound [] sk_nil 2 12205809 12893353774080 105 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 2 15049881 15868743106560 129 NB :=
  (chkN_sound [] sk_nil 2 15049881 15868743106560 129 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 2 2033629983 2143891988607360 133 NB :=
  (chkN_sound [] sk_nil 2 2033629983 2143891988607360 133 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 2 18604971 19587979772160 159 NB :=
  (chkN_sound [] sk_nil 2 18604971 19587979772160 159 NB (by decide +kernel) rfl (by decide))

private theorem near700 : Good 2 19315989 20331827105280 165 NB :=
  (chkN_sound [] sk_nil 2 19315989 20331827105280 165 NB (by decide +kernel) rfl (by decide))

private theorem near701 : Good 2 3304930167 3478354104224640 169 NB :=
  (chkN_sound [] sk_nil 2 3304930167 3478354104224640 169 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near702 : Good 3 118503 123974555520 21 NB :=
  (good_split (chkN_sound [(2, 7939701, 8430269775360, 69), (2, 597373623, 633881902373760, 73), (2, 8650719, 9174117108480, 75), (2, 9361737, 9917964441600, 81), (2, 12205809, 12893353774080, 105), (2, 15049881, 15868743106560, 129), (2, 2033629983, 2143891988607360, 133), (2, 18604971, 19587979772160, 159), (2, 19315989, 20331827105280, 165), (2, 3304930167, 3478354104224640, 169)] (sk_cons near692 (sk_cons near693 (sk_cons near694 (sk_cons near695 (sk_cons near696 (sk_cons near697 (sk_cons near698 (sk_cons near699 (sk_cons near700 (sk_cons near701 sk_nil)))))))))) 3 118503 123974555520 21 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 118503 123974555520 169 NB (by decide +kernel) rfl (by decide)))

private theorem near703 : Good 2 5433007041 5744485004574720 129 NB :=
  (chkN_sound [] sk_nil 2 5433007041 5744485004574720 129 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 2 6716394531 7090848677521920 159 NB :=
  (chkN_sound [] sk_nil 2 6716394531 7090848677521920 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near705 : Good 3 42779583 44878789098240 21 NB :=
  (good_split (chkN_sound [(2, 5433007041, 5744485004574720, 129), (2, 6716394531, 7090848677521920, 159)] (sk_cons near703 (sk_cons near704 sk_nil)) 3 42779583 44878789098240 21 181 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 42779583 44878789098240 181 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near706 : Good 2 162604827 172770940572672 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 162604827 172770940572672 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 162604827 172770940572672 1753 3221 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 162604827 172770940572672 3221 NB (by decide +kernel) rfl (by decide))))

private theorem near707 : Good 3 5245317 5399091892896 31 NB :=
  (chkN_sound [(2, 162604827, 172770940572672, 33)] (sk_cons near706 sk_nil) 3 5245317 5399091892896 31 NB (by decide +kernel) rfl (by decide))

private theorem near708 : Good 3 193347 198359288832 33 NB :=
  (chkN_sound [] sk_nil 3 193347 198359288832 33 NB (by decide +kernel) rfl (by decide))

private theorem near709 : Good 3 230769 235551655488 39 NB :=
  (chkN_sound [] sk_nil 3 230769 235551655488 39 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 4 6237 6198727776 17 NB :=
  (chkN_sound [(3, 1802493, 1903009427232, 19), (3, 118503, 123974555520, 21), (3, 42779583, 44878789098240, 21), (3, 5245317, 5399091892896, 31), (3, 193347, 198359288832, 33), (3, 230769, 235551655488, 39)] (sk_cons near691 (sk_cons near702 (sk_cons near705 (sk_cons near707 (sk_cons near708 (sk_cons near709 sk_nil)))))) 4 6237 6198727776 17 NB (by decide +kernel) rfl (by decide))

private theorem near711 : Good 2 2251201491 2389733532203520 159 NB :=
  (chkN_sound [] sk_nil 2 2251201491 2389733532203520 159 NB (by decide +kernel) rfl (by decide))

private theorem near712 : Good 2 2337234669 2480482906844160 165 NB :=
  (chkN_sound [] sk_nil 2 2337234669 2480482906844160 165 NB (by decide +kernel) rfl (by decide))

private theorem near713 : Good 2 2767400559 2934229780047360 195 NB :=
  (chkN_sound [] sk_nil 2 2767400559 2934229780047360 195 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 2 2853433737 3024979154688000 201 NB :=
  (chkN_sound [] sk_nil 2 2853433737 3024979154688000 201 NB (by decide +kernel) rfl (by decide))

private theorem near715 : Good 2 3885831873 4113971650375680 273 NB :=
  (chkN_sound [] sk_nil 2 3885831873 4113971650375680 273 NB (by decide +kernel) rfl (by decide))

private theorem near716 : Good 2 3971865051 4204721025016320 279 NB :=
  (chkN_sound [] sk_nil 2 3971865051 4204721025016320 279 NB (by decide +kernel) rfl (by decide))

private theorem near717 : Good 2 4057898229 4295470399656960 285 NB :=
  (chkN_sound [] sk_nil 2 4057898229 4295470399656960 285 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 2 4143931407 4386219774297600 291 NB :=
  (chkN_sound [] sk_nil 2 4143931407 4386219774297600 291 NB (by decide +kernel) rfl (by decide))

private theorem near719 : Good 2 4488064119 4749217272860160 315 NB :=
  (chkN_sound [] sk_nil 2 4488064119 4749217272860160 315 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 2 4746163653 5021465396782080 333 NB :=
  (chkN_sound [] sk_nil 2 4746163653 5021465396782080 333 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near721 : Good 3 14338863 15124895773440 21 NB :=
  (good_split (chkN_sound [(2, 2251201491, 2389733532203520, 159), (2, 2337234669, 2480482906844160, 165), (2, 2767400559, 2934229780047360, 195), (2, 2853433737, 3024979154688000, 201), (2, 3885831873, 4113971650375680, 273), (2, 3971865051, 4204721025016320, 279), (2, 4057898229, 4295470399656960, 285), (2, 4143931407, 4386219774297600, 291), (2, 4488064119, 4749217272860160, 315), (2, 4746163653, 5021465396782080, 333)] (sk_cons near711 (sk_cons near712 (sk_cons near713 (sk_cons near714 (sk_cons near715 (sk_cons near716 (sk_cons near717 (sk_cons near718 (sk_cons near719 (sk_cons near720 sk_nil)))))))))) 3 14338863 15124895773440 21 333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14338863 15124895773440 333 NB (by decide +kernel) rfl (by decide)))

private theorem near722 : Good 2 865614519 919593663025152 39 NB :=
  (chkN_sound [] sk_nil 2 865614519 919593663025152 39 NB (by decide +kernel) rfl (by decide))

private theorem near723 : Good 3 23394987 24199833237504 33 NB :=
  (chkN_sound [(2, 865614519, 919593663025152, 39)] (sk_cons near722 sk_nil) 3 23394987 24199833237504 33 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 4 754677 756244788672 17 NB :=
  (chkN_sound [(3, 14338863, 15124895773440, 21), (3, 23394987, 24199833237504, 33)] (sk_cons near721 (sk_cons near723 sk_nil)) 4 754677 756244788672 17 NB (by decide +kernel) rfl (by decide))

private theorem near725 : Good 3 157727493 166384184720800 21 NB :=
  (chkN_sound [] sk_nil 3 157727493 166384184720800 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near726 : Good 3 190933281 199661021664960 25 NB :=
  (good_split (chkN_sound [] sk_nil 3 190933281 199661021664960 25 119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 190933281 199661021664960 119 NB (by decide +kernel) rfl (by decide)))

private theorem near727 : Good 3 240741963 249576277081200 31 NB :=
  (chkN_sound [] sk_nil 3 240741963 249576277081200 31 NB (by decide +kernel) rfl (by decide))

private theorem near728 : Good 3 257344857 266214695553280 33 NB :=
  (chkN_sound [] sk_nil 3 257344857 266214695553280 33 NB (by decide +kernel) rfl (by decide))

private theorem near729 : Good 4 8301447 8319209236040 17 NB :=
  (chkN_sound [(3, 157727493, 166384184720800, 21), (3, 190933281, 199661021664960, 25), (3, 240741963, 249576277081200, 31), (3, 257344857, 266214695553280, 33)] (sk_cons near725 (sk_cons near726 (sk_cons near727 (sk_cons near728 sk_nil)))) 4 8301447 8319209236040 17 NB (by decide +kernel) rfl (by decide))

private theorem near730 : Good 4 1004475087 1006630516288616 17 NB :=
  (chkN_sound [] sk_nil 4 1004475087 1006630516288616 17 NB (by decide +kernel) rfl (by decide))

private theorem near731 : Good 4 11049225957 11072936195735424 17 NB :=
  (chkN_sound [] sk_nil 4 11049225957 11072936195735424 17 NB (by decide +kernel) rfl (by decide))

private theorem near732 : Good 4 58110129 59274365806785 17 NB :=
  (chkN_sound [] sk_nil 4 58110129 59274365806785 17 NB (by decide +kernel) rfl (by decide))

private theorem near733 : Good 4 7031325609 7172242428556389 17 NB :=
  (chkN_sound [] sk_nil 4 7031325609 7172242428556389 17 NB (by decide +kernel) rfl (by decide))

private theorem near734 : Good 2 634758201 674421582028800 69 NB :=
  (chkN_sound [] sk_nil 2 634758201 674421582028800 69 NB (by decide +kernel) rfl (by decide))

private theorem near735 : Good 2 691602219 733929368678400 75 NB :=
  (chkN_sound [] sk_nil 2 691602219 733929368678400 75 NB (by decide +kernel) rfl (by decide))

private theorem near736 : Good 2 748446237 793437155328000 81 NB :=
  (chkN_sound [] sk_nil 2 748446237 793437155328000 81 NB (by decide +kernel) rfl (by decide))

private theorem near737 : Good 3 9474003 9917964441600 33 NB :=
  (chkN_sound [(2, 634758201, 674421582028800, 69), (2, 691602219, 733929368678400, 75), (2, 748446237, 793437155328000, 81)] (sk_cons near734 (sk_cons near735 (sk_cons near736 sk_nil))) 3 9474003 9917964441600 33 NB (by decide +kernel) rfl (by decide))

private theorem near738 : Good 2 77898614409 82125084685891200 85 NB :=
  (chkN_sound [] sk_nil 2 77898614409 82125084685891200 85 NB (by decide +kernel) rfl (by decide))

private theorem near739 : Good 2 115349653881 121344435324643200 103 NB :=
  (chkN_sound [] sk_nil 2 115349653881 121344435324643200 103 NB (by decide +kernel) rfl (by decide))

private theorem near740 : Good 2 1164691143 1224868608537600 105 NB :=
  (chkN_sound [] sk_nil 2 1164691143 1224868608537600 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near741 : Good 3 11307681 11777582774400 39 NB :=
  (good_split (chkN_sound [(2, 77898614409, 82125084685891200, 85), (2, 115349653881, 121344435324643200, 103), (2, 1164691143, 1224868608537600, 105)] (sk_cons near738 (sk_cons near739 (sk_cons near740 sk_nil))) 3 11307681 11777582774400 39 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11307681 11777582774400 111 NB (by decide +kernel) rfl (by decide)))

private theorem near742 : Good 3 513735453 534020397902400 43 NB :=
  (chkN_sound [] sk_nil 3 513735453 534020397902400 43 NB (by decide +kernel) rfl (by decide))

private theorem near743 : Good 3 1063838853 1097484752740800 61 NB :=
  (chkN_sound [] sk_nil 3 1063838853 1097484752740800 61 NB (by decide +kernel) rfl (by decide))

private theorem near744 : Good 3 18642393 19216056105600 63 NB :=
  (chkN_sound [] sk_nil 3 18642393 19216056105600 63 NB (by decide +kernel) rfl (by decide))

private theorem near745 : Good 3 1540595133 1584704755934400 73 NB :=
  (chkN_sound [] sk_nil 3 1540595133 1584704755934400 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near746 : Good 4 305613 309936388800 17 NB :=
  (good_split (chkN_sound [(3, 9474003, 9917964441600, 33), (3, 11307681, 11777582774400, 39), (3, 513735453, 534020397902400, 43), (3, 1063838853, 1097484752740800, 61), (3, 18642393, 19216056105600, 63), (3, 1540595133, 1584704755934400, 73)] (sk_cons near737 (sk_cons near741 (sk_cons near742 (sk_cons near743 (sk_cons near744 (sk_cons near745 sk_nil)))))) 4 305613 309936388800 17 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 305613 309936388800 75 NB (by decide +kernel) rfl (by decide)))

private theorem near747 : Good 4 36979173 37812239433600 17 NB :=
  (chkN_sound [] sk_nil 4 36979173 37812239433600 17 NB (by decide +kernel) rfl (by decide))

private theorem near748 : Good 4 406770903 415960461802000 17 NB :=
  (chkN_sound [] sk_nil 4 406770903 415960461802000 17 NB (by decide +kernel) rfl (by decide))

private theorem near749 : Good 2 5239123659 5556043680184320 81 NB :=
  (chkN_sound [] sk_nil 2 5239123659 5556043680184320 81 NB (by decide +kernel) rfl (by decide))

private theorem near750 : Good 2 8422388667 8889669888294912 129 NB :=
  (chkN_sound [] sk_nil 2 8422388667 8889669888294912 129 NB (by decide +kernel) rfl (by decide))

private theorem near751 : Good 2 10014021171 10556482992350208 153 NB :=
  (chkN_sound [] sk_nil 2 10014021171 10556482992350208 153 NB (by decide +kernel) rfl (by decide))

private theorem near752 : Good 2 10411929297 10973186268364032 159 NB :=
  (chkN_sound [] sk_nil 2 10411929297 10973186268364032 159 NB (by decide +kernel) rfl (by decide))

private theorem near753 : Good 2 10809837423 11389889544377856 165 NB :=
  (chkN_sound [] sk_nil 2 10809837423 11389889544377856 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near754 : Good 3 66318021 69450546002304 33 NB :=
  (good_split (chkN_sound [(2, 5239123659, 5556043680184320, 81), (2, 8422388667, 8889669888294912, 129), (2, 10014021171, 10556482992350208, 153), (2, 10411929297, 10973186268364032, 159), (2, 10809837423, 11389889544377856, 165)] (sk_cons near749 (sk_cons near750 (sk_cons near751 (sk_cons near752 (sk_cons near753 sk_nil))))) 3 66318021 69450546002304 33 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 66318021 69450546002304 165 NB (by decide +kernel) rfl (by decide)))

private theorem near755 : Good 2 10052528409 10556482992350208 129 NB :=
  (chkN_sound [] sk_nil 2 10052528409 10556482992350208 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near756 : Good 3 79153767 82472523377736 39 NB :=
  (good_split (chkN_sound [(2, 10052528409, 10556482992350208, 129)] (sk_cons near755 sk_nil) 3 79153767 82472523377736 39 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 79153767 82472523377736 137 NB (by decide +kernel) rfl (by decide)))

private theorem near757 : Good 4 2139291 2170329562572 17 NB :=
  (chkN_sound [(3, 66318021, 69450546002304, 33), (3, 79153767, 82472523377736, 39)] (sk_cons near754 (sk_cons near756 sk_nil)) 4 2139291 2170329562572 17 NB (by decide +kernel) rfl (by decide))

private theorem near758 : Good 4 258854211 264780206633784 17 NB :=
  (chkN_sound [] sk_nil 4 258854211 264780206633784 17 NB (by decide +kernel) rfl (by decide))

private theorem near759 : Good 4 2847396321 2912763133768505 17 NB :=
  (chkN_sound [] sk_nil 4 2847396321 2912763133768505 17 NB (by decide +kernel) rfl (by decide))

private theorem near760 : Good 4 19931774247 20390381837534040 17 NB :=
  (chkN_sound [] sk_nil 4 19931774247 20390381837534040 17 NB (by decide +kernel) rfl (by decide))

private theorem near761 : Good 4 104825259 106352347293804 17 NB :=
  (chkN_sound [] sk_nil 4 104825259 106352347293804 17 NB (by decide +kernel) rfl (by decide))

private theorem near762 : Good 4 12683856339 12974986369844088 17 NB :=
  (chkN_sound [] sk_nil 4 12683856339 12974986369844088 17 NB (by decide +kernel) rfl (by decide))

private theorem near763 : Good 4 733776813 744467205897600 17 NB :=
  (chkN_sound [] sk_nil 4 733776813 744467205897600 17 NB (by decide +kernel) rfl (by decide))

private theorem near764 : Good 2 2644257231 2808841933928064 165 NB :=
  (chkN_sound [] sk_nil 2 2644257231 2808841933928064 165 NB (by decide +kernel) rfl (by decide))

private theorem near765 : Good 2 3130930341 3322654482817344 195 NB :=
  (chkN_sound [] sk_nil 2 3130930341 3322654482817344 195 NB (by decide +kernel) rfl (by decide))

private theorem near766 : Good 2 3228264963 3425416992595200 201 NB :=
  (chkN_sound [] sk_nil 2 3228264963 3425416992595200 201 NB (by decide +kernel) rfl (by decide))

private theorem near767 : Good 2 3422934207 3630942012150912 213 NB :=
  (chkN_sound [] sk_nil 2 3422934207 3630942012150912 213 NB (by decide +kernel) rfl (by decide))

private theorem near768 : Good 2 3714938073 3939229541484480 231 NB :=
  (chkN_sound [] sk_nil 2 3714938073 3939229541484480 231 NB (by decide +kernel) rfl (by decide))

private theorem near769 : Good 2 4493615049 4761329619707328 279 NB :=
  (chkN_sound [] sk_nil 2 4493615049 4761329619707328 279 NB (by decide +kernel) rfl (by decide))

private theorem near770 : Good 2 4590949671 4864092129485184 285 NB :=
  (chkN_sound [] sk_nil 2 4590949671 4864092129485184 285 NB (by decide +kernel) rfl (by decide))

private theorem near771 : Good 2 4688284293 4966854639263040 291 NB :=
  (chkN_sound [] sk_nil 2 4688284293 4966854639263040 291 NB (by decide +kernel) rfl (by decide))

private theorem near772 : Good 2 5953634379 6302767266375168 369 NB :=
  (chkN_sound [] sk_nil 2 5953634379 6302767266375168 369 NB (by decide +kernel) rfl (by decide))

private theorem near773 : Good 2 6440307489 6816579815264448 399 NB :=
  (chkN_sound [] sk_nil 2 6440307489 6816579815264448 399 NB (by decide +kernel) rfl (by decide))

private theorem near774 : Good 2 6634976733 7022104834820160 411 NB :=
  (chkN_sound [] sk_nil 2 6634976733 7022104834820160 411 NB (by decide +kernel) rfl (by decide))

private theorem near775 : Good 2 6829645977 7227629854375872 423 NB :=
  (chkN_sound [] sk_nil 2 6829645977 7227629854375872 423 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near776 : Good 3 16222437 17127084962976 19 NB :=
  (good_split (chkN_sound [(2, 2644257231, 2808841933928064, 165), (2, 3130930341, 3322654482817344, 195), (2, 3228264963, 3425416992595200, 201), (2, 3422934207, 3630942012150912, 213), (2, 3714938073, 3939229541484480, 231), (2, 4493615049, 4761329619707328, 279), (2, 4590949671, 4864092129485184, 285), (2, 4688284293, 4966854639263040, 291)] (sk_cons near764 (sk_cons near765 (sk_cons near766 (sk_cons near767 (sk_cons near768 (sk_cons near769 (sk_cons near770 (sk_cons near771 sk_nil)))))))) 3 16222437 17127084962976 19 313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5953634379, 6302767266375168, 369), (2, 6440307489, 6816579815264448, 399), (2, 6634976733, 7022104834820160, 411), (2, 6829645977, 7227629854375872, 423)] (sk_cons near772 (sk_cons near773 (sk_cons near774 (sk_cons near775 sk_nil)))) 3 16222437 17127084962976 313 425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 16222437 17127084962976 425 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near777 : Good 2 71457309 75872428500480 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 71457309 75872428500480 69 1441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 71457309 75872428500480 1441 NB (by decide +kernel) rfl (by decide)))

private theorem near778 : Good 2 77856471 82567054544640 75 NB :=
  (chkN_sound [] sk_nil 2 77856471 82567054544640 75 NB (by decide +kernel) rfl (by decide))

private theorem near779 : Good 2 8447960367 8938441539960960 91 NB :=
  (chkN_sound [] sk_nil 2 8447960367 8938441539960960 91 NB (by decide +kernel) rfl (by decide))

private theorem near780 : Good 2 10879641927 11495788688830080 103 NB :=
  (chkN_sound [] sk_nil 2 10879641927 11495788688830080 103 NB (by decide +kernel) rfl (by decide))

private theorem near781 : Good 2 109852281 116040184765440 105 NB :=
  (chkN_sound [] sk_nil 2 109852281 116040184765440 105 NB (by decide +kernel) rfl (by decide))

private theorem near782 : Good 2 135448929 142818688942080 129 NB :=
  (chkN_sound [] sk_nil 2 135448929 142818688942080 129 NB (by decide +kernel) rfl (by decide))

private theorem near783 : Good 2 18302669847 19295028030276480 133 NB :=
  (chkN_sound [] sk_nil 2 18302669847 19295028030276480 133 NB (by decide +kernel) rfl (by decide))

private theorem near784 : Good 2 167444739 176291819162880 159 NB :=
  (chkN_sound [] sk_nil 2 167444739 176291819162880 159 NB (by decide +kernel) rfl (by decide))

private theorem near785 : Good 2 173843901 182986445207040 165 NB :=
  (chkN_sound [] sk_nil 2 173843901 182986445207040 165 NB (by decide +kernel) rfl (by decide))

private theorem near786 : Good 2 29744371503 31305187153499520 169 NB :=
  (chkN_sound [] sk_nil 2 29744371503 31305187153499520 169 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near787 : Good 3 1066527 1115771007360 21 NB :=
  (good_split (chkN_sound [(2, 71457309, 75872428500480, 69), (2, 77856471, 82567054544640, 75), (2, 8447960367, 8938441539960960, 91), (2, 10879641927, 11495788688830080, 103), (2, 109852281, 116040184765440, 105), (2, 135448929, 142818688942080, 129), (2, 18302669847, 19295028030276480, 133), (2, 167444739, 176291819162880, 159), (2, 173843901, 182986445207040, 165), (2, 29744371503, 31305187153499520, 169)] (sk_cons near777 (sk_cons near778 (sk_cons near779 (sk_cons near780 (sk_cons near781 (sk_cons near782 (sk_cons near783 (sk_cons near784 (sk_cons near785 (sk_cons near786 sk_nil)))))))))) 3 1066527 1115771007360 21 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1066527 1115771007360 169 NB (by decide +kernel) rfl (by decide)))

private theorem near788 : Good 2 1463443443 1554938475856896 33 NB :=
  (chkN_sound [] sk_nil 2 1463443443 1554938475856896 33 NB (by decide +kernel) rfl (by decide))

private theorem near789 : Good 3 47207853 48591827370528 31 NB :=
  (chkN_sound [(2, 1463443443, 1554938475856896, 33)] (sk_cons near788 sk_nil) 3 47207853 48591827370528 31 NB (by decide +kernel) rfl (by decide))

private theorem near790 : Good 3 1740123 1785233611776 33 NB :=
  (chkN_sound [] sk_nil 3 1740123 1785233611776 33 NB (by decide +kernel) rfl (by decide))

private theorem near791 : Good 4 56133 55788550368 17 NB :=
  (chkN_sound [(3, 16222437, 17127084962976, 19), (3, 1066527, 1115771007360, 21), (3, 47207853, 48591827370528, 31), (3, 1740123, 1785233611776, 33)] (sk_cons near776 (sk_cons near787 (sk_cons near789 (sk_cons near790 sk_nil)))) 4 56133 55788550368 17 NB (by decide +kernel) rfl (by decide))

private theorem near792 : Good 3 210554883 217798500636672 33 NB :=
  (chkN_sound [] sk_nil 3 210554883 217798500636672 33 NB (by decide +kernel) rfl (by decide))

private theorem near793 : Good 4 6792093 6806203144896 17 NB :=
  (chkN_sound [(3, 210554883, 217798500636672, 33)] (sk_cons near792 sk_nil) 4 6792093 6806203144896 17 NB (by decide +kernel) rfl (by decide))

private theorem near794 : Good 3 3511512081 3593898414706560 49 NB :=
  (chkN_sound [] sk_nil 3 3511512081 3593898414706560 49 NB (by decide +kernel) rfl (by decide))

private theorem near795 : Good 4 74713023 74872883639720 17 NB :=
  (chkN_sound [(3, 3511512081, 3593898414706560, 49)] (sk_cons near794 sk_nil) 4 74713023 74872883639720 17 NB (by decide +kernel) rfl (by decide))

private theorem near796 : Good 4 9040275783 9059674708956488 17 NB :=
  (chkN_sound [] sk_nil 4 9040275783 9059674708956488 17 NB (by decide +kernel) rfl (by decide))

private theorem near797 : Good 4 522991161 533469295933005 17 NB :=
  (chkN_sound [] sk_nil 4 522991161 533469295933005 17 NB (by decide +kernel) rfl (by decide))

private theorem near798 : Good 2 8782400781 9283214781235200 105 NB :=
  (chkN_sound [] sk_nil 2 8782400781 9283214781235200 105 NB (by decide +kernel) rfl (by decide))

private theorem near799 : Good 2 10828785429 11425495115366400 129 NB :=
  (chkN_sound [] sk_nil 2 10828785429 11425495115366400 129 NB (by decide +kernel) rfl (by decide))

private theorem near800 : Good 2 12875170077 13567775449497600 153 NB :=
  (chkN_sound [] sk_nil 2 12875170077 13567775449497600 153 NB (by decide +kernel) rfl (by decide))

private theorem near801 : Good 2 13386766239 14103345533030400 159 NB :=
  (chkN_sound [] sk_nil 2 13386766239 14103345533030400 159 NB (by decide +kernel) rfl (by decide))

private theorem near802 : Good 2 13898362401 14638915616563200 165 NB :=
  (chkN_sound [] sk_nil 2 13898362401 14638915616563200 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near803 : Good 3 85266027 89261680588800 33 NB :=
  (good_split (chkN_sound [(2, 8782400781, 9283214781235200, 105), (2, 10828785429, 11425495115366400, 129), (2, 12875170077, 13567775449497600, 153), (2, 13386766239, 14103345533030400, 159), (2, 13898362401, 14638915616563200, 165)] (sk_cons near798 (sk_cons near799 (sk_cons near800 (sk_cons near801 (sk_cons near802 sk_nil))))) 3 85266027 89261680588800 33 197 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 85266027 89261680588800 197 NB (by decide +kernel) rfl (by decide)))

private theorem near804 : Good 3 101769129 105998245699200 39 NB :=
  (chkN_sound [] sk_nil 3 101769129 105998245699200 39 NB (by decide +kernel) rfl (by decide))

private theorem near805 : Good 4 2750517 2789427518400 17 NB :=
  (chkN_sound [(3, 85266027, 89261680588800, 33), (3, 101769129, 105998245699200, 39)] (sk_cons near803 (sk_cons near804 sk_nil)) 4 2750517 2789427518400 17 NB (by decide +kernel) rfl (by decide))

private theorem near806 : Good 4 332812557 340310157244800 17 NB :=
  (chkN_sound [] sk_nil 4 332812557 340310157244800 17 NB (by decide +kernel) rfl (by decide))

private theorem near807 : Good 4 3660938127 3743644181986000 17 NB :=
  (chkN_sound [] sk_nil 4 3660938127 3743644181986000 17 NB (by decide +kernel) rfl (by decide))

private theorem near808 : Good 3 1405514187 1445439498622104 75 NB :=
  (chkN_sound [] sk_nil 3 1405514187 1445439498622104 75 NB (by decide +kernel) rfl (by decide))

private theorem near809 : Good 3 1521035901 1562637295807680 81 NB :=
  (chkN_sound [] sk_nil 3 1521035901 1562637295807680 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near810 : Good 4 19253619 19532966197596 17 NB :=
  (good_split (chkN_sound [(3, 1405514187, 1445439498622104, 75), (3, 1521035901, 1562637295807680, 81)] (sk_cons near808 (sk_cons near809 sk_nil)) 4 19253619 19532966197596 17 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 19253619 19532966197596 83 NB (by decide +kernel) rfl (by decide)))

private theorem near811 : Good 4 2329687899 2383021876106712 17 NB :=
  (chkN_sound [] sk_nil 4 2329687899 2383021876106712 17 NB (by decide +kernel) rfl (by decide))

private theorem near812 : Good 4 943427331 957171132232572 17 NB :=
  (chkN_sound [] sk_nil 4 943427331 957171132232572 17 NB (by decide +kernel) rfl (by decide))

private theorem near813 : Good 4 6603991317 6700204899196800 17 NB :=
  (chkN_sound [] sk_nil 4 6603991317 6700204899196800 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near814 : Good 2 643115781 682851857026560 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 643115781 682851857026560 69 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 643115781 682851857026560 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near815 : Good 2 700708239 743103491470080 75 NB :=
  (chkN_sound [] sk_nil 2 700708239 743103491470080 75 NB (by decide +kernel) rfl (by decide))

private theorem near816 : Good 2 1507002651 1586626373679360 159 NB :=
  (chkN_sound [] sk_nil 2 1507002651 1586626373679360 159 NB (by decide +kernel) rfl (by decide))

private theorem near817 : Good 2 1564595109 1646878008122880 165 NB :=
  (chkN_sound [] sk_nil 2 1564595109 1646878008122880 165 NB (by decide +kernel) rfl (by decide))

private theorem near818 : Good 3 9598743 10041939073920 21 NB :=
  (chkN_sound [(2, 643115781, 682851857026560, 69), (2, 700708239, 743103491470080, 75), (2, 1507002651, 1586626373679360, 159), (2, 1564595109, 1646878008122880, 165)] (sk_cons near814 (sk_cons near815 (sk_cons near816 (sk_cons near817 sk_nil)))) 3 9598743 10041939073920 21 NB (by decide +kernel) rfl (by decide))

private theorem near819 : Good 3 424870677 437326446669216 31 NB :=
  (chkN_sound [] sk_nil 3 424870677 437326446669216 31 NB (by decide +kernel) rfl (by decide))

private theorem near820 : Good 3 15661107 16067102518272 33 NB :=
  (chkN_sound [] sk_nil 3 15661107 16067102518272 33 NB (by decide +kernel) rfl (by decide))

private theorem near821 : Good 4 505197 502096953696 17 NB :=
  (chkN_sound [(3, 9598743, 10041939073920, 21), (3, 424870677, 437326446669216, 31), (3, 15661107, 16067102518272, 33)] (sk_cons near818 (sk_cons near819 (sk_cons near820 sk_nil))) 4 505197 502096953696 17 NB (by decide +kernel) rfl (by decide))

private theorem near822 : Good 4 61128837 61255828350912 17 NB :=
  (chkN_sound [] sk_nil 4 61128837 61255828350912 17 NB (by decide +kernel) rfl (by decide))

private theorem near823 : Good 4 672417207 673855953272840 17 NB :=
  (chkN_sound [] sk_nil 4 672417207 673855953272840 17 NB (by decide +kernel) rfl (by decide))

private theorem near824 : Good 4 4706920449 4801223667068985 17 NB :=
  (chkN_sound [] sk_nil 4 4706920449 4801223667068985 17 NB (by decide +kernel) rfl (by decide))

private theorem near825 : Good 4 24754653 25104847684800 17 NB :=
  (chkN_sound [] sk_nil 4 24754653 25104847684800 17 NB (by decide +kernel) rfl (by decide))

private theorem near826 : Good 4 2995313013 3062791417545600 17 NB :=
  (chkN_sound [] sk_nil 4 2995313013 3062791417545600 17 NB (by decide +kernel) rfl (by decide))

private theorem near827 : Good 4 173282571 175796695912812 17 NB :=
  (chkN_sound [] sk_nil 4 173282571 175796695912812 17 NB (by decide +kernel) rfl (by decide))

private theorem near828 : Good 4 20967191091 21447196901363064 17 NB :=
  (chkN_sound [] sk_nil 4 20967191091 21447196901363064 17 NB (by decide +kernel) rfl (by decide))

private theorem near829 : Good 4 8490845979 8614540196681484 17 NB :=
  (chkN_sound [] sk_nil 4 8490845979 8614540196681484 17 NB (by decide +kernel) rfl (by decide))

private theorem near830 : Good 2 2102124717 2229310474552320 75 NB :=
  (chkN_sound [] sk_nil 2 2102124717 2229310474552320 75 NB (by decide +kernel) rfl (by decide))

private theorem near831 : Good 3 28796229 30125817223680 21 NB :=
  (chkN_sound [(2, 2102124717, 2229310474552320, 75)] (sk_cons near830 sk_nil) 3 28796229 30125817223680 21 NB (by decide +kernel) rfl (by decide))

private theorem near832 : Good 3 56076867 57239052724992 39 NB :=
  (chkN_sound [] sk_nil 3 56076867 57239052724992 39 NB (by decide +kernel) rfl (by decide))

private theorem near833 : Good 3 3347940519 3399698473692288 49 NB :=
  (chkN_sound [] sk_nil 3 3347940519 3399698473692288 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near834 : Good 4 1515591 1506290861184 17 NB :=
  (good_split (chkN_sound [(3, 28796229, 30125817223680, 21), (3, 56076867, 57239052724992, 39), (3, 3347940519, 3399698473692288, 49)] (sk_cons near831 (sk_cons near832 (sk_cons near833 sk_nil))) 4 1515591 1506290861184 17 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1515591 1506290861184 49 NB (by decide +kernel) rfl (by decide)))

private theorem near835 : Good 4 183386511 183767485064448 17 NB :=
  (chkN_sound [] sk_nil 4 183386511 183767485064448 17 NB (by decide +kernel) rfl (by decide))

private theorem near836 : Good 4 2017251621 2021567859947360 17 NB :=
  (chkN_sound [] sk_nil 4 2017251621 2021567859947360 17 NB (by decide +kernel) rfl (by decide))

private theorem near837 : Good 4 14120761347 14403671002124940 17 NB :=
  (chkN_sound [] sk_nil 4 14120761347 14403671002124940 17 NB (by decide +kernel) rfl (by decide))

private theorem near838 : Good 4 74263959 75314543059200 17 NB :=
  (chkN_sound [] sk_nil 4 74263959 75314543059200 17 NB (by decide +kernel) rfl (by decide))

private theorem near839 : Good 4 8985939039 9188374253222400 17 NB :=
  (chkN_sound [] sk_nil 4 8985939039 9188374253222400 17 NB (by decide +kernel) rfl (by decide))

private theorem near840 : Good 4 519847713 527390087772048 17 NB :=
  (chkN_sound [] sk_nil 4 519847713 527390087772048 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near841 : Good 3 86388687 90377451672960 21 NB :=
  (good_split (chkN_sound [] sk_nil 3 86388687 90377451672960 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 86388687 90377451672960 81 NB (by decide +kernel) rfl (by decide)))

private theorem near842 : Good 4 4546773 4518872583648 17 NB :=
  (chkN_sound [(3, 86388687, 90377451672960, 21)] (sk_cons near841 sk_nil) 4 4546773 4518872583648 17 NB (by decide +kernel) rfl (by decide))

private theorem near843 : Good 4 550159533 551302455205056 17 NB :=
  (chkN_sound [] sk_nil 4 550159533 551302455205056 17 NB (by decide +kernel) rfl (by decide))

private theorem near844 : Good 4 6051754863 6064703579970920 17 NB :=
  (chkN_sound [] sk_nil 4 6051754863 6064703579970920 17 NB (by decide +kernel) rfl (by decide))

private theorem near845 : Good 4 222791877 225943629182400 17 NB :=
  (chkN_sound [] sk_nil 4 222791877 225943629182400 17 NB (by decide +kernel) rfl (by decide))

private theorem near846 : Good 4 1559543139 1582170263349756 17 NB :=
  (chkN_sound [] sk_nil 4 1559543139 1582170263349756 17 NB (by decide +kernel) rfl (by decide))

private theorem near847 : Good 4 122762871 122009559759744 17 NB :=
  (chkN_sound [] sk_nil 4 122762871 122009559759744 17 NB (by decide +kernel) rfl (by decide))

private theorem near848 : Good 4 14854307391 14885166290688768 17 NB :=
  (chkN_sound [] sk_nil 4 14854307391 14885166290688768 17 NB (by decide +kernel) rfl (by decide))

private theorem near849 : Good 4 6015380679 6100477987987200 17 NB :=
  (chkN_sound [] sk_nil 4 6015380679 6100477987987200 17 NB (by decide +kernel) rfl (by decide))

private theorem near850 : Good 4 368288613 366028679279328 17 NB :=
  (chkN_sound [] sk_nil 4 368288613 366028679279328 17 NB (by decide +kernel) rfl (by decide))

private theorem near851 : Good 4 18046142037 18301433963966400 17 NB :=
  (chkN_sound [] sk_nil 4 18046142037 18301433963966400 17 NB (by decide +kernel) rfl (by decide))

private theorem near852 : Good 4 1104865839 1098086037838080 17 NB :=
  (chkN_sound [] sk_nil 4 1104865839 1098086037838080 17 NB (by decide +kernel) rfl (by decide))

private theorem near853 : Good 4 3314597517 3294258113514336 17 NB :=
  (chkN_sound [] sk_nil 4 3314597517 3294258113514336 17 NB (by decide +kernel) rfl (by decide))


/- Increase the exponents of 7 and 3 without losing the central interval.
   Divisors of 9 represent every residue modulo 7, and divisors of 7
   represent every residue modulo 3. -/

private lemma twice_pow {p : ℕ} (h : 2 ≤ p) (e : ℕ) : sigmaPE p e ≤ 2 * p ^ e := by
  have := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 2) h e
  simpa [Nat.mul_comm] using this.le

private lemma sig_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (i j : ℕ) :
    ∑ d ∈ (p ^ i * q ^ j).divisors, d ≤ 4 * (p ^ i * q ^ j) := by
  rw [sig_mul_pow hq (not_dvd_pow hq hp hne.symm), sum_divisors_prime_pow_eq_sigmaPE hp]
  exact (Nat.mul_le_mul (twice_pow hp.two_le i) (twice_pow hq.two_le j)).trans_eq (by ring)

private lemma low_lift {m p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp7 : p ≤ 7)
    (hnd : ¬ p ∣ m) (hm : 0 < m) (hk : 7 ≤ p ^ k) (hb : 40920957 ∣ m * p ^ k)
    (hs : ∑ d ∈ m.divisors, d ≤ 4 * m) (hc : Cov (m * p ^ k))
    (hr : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % p = c) :
    Cov (m * p ^ (k + 1)) := by
  refine cov_lift hp hnd hm 13 hc hr ?_ ?_
  · intro t ht hu
    obtain ⟨T,hT,hs⟩ := base_facts t ht (by omega)
    exact ⟨T, hT.trans (prop_mono (hb.trans ⟨p, by rw [pow_succ, mul_assoc]⟩) (by positivity)), hs⟩
  · have h3 := three_le_prop ((by decide : 3 ∣ 40920957).trans hb) (by positivity)
    have hsize := Nat.le_of_dvd (by positivity) hb
    have hbound := Nat.mul_le_mul_left m hk
    rw [Nat.mul_comm m 7] at hbound
    refine le_trans ?_ (Nat.mul_le_mul_right _ hp3)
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

private lemma residues3 {m : ℕ} (hm : 0 < m) (hd : 7 ∣ m) :
    ∀ c, c < 3 → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % 3 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, Finset.empty_subset _, by decide⟩
  · exact ⟨{1}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,7}, subset_of_dvd hm hd (by decide), by decide⟩

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (531441 * (7 * 11 ^ b)) := by
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
  rw [← mul_assoc]
  exact cov11 j

private lemma base_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 40920957 ∣ 531441 * (7 ^ a * 11 ^ b) := by
  exact Nat.mul_dvd_mul_left 531441 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 11 hb))

private lemma cov7 {b : ℕ} (hb : 1 ≤ b) : ∀ k, Cov (531441 * 11 ^ b * 7 ^ (k + 1))
  | 0 => by simpa [mul_assoc, mul_left_comm, mul_comm] using covM0 hb
  | k + 1 => by
    have hn : ¬ 7 ∣ 531441 * 11 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 531441) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (by decide) (by decide) (by decide) hn (by positivity)
      (pow_ge_self (by decide) (Nat.succ_pos k)) ?_ ?_ (cov7 hb k) ?_
    · rw [show 531441 * 11 ^ b * 7 ^ (k + 1) = 531441 * (7 ^ (k + 1) * 11 ^ b) by ring]
      exact base_dvd (Nat.succ_pos k) hb
    · exact sig_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 11) (by decide) 12 b
    · exact residues7 (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 531441) _)

private lemma cov3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ k, Cov (7 ^ a * 11 ^ b * 3 ^ (12 + k))
  | 0 => by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a-1, by omega⟩
    rw [show 7 ^ (j+1) * 11 ^ b * 3 ^ (12+0) = 531441 * 11 ^ b * 7 ^ (j+1) by ring]
    exact cov7 hb j
  | k + 1 => by
    have hn : ¬ 3 ∣ 7 ^ a * 11 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h with h | h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (k := 12 + k) (by decide) (by decide) (by decide) hn (by positivity) ?_ ?_
      (sig_pair (by decide) (by decide) (by decide) _ _) (cov3 ha hb k) ?_
    · exact (by decide : 7 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [show 7 ^ a * 11 ^ b * 3 ^ (12 + k) = 531441 * (7 ^ a * 11 ^ b) * 3 ^ k by ring]
      exact dvd_mul_of_dvd_left (base_dvd ha hb) _
    · exact residues3 (by positivity) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 7 ha) _)



/- A seed records both certificates for a single triple of exponents. -/
private def Seed (t a b : ℕ) : Prop :=
  let u := 3 ^ t * (7 ^ a * 11 ^ b)
  let s := sigmaPE 3 (12 + t) * sigmaPE 7 a * sigmaPE 11 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {t a b u s : ℕ} (hu : 3 ^ t * (7 ^ a * 11 ^ b) = u)
    (hs : sigmaPE 3 (12 + t) * sigmaPE 7 a * sigmaPE 11 b = s) (hinv : 990000 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed t a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl le_rfl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private def size (t a b : ℕ) := 531441 * (3 ^ t * (7 ^ a * 11 ^ b)) * 17 ^ 4

private lemma size_mono {t a b k i j : ℕ} (ht : k ≤ t) (ha : i ≤ a) (hb : j ≤ b) :
    size k i j ≤ size t a b :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ht) (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb))))

private theorem seed_0_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 1 b < NB) : Seed 0 1 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 1 10))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 77) (s := 76527456) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near90 (by decide +kernel)
  · exact seed_of_checks (u := 847) (s := 848179304) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9317) (s := 9336349632) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near114 (by decide +kernel)
  · exact seed_of_checks (u := 102487) (s := 102706223240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near170 (by decide +kernel)
  · exact seed_of_checks (u := 1127357) (s := 1129774832928) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12400927) (s := 12427529539496) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near175 (by decide +kernel)
  · exact seed_of_checks (u := 136410197) (s := 136702831311744) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near176 (by decide +kernel)
  · exact seed_of_checks (u := 1500512167) (s := 1503731150806472) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 16505633837) (s := 16541042665248480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near177 (by decide +kernel)

private theorem seed_0_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 2 b < NB) : Seed 0 2 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 2 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 539) (s := 545258124) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5929) (s := 6043277541) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 65219) (s := 66521491128) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 717409) (s := 731781840585) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near186 (by decide +kernel)
  · exact seed_of_checks (u := 7891499) (s := 8049645684612) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 86806489) (s := 88546147968909) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near187 (by decide +kernel)
  · exact seed_of_checks (u := 954871379) (s := 974007673096176) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 10503585169) (s := 10714084449496113) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 3 b < NB) : Seed 0 3 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 3 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3773) (s := 3826372800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near231 (by decide +kernel)
  · exact seed_of_checks (u := 41503) (s := 42408965200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 456533) (s := 466817481600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near254 (by decide +kernel)
  · exact seed_of_checks (u := 5021863) (s := 5135311162000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near267 (by decide +kernel)
  · exact seed_of_checks (u := 55240493) (s := 56488741646400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 607645423) (s := 621376476974800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near268 (by decide +kernel)
  · exact seed_of_checks (u := 6684099653) (s := 6835141565587200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near269 (by decide +kernel)

private theorem seed_0_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 4 b < NB) : Seed 0 4 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 4 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 26411) (s := 26794175532) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near300 (by decide +kernel)
  · exact seed_of_checks (u := 290521) (s := 296968778813) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3195731) (s := 3268889414904) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near305 (by decide +kernel)
  · exact seed_of_checks (u := 35153041) (s := 35960016411905) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near306 (by decide +kernel)
  · exact seed_of_checks (u := 386683451) (s := 395562413378916) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4253517961) (s := 4351188780016037) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near307 (by decide +kernel)

private theorem seed_0_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 5 b < NB) : Seed 0 5 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 5 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 184877) (s := 187568794656) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2033647) (s := 2078887474104) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 22370117) (s := 22883392948032) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 246071287) (s := 251732953161240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near308 (by decide +kernel)
  · exact seed_of_checks (u := 2706784157) (s := 2769078115506528) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 6 b < NB) : Seed 0 6 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 6 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1294139) (s := 1312991128524) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near316 (by decide +kernel)
  · exact seed_of_checks (u := 14235529) (s := 14552318341141) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 156590819) (s := 160184917679928) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near317 (by decide +kernel)
  · exact seed_of_checks (u := 1722499009) (s := 1762143510406585) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near318 (by decide +kernel)
  · exact seed_of_checks (u := 18947489099) (s := 19383688030399812) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 7 b < NB) : Seed 0 7 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 7 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 9058973) (s := 9190947465600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near321 (by decide +kernel)
  · exact seed_of_checks (u := 99648703) (s := 101866334410400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1096135733) (s := 1121295590803200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near322 (by decide +kernel)
  · exact seed_of_checks (u := 12057493063) (s := 12335017411124000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near323 (by decide +kernel)

private theorem seed_0_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 8 b < NB) : Seed 0 8 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 8 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 63412811) (s := 64336641825132) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 697540921) (s := 713064446895213) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7672950131) (s := 7849070302666104) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 9 b < NB) : Seed 0 9 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 9 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 443889677) (s := 450356502341856) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4882786447) (s := 4991451234288904) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 10 b < NB) : Seed 0 10 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 10 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3107227739) (s := 3152495525958924) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near324 (by decide +kernel)

private theorem seed_0_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 11 b < NB) : Seed 0 11 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 11 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 21750594173) (s := 22067468691278400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 0 a b < NB) : Seed 0 a b := by
  have hmax : a ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 12 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_0_1 hb h
  · exact seed_0_2 hb h
  · exact seed_0_3 hb h
  · exact seed_0_4 hb h
  · exact seed_0_5 hb h
  · exact seed_0_6 hb h
  · exact seed_0_7 hb h
  · exact seed_0_8 hb h
  · exact seed_0_9 hb h
  · exact seed_0_10 hb h
  · exact seed_0_11 hb h

private theorem seed_1_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 1 b < NB) : Seed 1 1 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 1 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 231) (s := 229582464) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near399 (by decide +kernel)
  · exact seed_of_checks (u := 2541) (s := 2544538976) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 27951) (s := 28009060608) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near419 (by decide +kernel)
  · exact seed_of_checks (u := 307461) (s := 308118798560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near471 (by decide +kernel)
  · exact seed_of_checks (u := 3382071) (s := 3389325916032) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 37202781) (s := 37282604208224) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near474 (by decide +kernel)
  · exact seed_of_checks (u := 409230591) (s := 410108665422336) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near475 (by decide +kernel)
  · exact seed_of_checks (u := 4501536501) (s := 4511195338777568) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_1_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 2 b < NB) : Seed 1 2 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 2 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1617) (s := 1635775056) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 17787) (s := 18129840204) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 195657) (s := 199564556832) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2152227) (s := 2195346439740) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near486 (by decide +kernel)
  · exact seed_of_checks (u := 23674497) (s := 24148947151728) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 260419467) (s := 265638554983596) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near487 (by decide +kernel)
  · exact seed_of_checks (u := 2864614137) (s := 2922024241134144) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_1_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 3 b < NB) : Seed 1 3 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 3 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 11319) (s := 11479123200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near517 (by decide +kernel)
  · exact seed_of_checks (u := 124509) (s := 127226948800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1369599) (s := 1400453030400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near535 (by decide +kernel)
  · exact seed_of_checks (u := 15065589) (s := 15405939928000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near540 (by decide +kernel)
  · exact seed_of_checks (u := 165721479) (s := 169466295801600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1822936269) (s := 1864130210411200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near541 (by decide +kernel)
  · exact seed_of_checks (u := 20052298959) (s := 20505433271116800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near542 (by decide +kernel)

private theorem seed_1_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 4 b < NB) : Seed 1 4 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 4 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 79233) (s := 80382560208) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near572 (by decide +kernel)
  · exact seed_of_checks (u := 871563) (s := 890906708972) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9587193) (s := 9806672345376) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near573 (by decide +kernel)
  · exact seed_of_checks (u := 105459123) (s := 107880094345820) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near574 (by decide +kernel)
  · exact seed_of_checks (u := 1160050353) (s := 1186687736350704) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12760553883) (s := 13053571798404428) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near575 (by decide +kernel)

private theorem seed_1_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 5 b < NB) : Seed 1 5 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 5 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 554631) (s := 562706619264) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6100941) (s := 6236665030176) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 67110351) (s := 68650207550208) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 738213861) (s := 755199175270560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near576 (by decide +kernel)
  · exact seed_of_checks (u := 8120352471) (s := 8307237820194432) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_1_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 6 b < NB) : Seed 1 6 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 6 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3882417) (s := 3938975032656) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near582 (by decide +kernel)
  · exact seed_of_checks (u := 42706587) (s := 43656973278604) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 469772457) (s := 480554953984032) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near583 (by decide +kernel)
  · exact seed_of_checks (u := 5167497027) (s := 5286432741743740) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near584 (by decide +kernel)

private theorem seed_1_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 7 b < NB) : Seed 1 7 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 7 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 27176919) (s := 27572853926400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near585 (by decide +kernel)
  · exact seed_of_checks (u := 298946109) (s := 305599131017600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3288407199) (s := 3363888179020800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near586 (by decide +kernel)

private theorem seed_1_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 8 b < NB) : Seed 1 8 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 8 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 190238433) (s := 193010006182608) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2092622763) (s := 2139194235190572) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_1_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 9 b < NB) : Seed 1 9 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 9 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1331669031) (s := 1351070071976064) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 14648359341) (s := 14974359964401376) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_1_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 10 b < NB) : Seed 1 10 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 10 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 9321683217) (s := 9457490532530256) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near587 (by decide +kernel)

private theorem seed_1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 1 a b < NB) : Seed 1 a b := by
  have hmax : a ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 11 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_1_1 hb h
  · exact seed_1_2 hb h
  · exact seed_1_3 hb h
  · exact seed_1_4 hb h
  · exact seed_1_5 hb h
  · exact seed_1_6 hb h
  · exact seed_1_7 hb h
  · exact seed_1_8 hb h
  · exact seed_1_9 hb h
  · exact seed_1_10 hb h

private theorem seed_2_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 1 b < NB) : Seed 2 1 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 1 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 693) (s := 688747488) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7623) (s := 7633617992) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 83853) (s := 84027193536) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 922383) (s := 924356524520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 10146213) (s := 10167979165344) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 111608343) (s := 111847828214408) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1227691773) (s := 1230326167754112) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 13504609503) (s := 13533587902690856) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 2 b < NB) : Seed 2 2 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 2 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4851) (s := 4907325852) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 53361) (s := 54389528193) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 586971) (s := 598693753944) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6456681) (s := 6586040237205) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 71023491) (s := 72446851553076) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 781258401) (s := 796915776027657) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8593842411) (s := 8766073945248048) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 3 b < NB) : Seed 2 3 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 3 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 33957) (s := 34437374400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 373527) (s := 381680899600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4108797) (s := 4201359676800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 45196767) (s := 46217826226000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 497164437) (s := 508398958267200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5468808807) (s := 5592391410720400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 4 b < NB) : Seed 2 4 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 4 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 237699) (s := 241147714236) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2614689) (s := 2672720499449) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 28761579) (s := 29420021136792) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 316377369) (s := 323640328147565) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3480151059) (s := 3560063705266068) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 5 b < NB) : Seed 2 5 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 5 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1663893) (s := 1688120093088) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 18302823) (s := 18709997698392) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 201331053) (s := 205950651356736) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2214641583) (s := 2265597841598520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 6 b < NB) : Seed 2 6 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 6 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 11647251) (s := 11816926745052) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 128119761) (s := 130970938090993) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1409317371) (s := 1441665062896344) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 15502491081) (s := 15859300435755205) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 7 b < NB) : Seed 2 7 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 7 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 81530757) (s := 82718573308800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 896838327) (s := 916797520839200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9865221597) (s := 10091665943673600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 8 b < NB) : Seed 2 8 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 8 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 570715299) (s := 579030099255036) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6277868289) (s := 6417583600076649) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 9 b < NB) : Seed 2 9 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 9 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3995007093) (s := 4053210780878688) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 2 a b < NB) : Seed 2 a b := by
  have hmax : a ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 10 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_2_1 hb h
  · exact seed_2_2 hb h
  · exact seed_2_3 hb h
  · exact seed_2_4 hb h
  · exact seed_2_5 hb h
  · exact seed_2_6 hb h
  · exact seed_2_7 hb h
  · exact seed_2_8 hb h
  · exact seed_2_9 hb h

private theorem seed_3_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 1 b < NB) : Seed 3 1 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 1 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2079) (s := 2066242560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near608 (by decide +kernel)
  · exact seed_of_checks (u := 22869) (s := 22900855040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 251559) (s := 252081592320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near618 (by decide +kernel)
  · exact seed_of_checks (u := 2767149) (s := 2773069702400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near641 (by decide +kernel)
  · exact seed_of_checks (u := 30438639) (s := 30503938913280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 334825029) (s := 335543500232960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near642 (by decide +kernel)
  · exact seed_of_checks (u := 3683075319) (s := 3690978674749440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near643 (by decide +kernel)

private theorem seed_3_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 2 b < NB) : Seed 3 2 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 2 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 14553) (s := 14721978240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 160083) (s := 163168592160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1760913) (s := 1796081345280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 19370043) (s := 19758121629600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near644 (by decide +kernel)
  · exact seed_of_checks (u := 213070473) (s := 217340564757120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2343775203) (s := 2390747439159840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near645 (by decide +kernel)

private theorem seed_3_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 3 b < NB) : Seed 3 3 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 3 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 101871) (s := 103312128000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near663 (by decide +kernel)
  · exact seed_of_checks (u := 1120581) (s := 1145042752000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12326391) (s := 12604079616000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near664 (by decide +kernel)
  · exact seed_of_checks (u := 135590301) (s := 138653485120000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near665 (by decide +kernel)
  · exact seed_of_checks (u := 1491493311) (s := 1525196945664000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 16406426421) (s := 16777175011648000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near666 (by decide +kernel)

private theorem seed_3_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 4 b < NB) : Seed 3 4 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 4 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 713097) (s := 723443176320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near674 (by decide +kernel)
  · exact seed_of_checks (u := 7844067) (s := 8018161870880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 86284737) (s := 88260067511040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near675 (by decide +kernel)
  · exact seed_of_checks (u := 949132107) (s := 970921029552800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near676 (by decide +kernel)
  · exact seed_of_checks (u := 10440453177) (s := 10680191612012160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 5 b < NB) : Seed 3 5 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 5 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4991679) (s := 5064360514560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 54908469) (s := 56129995703040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 603993159) (s := 617851982776320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6643924749) (s := 6796793840582400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near677 (by decide +kernel)

private theorem seed_3_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 6 b < NB) : Seed 3 6 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 6 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 34941753) (s := 35450781882240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near678 (by decide +kernel)
  · exact seed_of_checks (u := 384359283) (s := 392912832528160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4227952113) (s := 4324995389633280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near679 (by decide +kernel)

private theorem seed_3_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 7 b < NB) : Seed 3 7 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 7 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 244592271) (s := 248155731456000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near680 (by decide +kernel)
  · exact seed_of_checks (u := 2690514981) (s := 2750392690304000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 8 b < NB) : Seed 3 8 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 8 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1712145897) (s := 1737090378472320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 18833604867) (s := 19252751694734880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 9 b < NB) : Seed 3 9 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 9 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 11985021279) (s := 12159632907586560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 3 a b < NB) : Seed 3 a b := by
  have hmax : a ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 10 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_3_1 hb h
  · exact seed_3_2 hb h
  · exact seed_3_3 hb h
  · exact seed_3_4 hb h
  · exact seed_3_5 hb h
  · exact seed_3_6 hb h
  · exact seed_3_7 hb h
  · exact seed_3_8 hb h
  · exact seed_3_9 hb h

private theorem seed_4_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 1 b < NB) : Seed 4 1 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 1 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 6237) (s := 6198727776) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near710 (by decide +kernel)
  · exact seed_of_checks (u := 68607) (s := 68702566184) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 754677) (s := 756244788672) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near724 (by decide +kernel)
  · exact seed_of_checks (u := 8301447) (s := 8319209236040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near729 (by decide +kernel)
  · exact seed_of_checks (u := 91315917) (s := 91511818157088) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1004475087) (s := 1006630516288616) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near730 (by decide +kernel)
  · exact seed_of_checks (u := 11049225957) (s := 11072936195735424) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near731 (by decide +kernel)

private theorem seed_4_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 2 b < NB) : Seed 4 2 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 2 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 43659) (s := 44165935404) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 480249) (s := 489505784061) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5282739) (s := 5388244119288) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 58110129) (s := 59274365806785) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near732 (by decide +kernel)
  · exact seed_of_checks (u := 639211419) (s := 652021704369252) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7031325609) (s := 7172242428556389) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near733 (by decide +kernel)

private theorem seed_4_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 3 b < NB) : Seed 4 3 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 3 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 305613) (s := 309936388800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near746 (by decide +kernel)
  · exact seed_of_checks (u := 3361743) (s := 3435128309200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 36979173) (s := 37812239433600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near747 (by decide +kernel)
  · exact seed_of_checks (u := 406770903) (s := 415960461802000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near748 (by decide +kernel)
  · exact seed_of_checks (u := 4474479933) (s := 4575590907854400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 4 b < NB) : Seed 4 4 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 4 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2139291) (s := 2170329562572) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near757 (by decide +kernel)
  · exact seed_of_checks (u := 23532201) (s := 24054485985173) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 258854211) (s := 264780206633784) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near758 (by decide +kernel)
  · exact seed_of_checks (u := 2847396321) (s := 2912763133768505) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near759 (by decide +kernel)

private theorem seed_4_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 5 b < NB) : Seed 4 5 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 5 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 14975037) (s := 15193081778976) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 164725407) (s := 168389989716984) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1811979477) (s := 1853555977035072) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 19931774247) (s := 20390381837534040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near760 (by decide +kernel)

private theorem seed_4_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 6 b < NB) : Seed 4 6 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 6 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 104825259) (s := 106352347293804) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near761 (by decide +kernel)
  · exact seed_of_checks (u := 1153077849) (s := 1178738515839661) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12683856339) (s := 12974986369844088) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near762 (by decide +kernel)

private theorem seed_4_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 7 b < NB) : Seed 4 7 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 7 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 733776813) (s := 744467205897600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near763 (by decide +kernel)
  · exact seed_of_checks (u := 8071544943) (s := 8251178198698400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 8 b < NB) : Seed 4 8 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 8 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 5136437691) (s := 5211271216124172) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 4 a b < NB) : Seed 4 a b := by
  have hmax : a ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 9 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_4_1 hb h
  · exact seed_4_2 hb h
  · exact seed_4_3 hb h
  · exact seed_4_4 hb h
  · exact seed_4_5 hb h
  · exact seed_4_6 hb h
  · exact seed_4_7 hb h
  · exact seed_4_8 hb h

private theorem seed_5_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 1 b < NB) : Seed 5 1 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 1 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 18711) (s := 18596183424) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 205821) (s := 206107699616) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2264031) (s := 2268734377728) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 24904341) (s := 24957627836960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 273947751) (s := 274535455888512) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3013425261) (s := 3019891564455584) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 2 b < NB) : Seed 5 2 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 2 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 130977) (s := 132497806896) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1440747) (s := 1468517359764) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 15848217) (s := 16164732441312) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 174330387) (s := 177823098338340) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1917634257) (s := 1956065123205648) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 21093976827) (s := 21516727396746036) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 3 b < NB) : Seed 5 3 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 3 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 916839) (s := 929809171200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 10085229) (s := 10305384980800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 110937519) (s := 113436718886400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1220312709) (s := 1247881391848000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 13423439799) (s := 13726772794425600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 4 b < NB) : Seed 5 4 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 4 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 6417873) (s := 6510988721328) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 70596603) (s := 72163458328052) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 776562633) (s := 794340624002016) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8542188963) (s := 8738289446415620) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 5 b < NB) : Seed 5 5 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 5 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 44925111) (s := 45579245572224) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 494176221) (s := 505169971758816) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5435938431) (s := 5560667959811328) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 6 b < NB) : Seed 5 6 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 6 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 314475777) (s := 319057043528496) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3459233547) (s := 3536215565774164) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 7 b < NB) : Seed 5 7 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 7 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2201330439) (s := 2233401629222400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 8 b < NB) : Seed 5 8 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 8 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 15409313073) (s := 15633813729079728) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 5 a b < NB) : Seed 5 a b := by
  have hmax : a ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 9 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_5_1 hb h
  · exact seed_5_2 hb h
  · exact seed_5_3 hb h
  · exact seed_5_4 hb h
  · exact seed_5_5 hb h
  · exact seed_5_6 hb h
  · exact seed_5_7 hb h
  · exact seed_5_8 hb h

private theorem seed_6_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 1 b < NB) : Seed 6 1 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 1 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 56133) (s := 55788550368) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near791 (by decide +kernel)
  · exact seed_of_checks (u := 617463) (s := 618323099912) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6792093) (s := 6806203144896) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near793 (by decide +kernel)
  · exact seed_of_checks (u := 74713023) (s := 74872883639720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near795 (by decide +kernel)
  · exact seed_of_checks (u := 821843253) (s := 823606369082784) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9040275783) (s := 9059674708956488) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near796 (by decide +kernel)

private theorem seed_6_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 2 b < NB) : Seed 6 2 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 2 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 392931) (s := 397493421372) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4322241) (s := 4405552086873) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 47544651) (s := 48494197407384) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 522991161) (s := 533469295933005) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near797 (by decide +kernel)
  · exact seed_of_checks (u := 5752902771) (s := 5868195379714836) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 3 b < NB) : Seed 6 3 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 3 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2750517) (s := 2789427518400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near805 (by decide +kernel)
  · exact seed_of_checks (u := 30255687) (s := 30916154995600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 332812557) (s := 340310157244800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near806 (by decide +kernel)
  · exact seed_of_checks (u := 3660938127) (s := 3743644181986000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near807 (by decide +kernel)

private theorem seed_6_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 4 b < NB) : Seed 6 4 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 4 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 19253619) (s := 19532966197596) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near810 (by decide +kernel)
  · exact seed_of_checks (u := 211789809) (s := 216490375356689) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2329687899) (s := 2383021876106712) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near811 (by decide +kernel)

private theorem seed_6_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 5 b < NB) : Seed 6 5 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 5 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 134775333) (s := 136737736951968) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1482528663) (s := 1515509917884312) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 16307815293) (s := 16682003908140096) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 6 b < NB) : Seed 6 6 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 6 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 943427331) (s := 957171132232572) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near812 (by decide +kernel)
  · exact seed_of_checks (u := 10377700641) (s := 10608646715577673) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 7 b < NB) : Seed 6 7 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 7 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 6603991317) (s := 6700204899196800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near813 (by decide +kernel)

private theorem seed_6 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 6 a b < NB) : Seed 6 a b := by
  have hmax : a ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 8 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_6_1 hb h
  · exact seed_6_2 hb h
  · exact seed_6_3 hb h
  · exact seed_6_4 hb h
  · exact seed_6_5 hb h
  · exact seed_6_6 hb h
  · exact seed_6_7 hb h

private theorem seed_7_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 1 b < NB) : Seed 7 1 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 1 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 168399) (s := 167365651200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1852389) (s := 1854969300800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 20376279) (s := 20418609446400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 224139069) (s := 224618651048000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2465529759) (s := 2470819108665600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_7_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 2 b < NB) : Seed 7 2 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 2 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1178793) (s := 1192480264800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12966723) (s := 13216656268200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 142633953) (s := 145482592305600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1568973483) (s := 1600407888717000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 17258708313) (s := 17604586149242400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_7_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 3 b < NB) : Seed 7 3 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 3 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 8251551) (s := 8368282560000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 90767061) (s := 92748465040000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 998437671) (s := 1020930472320000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 10982814381) (s := 11230932552400000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_7_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 4 b < NB) : Seed 7 4 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 4 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 57760857) (s := 58598898626400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 635369427) (s := 649471126442600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6989063697) (s := 7149065632420800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_7_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 5 b < NB) : Seed 7 5 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 5 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 404325999) (s := 410213211091200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4447585989) (s := 4546529756260800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_7_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 6 b < NB) : Seed 7 6 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 6 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2830281993) (s := 2871513398344800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_7_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 7 b < NB) : Seed 7 7 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 7 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 19811973951) (s := 20100614709120000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_7 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 7 a b < NB) : Seed 7 a b := by
  have hmax : a ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 8 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_7_1 hb h
  · exact seed_7_2 hb h
  · exact seed_7_3 hb h
  · exact seed_7_4 hb h
  · exact seed_7_5 hb h
  · exact seed_7_6 hb h
  · exact seed_7_7 hb h

private theorem seed_8_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 1 b < NB) : Seed 8 1 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 1 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 505197) (s := 502096953696) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near821 (by decide +kernel)
  · exact seed_of_checks (u := 5557167) (s := 5564907903464) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 61128837) (s := 61255828350912) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near822 (by decide +kernel)
  · exact seed_of_checks (u := 672417207) (s := 673855953272840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near823 (by decide +kernel)
  · exact seed_of_checks (u := 7396589277) (s := 7412457327414048) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_8_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 2 b < NB) : Seed 8 2 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 2 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3536379) (s := 3577440795084) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 38900169) (s := 39649968812181) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 427901859) (s := 436447777000248) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4706920449) (s := 4801223667068985) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near824 (by decide +kernel)

private theorem seed_8_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 3 b < NB) : Seed 8 3 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 3 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 24754653) (s := 25104847684800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near825 (by decide +kernel)
  · exact seed_of_checks (u := 272301183) (s := 278245395173200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2995313013) (s := 3062791417545600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near826 (by decide +kernel)

private theorem seed_8_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 4 b < NB) : Seed 8 4 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 4 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 173282571) (s := 175796695912812) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near827 (by decide +kernel)
  · exact seed_of_checks (u := 1906108281) (s := 1948413379700333) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 20967191091) (s := 21447196901363064) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near828 (by decide +kernel)

private theorem seed_8_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 5 b < NB) : Seed 8 5 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 5 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1212977997) (s := 1230639633508896) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 13342757967) (s := 13639589271390264) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_8_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 6 b < NB) : Seed 8 6 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 6 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 8490845979) (s := 8614540196681484) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near829 (by decide +kernel)

private theorem seed_8 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 8 a b < NB) : Seed 8 a b := by
  have hmax : a ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 7 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_8_1 hb h
  · exact seed_8_2 hb h
  · exact seed_8_3 hb h
  · exact seed_8_4 hb h
  · exact seed_8_5 hb h
  · exact seed_8_6 hb h

private theorem seed_9_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 1 b < NB) : Seed 9 1 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 1 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1515591) (s := 1506290861184) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near834 (by decide +kernel)
  · exact seed_of_checks (u := 16671501) (s := 16694723711456) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 183386511) (s := 183767485064448) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near835 (by decide +kernel)
  · exact seed_of_checks (u := 2017251621) (s := 2021567859947360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near836 (by decide +kernel)
  · exact seed_of_checks (u := 22189767831) (s := 22237371983659392) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_9_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 2 b < NB) : Seed 9 2 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 2 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 10609137) (s := 10732322385936) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 116700507) (s := 118949906444124) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1283705577) (s := 1309343331084192) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 14120761347) (s := 14403671002124940) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near837 (by decide +kernel)

private theorem seed_9_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 3 b < NB) : Seed 9 3 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 3 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 74263959) (s := 75314543059200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near838 (by decide +kernel)
  · exact seed_of_checks (u := 816903549) (s := 834736185572800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8985939039) (s := 9188374253222400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near839 (by decide +kernel)

private theorem seed_9_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 4 b < NB) : Seed 9 4 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 4 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 519847713) (s := 527390087772048) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near840 (by decide +kernel)
  · exact seed_of_checks (u := 5718324843) (s := 5845240139473532) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_9_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 5 b < NB) : Seed 9 5 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 5 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3638933991) (s := 3691918900761984) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_9 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 9 a b < NB) : Seed 9 a b := by
  have hmax : a ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 6 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_9_1 hb h
  · exact seed_9_2 hb h
  · exact seed_9_3 hb h
  · exact seed_9_4 hb h
  · exact seed_9_5 hb h

private theorem seed_10_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 1 b < NB) : Seed 10 1 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 1 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4546773) (s := 4518872583648) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near842 (by decide +kernel)
  · exact seed_of_checks (u := 50014503) (s := 50084171135432) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 550159533) (s := 551302455205056) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near843 (by decide +kernel)
  · exact seed_of_checks (u := 6051754863) (s := 6064703579970920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near844 (by decide +kernel)

private theorem seed_10_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 2 b < NB) : Seed 10 2 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 2 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 31827411) (s := 32196967158492) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 350101521) (s := 356849719339953) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3851116731) (s := 3928029993336024) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_10_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 3 b < NB) : Seed 10 3 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 3 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 222791877) (s := 225943629182400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near845 (by decide +kernel)
  · exact seed_of_checks (u := 2450710647) (s := 2504208556771600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_10_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 4 b < NB) : Seed 10 4 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 4 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1559543139) (s := 1582170263349756) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near846 (by decide +kernel)
  · exact seed_of_checks (u := 17154974529) (s := 17535720418793129) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_10_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 5 b < NB) : Seed 10 5 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 5 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 10916801973) (s := 11075756702521248) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_10 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 10 a b < NB) : Seed 10 a b := by
  have hmax : a ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 6 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_10_1 hb h
  · exact seed_10_2 hb h
  · exact seed_10_3 hb h
  · exact seed_10_4 hb h
  · exact seed_10_5 hb h

private theorem seed_11_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 11 1 b < NB) : Seed 11 1 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 1 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 13640319) (s := 13556617751040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 150043509) (s := 150252513407360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1650478599) (s := 1653907365626880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 18155264589) (s := 18194110740041600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_11_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 11 2 b < NB) : Seed 11 2 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 2 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 95482233) (s := 96590901476160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1050304563) (s := 1070549158027440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 11553350193) (s := 11784089980091520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_11_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 11 3 b < NB) : Seed 11 3 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 3 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 668375631) (s := 677830887552000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7352131941) (s := 7512625670368000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_11_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 11 4 b < NB) : Seed 11 4 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 4 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4678629417) (s := 4746510790082880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_11 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 11 a b < NB) : Seed 11 a b := by
  have hmax : a ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 5 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_11_1 hb h
  · exact seed_11_2 hb h
  · exact seed_11_3 hb h
  · exact seed_11_4 hb h

private theorem seed_12_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 12 1 b < NB) : Seed 12 1 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 1 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 40920957) (s := 40669853253216) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 450130527) (s := 450757540223144) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4951435797) (s := 4961722096892352) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_12_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 12 2 b < NB) : Seed 12 2 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 2 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 286446699) (s := 289772704429164) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3150913689) (s := 3211647474089901) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_12_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 12 3 b < NB) : Seed 12 3 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 3 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2005126893) (s := 2033492662660800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 22056395823) (s := 22537877011157200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_12_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 12 4 b < NB) : Seed 12 4 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 4 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 14035888251) (s := 14239532370282252) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_12 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 12 a b < NB) : Seed 12 a b := by
  have hmax : a ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 5 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_12_1 hb h
  · exact seed_12_2 hb h
  · exact seed_12_3 hb h
  · exact seed_12_4 hb h

private theorem seed_13_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 13 1 b < NB) : Seed 13 1 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 13 1 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 122762871) (s := 122009559759744) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near847 (by decide +kernel)
  · exact seed_of_checks (u := 1350391581) (s := 1352272620670496) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 14854307391) (s := 14885166290688768) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near848 (by decide +kernel)

private theorem seed_13_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 13 2 b < NB) : Seed 13 2 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 13 2 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 859340097) (s := 869318113288176) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9452741067) (s := 9634942422277284) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_13_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 13 3 b < NB) : Seed 13 3 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 13 3 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 6015380679) (s := 6100477987987200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near849 (by decide +kernel)

private theorem seed_13 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 13 a b < NB) : Seed 13 a b := by
  have hmax : a ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 13 4 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_13_1 hb h
  · exact seed_13_2 hb h
  · exact seed_13_3 hb h

private theorem seed_14_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 14 1 b < NB) : Seed 14 1 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 14 1 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 368288613) (s := 366028679279328) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near850 (by decide +kernel)
  · exact seed_of_checks (u := 4051174743) (s := 4056817862012552) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_14_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 14 2 b < NB) : Seed 14 2 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 14 2 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2578020291) (s := 2607954339865212) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_14_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 14 3 b < NB) : Seed 14 3 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 14 3 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 18046142037) (s := 18301433963966400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near851 (by decide +kernel)

private theorem seed_14 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 14 a b < NB) : Seed 14 a b := by
  have hmax : a ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 14 4 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_14_1 hb h
  · exact seed_14_2 hb h
  · exact seed_14_3 hb h

private theorem seed_15_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 15 1 b < NB) : Seed 15 1 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 15 1 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1104865839) (s := 1098086037838080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near852 (by decide +kernel)
  · exact seed_of_checks (u := 12153524229) (s := 12170453586038720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_15_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 15 2 b < NB) : Seed 15 2 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 15 2 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 7734060873) (s := 7823863019596320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_15 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 15 a b < NB) : Seed 15 a b := by
  have hmax : a ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 15 3 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_15_1 hb h
  · exact seed_15_2 hb h

private theorem seed_16_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 16 1 b < NB) : Seed 16 1 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 16 1 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3314597517) (s := 3294258113514336) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near853 (by decide +kernel)

private theorem seed_16 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 16 a b < NB) : Seed 16 a b := by
  have hmax : a ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 16 2 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_16_1 hb h

private theorem seed_17_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 17 1 b < NB) : Seed 17 1 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 17 1 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 9943792551) (s := 9882774340543104) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_17 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 17 a b < NB) : Seed 17 a b := by
  have hmax : a ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 17 2 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_17_1 hb h

private theorem seed_all {t a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size t a b < NB) : Seed t a b := by
  have hmax : t ≤ 17 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 18 1 1))
      (lt_of_le_of_lt (size_mono hbig ha hb) h)
  interval_cases t
  · exact seed_0 ha hb h
  · exact seed_1 ha hb h
  · exact seed_2 ha hb h
  · exact seed_3 ha hb h
  · exact seed_4 ha hb h
  · exact seed_5 ha hb h
  · exact seed_6 ha hb h
  · exact seed_7 ha hb h
  · exact seed_8 ha hb h
  · exact seed_9 ha hb h
  · exact seed_10 ha hb h
  · exact seed_11 ha hb h
  · exact seed_12 ha hb h
  · exact seed_13 ha hb h
  · exact seed_14 ha hb h
  · exact seed_15 ha hb h
  · exact seed_16 ha hb h
  · exact seed_17 ha hb h


private lemma nd_zero {q t a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 531441 * (3 ^ t * (7 ^ a * 11 ^ b)) := by
  rw [show 531441 * (3 ^ t * (7 ^ a * 11 ^ b)) = 3 ^ (12 + t) * 7 ^ a * 11 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1

private lemma sigma12 (t a b : ℕ) :
    ∑ d ∈ (531441 * (3 ^ t * (7 ^ a * 11 ^ b))).divisors, d =
      sigmaPE 3 (12 + t) * sigmaPE 7 a * sigmaPE 11 b := by
  have hn : ¬ 11 ∣ 3 ^ (12 + t) * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 11).dvd_mul.mp hd with h | h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  have h7 : ¬ 7 ∣ 3 ^ (12 + t) := not_dvd_pow (by decide) (by decide) (by decide)
  rw [show 531441 * (3 ^ t * (7 ^ a * 11 ^ b)) = 3 ^ (12 + t) * 7 ^ a * 11 ^ b by ring,
    sig_mul_pow (by decide) hn, sig_mul_pow (by decide) h7,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]

private lemma core {t a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 531441 * (3 ^ t * (7 ^ a * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (531441 * (3 ^ t * (7 ^ a * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (531441 * (3 ^ t * (7 ^ a * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 77 ≤ 3 ^ t * (7 ^ a * 11 ^ b) := by
    have hu : 77 ≤ 7 ^ a * 11 ^ b :=
      Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 11) (by decide) hb)
    exact hu.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h40920957 : 40920957 ∣ 531441 * (3 ^ t * (7 ^ a * 11 ^ b)) :=
    (base_dvd ha hb).trans ⟨3 ^ t, by ring⟩
  have hcov : Cov (531441 * (3 ^ t * (7 ^ a * 11 ^ b))) := by
    rw [show 531441 * (3 ^ t * (7 ^ a * 11 ^ b)) = 7 ^ a * 11 ^ b * 3 ^ (12 + t) by ring]
    exact cov3 ha hb t
  have small : 531441 * (3 ^ t * (7 ^ a * 11 ^ b)) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 531441 * (3 ^ t * (7 ^ a * 11 ^ b)) * 17 ^ 4 =
      531441 * (3 ^ t * (7 ^ a * 11 ^ b) * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all ha hb small
  exact core_gen hu0 (sigma12 t a b) hcov h40920957 (fun q hq h => nd_zero hq h) hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef


end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, he3min, _⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h11 with ⟨_, rfl, hb, _⟩
  change 12 ≤ e3 at he3min
  obtain ⟨t, rfl⟩ : ∃ t, e3 = 12 + t := ⟨e3 - 12, by omega⟩
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hfirst : 17 ≤ q1 := by
    by_contra! ht
    change 15 ≤ q1 at h17
    interval_cases q1 <;> revert hq1 <;> decide
  have hn_eq : n = 531441 * (3 ^ t * (7 ^ a * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact Eleven.core ha hb hq1 hq2 hq3 hq4 hfirst h12 h23 h34 he1 he2 he3 he4 hn hW hdef

