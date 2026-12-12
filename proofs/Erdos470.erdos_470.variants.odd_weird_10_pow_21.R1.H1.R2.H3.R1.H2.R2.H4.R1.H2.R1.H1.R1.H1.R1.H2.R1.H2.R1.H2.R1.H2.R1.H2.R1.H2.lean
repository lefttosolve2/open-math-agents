import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Apply the supplied closures at e=6,8 and e≥12, and at a=1 for e=7,10.
For e=7+t, t in {0,2,3,4}, the size bound leaves 240 triples (t,a,b).
The proper divisors of 168399 = 3^7·7·11 cover [46,146435]. Lift via residues
modulo 11, 7 and 3, then certify the four remaining lifts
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

private def baseL : List ℕ := [56133, 24057, 18711, 15309, 8019, 6237, 5103, 2673, 2187, 2079, 1701, 891, 729, 693, 567, 297, 243, 231, 189, 99, 81, 77, 63, 33, 27, 21, 11, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (168399 % d) 0 && Nat.blt d 168399) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 46 && Nat.ble 146435 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 46 ≤ t → t ≤ 146435 → ∃ T ⊆ (168399 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (168399 : ℕ).properDivisors := by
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 168399 % d = 0 ∧ d < 168399) {N : ℕ}
    (hN : 168399 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (168399 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 168399 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sig15309 : ∑ d ∈ Nat.divisors 15309, d = 26240 := by
  rw [show (15309 : ℕ) = 3 ^ 7 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma base_sum : ∑ d ∈ (168399 : ℕ).properDivisors, d = 146481 := by
  have h := propsum (N := 15309 * 11 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig15309,
    show sigmaPE 11 1 = 12 by rfl, show 15309 * 11 ^ 1 = 168399 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 26240 * 12 = 146481 + 168399))

private lemma cov_base : Cov 168399 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma sub15309 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 15309) : R ⊆ Nat.divisors 15309 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private lemma res11 : ∀ c, c < 11 →
    ∃ R ⊆ Nat.divisors 15309, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 11 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub15309 (by decide), by decide⟩
  · exact ⟨{1}, sub15309 (by decide), by decide⟩
  · exact ⟨{189}, sub15309 (by decide), by decide⟩
  · exact ⟨{3}, sub15309 (by decide), by decide⟩
  · exact ⟨{81}, sub15309 (by decide), by decide⟩
  · exact ⟨{27}, sub15309 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub15309 (by decide), by decide⟩
  · exact ⟨{7}, sub15309 (by decide), by decide⟩
  · exact ⟨{63}, sub15309 (by decide), by decide⟩
  · exact ⟨{9}, sub15309 (by decide), by decide⟩
  · exact ⟨{21}, sub15309 (by decide), by decide⟩

private lemma cov11 : ∀ k, Cov (15309 * 11 ^ (k + 1))
  | 0 => by
    rw [show 15309 * 11 ^ (0 + 1) = 168399 by decide]
    exact cov_base
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov11 k) res11 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨11^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 168399) (N := 15309 * 11 ^ (k+1)) ⟨11 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at h
      rw [sig15309]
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
    (hu0 : 77 ≤ u0) (hS0 : ∑ d ∈ (2187 * u0).divisors, d = S0)
    (hcov0 : Cov (2187 * u0)) (h168399 : 168399 ∣ 2187 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 2187 * u0)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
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
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h168399 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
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
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 98344577947 430101969835200 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 98344577947 430101969835200 165 1885 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 98344577947 430101969835200 1885 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 116444807017 508779159439200 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 116444807017 508779159439200 195 1491 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 116444807017 508779159439200 1491 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 120064852831 524514597360000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 120064852831 524514597360000 201 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 120064852831 524514597360000 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near3 : Good 2 127304944459 555985473201600 213 NB :=
  (chkN_sound [] sk_nil 2 127304944459 555985473201600 213 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 138165081901 603191786964000 231 NB :=
  (chkN_sound [] sk_nil 2 138165081901 603191786964000 231 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 167125448413 729075290330400 279 NB :=
  (chkN_sound [] sk_nil 2 167125448413 729075290330400 279 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 170745494227 744810728251200 285 NB :=
  (chkN_sound [] sk_nil 2 170745494227 744810728251200 285 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 199705860739 870694231617600 333 NB :=
  (chkN_sound [] sk_nil 2 199705860739 870694231617600 333 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 203325906553 886429669538400 339 NB :=
  (chkN_sound [] sk_nil 2 203325906553 886429669538400 339 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 221426135623 965106859142400 369 NB :=
  (chkN_sound [] sk_nil 2 221426135623 965106859142400 369 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near10 : Good 3 603340969 2622572986800 31 NB :=
  (good_split (chkN_sound [(2, 98344577947, 430101969835200, 165), (2, 116444807017, 508779159439200, 195), (2, 120064852831, 524514597360000, 201), (2, 127304944459, 555985473201600, 213), (2, 138165081901, 603191786964000, 231), (2, 167125448413, 729075290330400, 279), (2, 170745494227, 744810728251200, 285), (2, 199705860739, 870694231617600, 333), (2, 203325906553, 886429669538400, 339), (2, 221426135623, 965106859142400, 369)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 603340969 2622572986800 31 369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 603340969 2622572986800 369 NB (by decide +kernel) rfl (by decide)))

private theorem near11 : Good 2 283978461151 1241299023244800 115 NB :=
  (chkN_sound [] sk_nil 2 283978461151 1241299023244800 115 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 2824439233 12333018316800 129 NB :=
  (chkN_sound [] sk_nil 2 2824439233 12333018316800 129 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 381655131319 1666210044940800 133 NB :=
  (chkN_sound [] sk_nil 2 381655131319 1666210044940800 133 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 3358191529 14645459251200 153 NB :=
  (chkN_sound [] sk_nil 2 3358191529 14645459251200 153 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 620242407631 2703339804019200 169 NB :=
  (chkN_sound [] sk_nil 2 620242407631 2703339804019200 169 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 665611352791 2900475393676800 175 NB :=
  (chkN_sound [] sk_nil 2 665611352791 2900475393676800 175 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 4292258047 18692230886400 195 NB :=
  (chkN_sound [] sk_nil 2 4292258047 18692230886400 195 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 5092886491 22160892288000 231 NB :=
  (chkN_sound [] sk_nil 2 5092886491 22160892288000 231 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 1270352704159 5526830184921600 241 NB :=
  (chkN_sound [] sk_nil 2 1270352704159 5526830184921600 241 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 3 22239679 96351705600 33 NB :=
  (good_split (chkN_sound [(2, 283978461151, 1241299023244800, 115), (2, 2824439233, 12333018316800, 129), (2, 381655131319, 1666210044940800, 133), (2, 3358191529, 14645459251200, 153), (2, 620242407631, 2703339804019200, 169), (2, 665611352791, 2900475393676800, 175), (2, 4292258047, 18692230886400, 195)] (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 sk_nil))))))) 3 22239679 96351705600 33 195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5092886491, 22160892288000, 231), (2, 1270352704159, 5526830184921600, 241)] (sk_cons near18 (sk_cons near19 sk_nil)) 3 22239679 96351705600 195 241 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22239679 96351705600 241 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near21 : Good 3 21372331519 92690340787200 33 NB :=
  (good_split (chkN_sound [] sk_nil 3 21372331519 92690340787200 33 233 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 21372331519 92690340787200 233 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near22 : Good 2 133808974453 585017446495200 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 133808974453 585017446495200 73 1793 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 133808974453 585017446495200 1793 NB (by decide +kernel) rfl (by decide)))

private theorem near23 : Good 2 2096986507 9153412032000 81 NB :=
  (chkN_sound [] sk_nil 2 2096986507 9153412032000 81 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 182862532237 797834276239200 85 NB :=
  (chkN_sound [] sk_nil 2 182862532237 797834276239200 85 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 2734045699 11899435641600 105 NB :=
  (chkN_sound [] sk_nil 2 2734045699 11899435641600 105 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 338942034277 1474042590103200 115 NB :=
  (chkN_sound [] sk_nil 2 338942034277 1474042590103200 115 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 3371104891 14645459251200 129 NB :=
  (chkN_sound [] sk_nil 2 3371104891 14645459251200 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near28 : Good 3 26544133 114417650400 39 NB :=
  (good_split (chkN_sound [(2, 133808974453, 585017446495200, 73), (2, 2096986507, 9153412032000, 81), (2, 182862532237, 797834276239200, 85), (2, 2734045699, 11899435641600, 105), (2, 338942034277, 1474042590103200, 115), (2, 3371104891, 14645459251200, 129)] (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 sk_nil)))))) 3 26544133 114417650400 39 147 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 26544133 114417650400 147 NB (by decide +kernel) rfl (by decide)))

private theorem near29 : Good 2 7231444697323 31350436209600000 201 NB :=
  (chkN_sound [] sk_nil 2 7231444697323 31350436209600000 201 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 3 36338918077 156752181048000 39 NB :=
  (chkN_sound [(2, 7231444697323, 31350436209600000, 201)] (sk_cons near29 sk_nil) 3 36338918077 156752181048000 39 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 10917387397609 47387156880838800 85 NB :=
  (chkN_sound [] sk_nil 2 10917387397609 47387156880838800 85 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 12552856086001 54441203753391600 91 NB :=
  (chkN_sound [] sk_nil 2 12552856086001 54441203753391600 91 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 16166100862681 70017191645386800 103 NB :=
  (chkN_sound [] sk_nil 2 16166100862681 70017191645386800 103 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 163229917543 706763848502400 105 NB :=
  (chkN_sound [] sk_nil 2 163229917543 706763848502400 105 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 201264073087 869863198156800 129 NB :=
  (chkN_sound [] sk_nil 2 201264073087 869863198156800 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 3 1584756481 6795806235600 49 NB :=
  (good_split (chkN_sound [(2, 10917387397609, 47387156880838800, 85), (2, 12552856086001, 54441203753391600, 91), (2, 16166100862681, 70017191645386800, 103), (2, 163229917543, 706763848502400, 105), (2, 201264073087, 869863198156800, 129)] (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 sk_nil))))) 3 1584756481 6795806235600 49 147 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1584756481 6795806235600 147 NB (by decide +kernel) rfl (by decide)))

private theorem near37 : Good 3 2497300729 10661918422800 61 NB :=
  (chkN_sound [] sk_nil 3 2497300729 10661918422800 61 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 558796326781 2405016857536800 115 NB :=
  (chkN_sound [] sk_nil 2 558796326781 2405016857536800 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near39 : Good 3 43761949 186681429600 63 NB :=
  (good_split (chkN_sound [(2, 558796326781, 2405016857536800, 115)] (sk_cons near38 sk_nil) 3 43761949 186681429600 63 119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 43761949 186681429600 119 NB (by decide +kernel) rfl (by decide)))

private theorem near40 : Good 3 48066403 204747374400 69 NB :=
  (chkN_sound [] sk_nil 3 48066403 204747374400 69 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 3 52370857 222813319200 75 NB :=
  (chkN_sound [] sk_nil 3 52370857 222813319200 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near42 : Good 4 717409 3010990800 17 NB :=
  (good_split (chkN_sound [(3, 603340969, 2622572986800, 31), (3, 22239679, 96351705600, 33), (3, 21372331519, 92690340787200, 33), (3, 26544133, 114417650400, 39), (3, 36338918077, 156752181048000, 39), (3, 1584756481, 6795806235600, 49), (3, 2497300729, 10661918422800, 61), (3, 43761949, 186681429600, 63), (3, 48066403, 204747374400, 69), (3, 52370857, 222813319200, 75)] (sk_cons near10 (sk_cons near20 (sk_cons near21 (sk_cons near28 (sk_cons near30 (sk_cons near36 (sk_cons near37 (sk_cons near39 (sk_cons near40 (sk_cons near41 sk_nil)))))))))) 4 717409 3010990800 17 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 717409 3010990800 75 NB (by decide +kernel) rfl (by decide)))

private theorem near43 : Good 2 341757147193 1492304405790720 129 NB :=
  (chkN_sound [] sk_nil 2 341757147193 1492304405790720 129 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 438633188917 1912015019919360 165 NB :=
  (chkN_sound [] sk_nil 2 438633188917 1912015019919360 165 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 519363223687 2261773865026560 195 NB :=
  (chkN_sound [] sk_nil 2 519363223687 2261773865026560 195 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 535509230641 2331725634048000 201 NB :=
  (chkN_sound [] sk_nil 2 535509230641 2331725634048000 201 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 567801244549 2471629172090880 213 NB :=
  (chkN_sound [] sk_nil 2 567801244549 2471629172090880 213 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 616239265411 2681484479155200 231 NB :=
  (chkN_sound [] sk_nil 2 616239265411 2681484479155200 231 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 729261314089 3171146862305280 273 NB :=
  (chkN_sound [] sk_nil 2 729261314089 3171146862305280 273 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near50 : Good 3 2691001159 11658628170240 33 NB :=
  (good_split (chkN_sound [(2, 341757147193, 1492304405790720, 129), (2, 438633188917, 1912015019919360, 165), (2, 519363223687, 2261773865026560, 195), (2, 535509230641, 2331725634048000, 201), (2, 567801244549, 2471629172090880, 213), (2, 616239265411, 2681484479155200, 231), (2, 729261314089, 3171146862305280, 273)] (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 sk_nil))))))) 3 2691001159 11658628170240 33 275 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2691001159 11658628170240 275 NB (by decide +kernel) rfl (by decide)))

private theorem near51 : Good 2 253735367347 1107569676172800 81 NB :=
  (chkN_sound [] sk_nil 2 253735367347 1107569676172800 81 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 3 3211840093 13844620952160 39 NB :=
  (chkN_sound [(2, 253735367347, 1107569676172800, 81)] (sk_cons near51 sk_nil) 3 3211840093 13844620952160 39 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 3 5295195829 22588592079840 63 NB :=
  (chkN_sound [] sk_nil 3 5295195829 22588592079840 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near54 : Good 4 86806489 364332130320 17 NB :=
  (good_split (chkN_sound [(3, 2691001159, 11658628170240, 33), (3, 3211840093, 13844620952160, 39), (3, 5295195829, 22588592079840, 63)] (sk_cons near50 (sk_cons near52 (sk_cons near53 sk_nil))) 4 86806489 364332130320 17 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 86806489 364332130320 71 NB (by decide +kernel) rfl (by decide)))

private theorem near55 : Good 4 1270933805449 5334186993724560 17 NB :=
  (chkN_sound [] sk_nil 4 1270933805449 5334186993724560 17 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 431838598037 1888492957440000 411 NB :=
  (chkN_sound [] sk_nil 2 431838598037 1888492957440000 411 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 514194125291 2247767227392000 489 NB :=
  (chkN_sound [] sk_nil 2 514194125291 2247767227392000 489 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 520529165849 2275403709696000 495 NB :=
  (chkN_sound [] sk_nil 2 520529165849 2275403709696000 495 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 526864206407 2303040192000000 501 NB :=
  (chkN_sound [] sk_nil 2 526864206407 2303040192000000 501 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 609219733661 2662314461952000 579 NB :=
  (chkN_sound [] sk_nil 2 609219733661 2662314461952000 579 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 621889814777 2717587426560000 591 NB :=
  (chkN_sound [] sk_nil 2 621889814777 2717587426560000 591 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 640894936451 2800496873472000 609 NB :=
  (chkN_sound [] sk_nil 2 640894936451 2800496873472000 609 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 647229977009 2828133355776000 615 NB :=
  (chkN_sound [] sk_nil 2 647229977009 2828133355776000 615 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 653565017567 2855769838080000 621 NB :=
  (chkN_sound [] sk_nil 2 653565017567 2855769838080000 621 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 666235098683 2911042802688000 633 NB :=
  (chkN_sound [] sk_nil 2 666235098683 2911042802688000 633 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 697910301473 3049225214208000 663 NB :=
  (chkN_sound [] sk_nil 2 697910301473 3049225214208000 663 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 704245342031 3076861696512000 669 NB :=
  (chkN_sound [] sk_nil 2 704245342031 3076861696512000 669 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 710580382589 3104498178816000 675 NB :=
  (chkN_sound [] sk_nil 2 710580382589 3104498178816000 675 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 729585504263 3187407625728000 693 NB :=
  (chkN_sound [] sk_nil 2 729585504263 3187407625728000 693 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 3 1055840093 4606080384000 25 NB :=
  (good_split (chkN_sound [(2, 431838598037, 1888492957440000, 411)] (sk_cons near56 sk_nil) 3 1055840093 4606080384000 25 411 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 514194125291, 2247767227392000, 489), (2, 520529165849, 2275403709696000, 495), (2, 526864206407, 2303040192000000, 501)] (sk_cons near57 (sk_cons near58 (sk_cons near59 sk_nil))) 3 1055840093 4606080384000 411 519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 609219733661, 2662314461952000, 579), (2, 621889814777, 2717587426560000, 591), (2, 640894936451, 2800496873472000, 609), (2, 647229977009, 2828133355776000, 615), (2, 653565017567, 2855769838080000, 621), (2, 666235098683, 2911042802688000, 633), (2, 697910301473, 3049225214208000, 663), (2, 704245342031, 3076861696512000, 669), (2, 710580382589, 3104498178816000, 675), (2, 729585504263, 3187407625728000, 693)] (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 sk_nil)))))))))) 3 1055840093 4606080384000 519 693 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1055840093 4606080384000 693 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near71 : Good 2 25134069653 109855035264000 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 25134069653 109855035264000 91 1599 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25134069653 109855035264000 1599 2583 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25134069653 109855035264000 2583 NB (by decide +kernel) rfl (by decide))))

private theorem near72 : Good 2 32368721693 141285286272000 103 NB :=
  (chkN_sound [] sk_nil 2 32368721693 141285286272000 103 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 326828579 1426154496000 105 NB :=
  (chkN_sound [] sk_nil 2 326828579 1426154496000 105 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 402982811 1755267072000 129 NB :=
  (chkN_sound [] sk_nil 2 402982811 1755267072000 129 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 54453448973 237139324032000 133 NB :=
  (chkN_sound [] sk_nil 2 54453448973 237139324032000 133 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 479137043 2084379648000 153 NB :=
  (chkN_sound [] sk_nil 2 479137043 2084379648000 153 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 498175601 2166657792000 159 NB :=
  (chkN_sound [] sk_nil 2 498175601 2166657792000 159 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 517214159 2248935936000 165 NB :=
  (chkN_sound [] sk_nil 2 517214159 2248935936000 165 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 94967500397 412803161472000 175 NB :=
  (chkN_sound [] sk_nil 2 94967500397 412803161472000 175 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 612406949 2660326656000 195 NB :=
  (chkN_sound [] sk_nil 2 612406949 2660326656000 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 3 3173093 13713024000 31 NB :=
  (good_split (chkN_sound [(2, 25134069653, 109855035264000, 91), (2, 32368721693, 141285286272000, 103), (2, 326828579, 1426154496000, 105), (2, 402982811, 1755267072000, 129), (2, 54453448973, 237139324032000, 133), (2, 479137043, 2084379648000, 153), (2, 498175601, 2166657792000, 159), (2, 517214159, 2248935936000, 165), (2, 94967500397, 412803161472000, 175), (2, 612406949, 2660326656000, 195)] (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 sk_nil)))))))))) 3 3173093 13713024000 31 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3173093 13713024000 195 NB (by decide +kernel) rfl (by decide)))

private theorem near82 : Good 2 274862834939 1199445052416000 105 NB :=
  (chkN_sound [] sk_nil 2 274862834939 1199445052416000 105 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 515034244109 2237426347776000 195 NB :=
  (chkN_sound [] sk_nil 2 515034244109 2237426347776000 195 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 531045671387 2306625100800000 201 NB :=
  (chkN_sound [] sk_nil 2 531045671387 2306625100800000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near85 : Good 3 2668571213 11533125504000 31 NB :=
  (good_split (chkN_sound [(2, 274862834939, 1199445052416000, 105), (2, 515034244109, 2237426347776000, 195), (2, 531045671387, 2306625100800000, 201)] (sk_cons near82 (sk_cons near83 (sk_cons near84 sk_nil))) 3 2668571213 11533125504000 31 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2668571213 11533125504000 201 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near86 : Good 2 7836521 34258944000 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 7836521 34258944000 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7836521 34258944000 1789 2585 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7836521 34258944000 2585 3295 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7836521 34258944000 3295 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near87 : Good 2 35178142769 153822658560000 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 35178142769 153822658560000 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35178142769 153822658560000 1789 3413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35178142769 153822658560000 3413 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near88 : Good 2 589610483 2575970304000 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 589610483 2575970304000 73 1361 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 589610483 2575970304000 1361 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near89 : Good 2 8538299 37281792000 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 8538299 37281792000 75 1071 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8538299 37281792000 1071 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near90 : Good 2 45500595371 198711951360000 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 45500595371 198711951360000 75 1281 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 45500595371 198711951360000 1281 NB (by decide +kernel) rfl (by decide)))

private theorem near91 : Good 2 9240077 40304640000 81 NB :=
  (chkN_sound [] sk_nil 2 9240077 40304640000 81 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 57667320557 251581562880000 81 NB :=
  (chkN_sound [] sk_nil 2 57667320557 251581562880000 81 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 805758107 3513053184000 85 NB :=
  (chkN_sound [] sk_nil 2 805758107 3513053184000 85 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 926463923 4036005888000 91 NB :=
  (chkN_sound [] sk_nil 2 926463923 4036005888000 91 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 1193139563 5190733824000 103 NB :=
  (chkN_sound [] sk_nil 2 1193139563 5190733824000 103 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 14854301 64487424000 129 NB :=
  (chkN_sound [] sk_nil 2 14854301 64487424000 129 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 239585020829 1040182149120000 129 NB :=
  (chkN_sound [] sk_nil 2 239585020829 1040182149120000 129 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 2007202043 8712351744000 133 NB :=
  (chkN_sound [] sk_nil 2 2007202043 8712351744000 133 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 17661413 76578816000 153 NB :=
  (chkN_sound [] sk_nil 2 17661413 76578816000 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near100 : Good 3 116963 503808000 33 NB :=
  (good_split (chkN_sound [(2, 7836521, 34258944000, 69), (2, 35178142769, 153822658560000, 69), (2, 589610483, 2575970304000, 73), (2, 8538299, 37281792000, 75), (2, 45500595371, 198711951360000, 75), (2, 9240077, 40304640000, 81), (2, 57667320557, 251581562880000, 81), (2, 805758107, 3513053184000, 85), (2, 926463923, 4036005888000, 91), (2, 1193139563, 5190733824000, 103)] (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 sk_nil)))))))))) 3 116963 503808000 33 103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 14854301, 64487424000, 129), (2, 239585020829, 1040182149120000, 129), (2, 2007202043, 8712351744000, 133), (2, 17661413, 76578816000, 153)] (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 sk_nil)))) 3 116963 503808000 103 155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 116963 503808000 155 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near101 : Good 2 8205305339 35865083904000 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 8205305339 35865083904000 75 1639 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8205305339 35865083904000 1639 2615 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8205305339 35865083904000 2615 NB (by decide +kernel) rfl (by decide))))

private theorem near102 : Good 2 8879713997 38773063680000 81 NB :=
  (chkN_sound [] sk_nil 2 8879713997 38773063680000 81 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 774333540827 3379557163008000 85 NB :=
  (chkN_sound [] sk_nil 2 774333540827 3379557163008000 85 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 890331830003 3882637664256000 91 NB :=
  (chkN_sound [] sk_nil 2 890331830003 3882637664256000 91 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 11577348629 50404982784000 105 NB :=
  (chkN_sound [] sk_nil 2 11577348629 50404982784000 105 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 1435254025667 6243917242368000 115 NB :=
  (chkN_sound [] sk_nil 2 1435254025667 6243917242368000 115 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 14274983261 62036901888000 129 NB :=
  (chkN_sound [] sk_nil 2 14274983261 62036901888000 129 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 1928921163323 8381282377728000 133 NB :=
  (chkN_sound [] sk_nil 2 1928921163323 8381282377728000 133 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 16972617893 73668820992000 153 NB :=
  (chkN_sound [] sk_nil 2 16972617893 73668820992000 153 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 17647026551 76576800768000 159 NB :=
  (chkN_sound [] sk_nil 2 17647026551 76576800768000 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near111 : Good 3 112401443 484663296000 33 NB :=
  (good_split (chkN_sound [(2, 8205305339, 35865083904000, 75), (2, 8879713997, 38773063680000, 81), (2, 774333540827, 3379557163008000, 85), (2, 890331830003, 3882637664256000, 91), (2, 11577348629, 50404982784000, 105), (2, 1435254025667, 6243917242368000, 115), (2, 14274983261, 62036901888000, 129), (2, 1928921163323, 8381282377728000, 133), (2, 16972617893, 73668820992000, 153), (2, 17647026551, 76576800768000, 159)] (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 sk_nil)))))))))) 3 112401443 484663296000 33 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 112401443 484663296000 159 NB (by decide +kernel) rfl (by decide)))

private theorem near112 : Good 2 485951081 2118481152000 61 NB :=
  (chkN_sound [] sk_nil 2 485951081 2118481152000 61 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 8515661 37092864000 63 NB :=
  (chkN_sound [] sk_nil 2 8515661 37092864000 63 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 9353267 40682496000 69 NB :=
  (chkN_sound [] sk_nil 2 9353267 40682496000 69 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 2813116642721 12238515869952000 69 NB :=
  (chkN_sound [] sk_nil 2 2813116642721 12238515869952000 69 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 703728641 3058964736000 73 NB :=
  (chkN_sound [] sk_nil 2 703728641 3058964736000 73 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 3964422841841 17225842881792000 75 NB :=
  (chkN_sound [] sk_nil 2 3964422841841 17225842881792000 75 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 1105779521 4792756992000 91 NB :=
  (chkN_sound [] sk_nil 2 1105779521 4792756992000 91 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 8758879585841 37963481978112000 91 NB :=
  (chkN_sound [] sk_nil 2 8758879585841 37963481978112000 91 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 1424069801 6163996416000 103 NB :=
  (chkN_sound [] sk_nil 2 1424069801 6163996416000 103 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 14378903 62220288000 105 NB :=
  (chkN_sound [] sk_nil 2 14378903 62220288000 105 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 152545781927 660157255680000 105 NB :=
  (chkN_sound [] sk_nil 2 152545781927 660157255680000 105 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 18298843379201 79161078204672000 109 NB :=
  (chkN_sound [] sk_nil 2 18298843379201 79161078204672000 109 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 19705820433761 85232928767232000 111 NB :=
  (chkN_sound [] sk_nil 2 19705820433761 85232928767232000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 3 139601 598272000 39 NB :=
  (good_split (chkN_sound [(2, 485951081, 2118481152000, 61), (2, 8515661, 37092864000, 63), (2, 9353267, 40682496000, 69), (2, 2813116642721, 12238515869952000, 69), (2, 703728641, 3058964736000, 73), (2, 3964422841841, 17225842881792000, 75)] (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 sk_nil)))))) 3 139601 598272000 39 75 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1105779521, 4792756992000, 91), (2, 8758879585841, 37963481978112000, 91), (2, 1424069801, 6163996416000, 103), (2, 14378903, 62220288000, 105), (2, 152545781927, 660157255680000, 105), (2, 18298843379201, 79161078204672000, 109), (2, 19705820433761, 85232928767232000, 111)] (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 sk_nil))))))) 3 139601 598272000 75 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 139601 598272000 111 NB (by decide +kernel) rfl (by decide))))

private theorem near126 : Good 2 665267029889 2902319178240000 61 NB :=
  (chkN_sound [] sk_nil 2 665267029889 2902319178240000 61 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 963404509529 4190781688320000 73 NB :=
  (chkN_sound [] sk_nil 2 963404509529 4190781688320000 73 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 15097987751 65570611200000 81 NB :=
  (chkN_sound [] sk_nil 2 15097987751 65570611200000 81 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 1513812164249 6566077079040000 91 NB :=
  (chkN_sound [] sk_nil 2 1513812164249 6566077079040000 91 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 1949551557569 8444675089920000 103 NB :=
  (chkN_sound [] sk_nil 2 1949551557569 8444675089920000 103 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 19684718207 85241794560000 105 NB :=
  (chkN_sound [] sk_nil 2 19684718207 85241794560000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near132 : Good 3 191113769 819632640000 39 NB :=
  (good_split (chkN_sound [(2, 665267029889, 2902319178240000, 61), (2, 963404509529, 4190781688320000, 73), (2, 15097987751, 65570611200000, 81), (2, 1513812164249, 6566077079040000, 91), (2, 1949551557569, 8444675089920000, 103), (2, 19684718207, 85241794560000, 105)] (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 sk_nil)))))) 3 191113769 819632640000 39 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 191113769 819632640000 113 NB (by decide +kernel) rfl (by decide)))

private theorem near133 : Good 3 12899136173 55107164544000 45 NB :=
  (chkN_sound [] sk_nil 3 12899136173 55107164544000 45 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 4109261648723 17744362106880000 81 NB :=
  (chkN_sound [] sk_nil 2 4109261648723 17744362106880000 81 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 57416763173 247780032384000 85 NB :=
  (chkN_sound [] sk_nil 2 57416763173 247780032384000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near136 : Good 3 8334557 35534208000 49 NB :=
  (good_split (chkN_sound [(2, 4109261648723, 17744362106880000, 81), (2, 57416763173, 247780032384000, 85)] (sk_cons near134 (sk_cons near135 sk_nil)) 3 8334557 35534208000 49 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8334557 35534208000 85 NB (by decide +kernel) rfl (by decide)))

private theorem near137 : Good 3 13133813 55749504000 61 NB :=
  (chkN_sound [] sk_nil 3 13133813 55749504000 61 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 3 230153 976128000 63 NB :=
  (chkN_sound [] sk_nil 3 230153 976128000 63 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 3 1134778799 4806958080000 69 NB :=
  (chkN_sound [] sk_nil 3 1134778799 4806958080000 69 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 3 19019693 80499072000 73 NB :=
  (chkN_sound [] sk_nil 3 19019693 80499072000 73 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 3 275429 1165056000 75 NB :=
  (chkN_sound [] sk_nil 3 275429 1165056000 75 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 3 1467761141 6209748480000 75 NB :=
  (chkN_sound [] sk_nil 3 1467761141 6209748480000 75 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 3 298067 1259520000 81 NB :=
  (chkN_sound [] sk_nil 3 298067 1259520000 81 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 3 1860236147 7861923840000 81 NB :=
  (chkN_sound [] sk_nil 3 1860236147 7861923840000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 4 3773 15744000 17 NB :=
  (good_split (chkN_sound [(3, 1055840093, 4606080384000, 25), (3, 3173093, 13713024000, 31), (3, 2668571213, 11533125504000, 31), (3, 116963, 503808000, 33), (3, 112401443, 484663296000, 33), (3, 139601, 598272000, 39), (3, 191113769, 819632640000, 39), (3, 12899136173, 55107164544000, 45), (3, 8334557, 35534208000, 49), (3, 13133813, 55749504000, 61)] (sk_cons near70 (sk_cons near81 (sk_cons near85 (sk_cons near100 (sk_cons near111 (sk_cons near125 (sk_cons near132 (sk_cons near133 (sk_cons near136 (sk_cons near137 sk_nil)))))))))) 4 3773 15744000 17 61 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 230153, 976128000, 63), (3, 1134778799, 4806958080000, 69), (3, 19019693, 80499072000, 73), (3, 275429, 1165056000, 75), (3, 1467761141, 6209748480000, 75), (3, 298067, 1259520000, 81), (3, 1860236147, 7861923840000, 81)] (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 sk_nil))))))) 4 3773 15744000 61 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3773 15744000 81 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 2 104048892563 455052988416000 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 104048892563 455052988416000 273 1993 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 104048892563 455052988416000 1993 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near147 : Good 2 106352558081 465090921984000 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 106352558081 465090921984000 279 1999 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 106352558081 465090921984000 1999 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near148 : Good 2 108656223599 475128855552000 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 108656223599 475128855552000 285 2005 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 108656223599 475128855552000 2005 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near149 : Good 2 120174551189 525318523392000 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 120174551189 525318523392000 315 1843 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 120174551189 525318523392000 1843 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 2 127085547743 555432324096000 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 127085547743 555432324096000 333 1705 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 127085547743 555432324096000 1705 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near151 : Good 2 129389213261 565470257664000 339 NB :=
  (good_split (chkN_sound [] sk_nil 2 129389213261 565470257664000 339 1663 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 129389213261 565470257664000 1663 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near152 : Good 2 138603875333 605621991936000 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 138603875333 605621991936000 363 1579 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 138603875333 605621991936000 1579 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near153 : Good 2 140907540851 615659925504000 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 140907540851 615659925504000 369 1585 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 140907540851 615659925504000 1585 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near154 : Good 2 145514871887 635735792640000 381 NB :=
  (good_split (chkN_sound [] sk_nil 2 145514871887 635735792640000 381 1551 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 145514871887 635735792640000 1551 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 2 152425868441 665849593344000 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 152425868441 665849593344000 399 1519 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 152425868441 665849593344000 1519 NB (by decide +kernel) rfl (by decide)))

private theorem near156 : Good 2 157033199477 685925460480000 411 NB :=
  (chkN_sound [] sk_nil 2 157033199477 685925460480000 411 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 161640530513 706001327616000 423 NB :=
  (chkN_sound [] sk_nil 2 161640530513 706001327616000 423 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 175462523621 766228929024000 459 NB :=
  (chkN_sound [] sk_nil 2 175462523621 766228929024000 459 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 186980851211 816418596864000 489 NB :=
  (chkN_sound [] sk_nil 2 186980851211 816418596864000 489 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 189284516729 826456530432000 495 NB :=
  (chkN_sound [] sk_nil 2 189284516729 826456530432000 495 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 191588182247 836494464000000 501 NB :=
  (chkN_sound [] sk_nil 2 191588182247 836494464000000 501 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 200802844319 876646198272000 525 NB :=
  (chkN_sound [] sk_nil 2 200802844319 876646198272000 525 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 203106509837 886684131840000 531 NB :=
  (chkN_sound [] sk_nil 2 203106509837 886684131840000 531 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 207713840873 906759998976000 543 NB :=
  (chkN_sound [] sk_nil 2 207713840873 906759998976000 543 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 226143165017 987063467520000 591 NB :=
  (chkN_sound [] sk_nil 2 226143165017 987063467520000 591 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 242268823643 1057329002496000 633 NB :=
  (chkN_sound [] sk_nil 2 242268823643 1057329002496000 633 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 281431137449 1227973873152000 735 NB :=
  (chkN_sound [] sk_nil 2 281431137449 1227973873152000 735 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 283734802967 1238011806720000 741 NB :=
  (chkN_sound [] sk_nil 2 283734802967 1238011806720000 741 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near169 : Good 3 383944253 1672988928000 31 NB :=
  (good_split (chkN_sound [(2, 104048892563, 455052988416000, 273), (2, 106352558081, 465090921984000, 279), (2, 108656223599, 475128855552000, 285), (2, 120174551189, 525318523392000, 315), (2, 127085547743, 555432324096000, 333), (2, 129389213261, 565470257664000, 339), (2, 138603875333, 605621991936000, 363), (2, 140907540851, 615659925504000, 369), (2, 145514871887, 635735792640000, 381), (2, 152425868441, 665849593344000, 399)] (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 sk_nil)))))))))) 3 383944253 1672988928000 31 399 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 157033199477, 685925460480000, 411), (2, 161640530513, 706001327616000, 423), (2, 175462523621, 766228929024000, 459), (2, 186980851211, 816418596864000, 489), (2, 189284516729, 826456530432000, 495), (2, 191588182247, 836494464000000, 501), (2, 200802844319, 876646198272000, 525), (2, 203106509837, 886684131840000, 531), (2, 207713840873, 906759998976000, 543), (2, 226143165017, 987063467520000, 591)] (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 sk_nil)))))))))) 3 383944253 1672988928000 399 591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 242268823643, 1057329002496000, 633)] (sk_cons near166 sk_nil) 3 383944253 1672988928000 591 641 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 281431137449, 1227973873152000, 735), (2, 283734802967, 1238011806720000, 741)] (sk_cons near167 (sk_cons near168 sk_nil)) 3 383944253 1672988928000 641 741 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 383944253 1672988928000 741 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near170 : Good 2 2137030973 9342615552000 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 2137030973 9342615552000 153 1873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2137030973 9342615552000 1873 2909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2137030973 9342615552000 2909 3861 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2137030973 9342615552000 3861 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 2 2221946111 9711403008000 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 2221946111 9711403008000 159 1627 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2221946111 9711403008000 1627 2601 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2221946111 9711403008000 2601 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 2 2306861249 10080190464000 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 2306861249 10080190464000 165 1491 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2306861249 10080190464000 1491 NB (by decide +kernel) rfl (by decide)))

private theorem near173 : Good 2 394699713947 1724511608832000 169 NB :=
  (chkN_sound [] sk_nil 2 394699713947 1724511608832000 169 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 423570860867 1850268131328000 175 NB :=
  (chkN_sound [] sk_nil 2 423570860867 1850268131328000 175 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 2731436939 11924127744000 195 NB :=
  (chkN_sound [] sk_nil 2 2731436939 11924127744000 195 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 549245265107 2397548716032000 199 NB :=
  (chkN_sound [] sk_nil 2 549245265107 2397548716032000 199 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 2816352077 12292915200000 201 NB :=
  (chkN_sound [] sk_nil 2 2816352077 12292915200000 201 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 2986182353 13030490112000 213 NB :=
  (chkN_sound [] sk_nil 2 2986182353 13030490112000 213 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 3240927767 14136852480000 231 NB :=
  (chkN_sound [] sk_nil 2 3240927767 14136852480000 231 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 934759991627 4075531640832000 259 NB :=
  (chkN_sound [] sk_nil 2 934759991627 4075531640832000 259 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 1024090716803 4464233619456000 271 NB :=
  (chkN_sound [] sk_nil 2 1024090716803 4464233619456000 271 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 3835333733 16718364672000 273 NB :=
  (chkN_sound [] sk_nil 2 3835333733 16718364672000 273 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 3920248871 17087152128000 279 NB :=
  (chkN_sound [] sk_nil 2 3920248871 17087152128000 279 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 1117497368603 4870637395968000 283 NB :=
  (chkN_sound [] sk_nil 2 1117497368603 4870637395968000 283 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 4005164009 17455939584000 285 NB :=
  (chkN_sound [] sk_nil 2 4005164009 17455939584000 285 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 4090079147 17824727040000 291 NB :=
  (chkN_sound [] sk_nil 2 4090079147 17824727040000 291 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 1214979947027 5294742970368000 295 NB :=
  (chkN_sound [] sk_nil 2 1214979947027 5294742970368000 295 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 1368846177083 5964092203008000 313 NB :=
  (chkN_sound [] sk_nil 2 1368846177083 5964092203008000 313 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 4429739699 19299876864000 315 NB :=
  (chkN_sound [] sk_nil 2 4429739699 19299876864000 315 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 2076019446347 9039779586048000 385 NB :=
  (chkN_sound [] sk_nil 2 2076019446347 9039779586048000 385 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 5618551631 24462901248000 399 NB :=
  (chkN_sound [] sk_nil 2 5618551631 24462901248000 399 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 5788381907 25200476160000 411 NB :=
  (chkN_sound [] sk_nil 2 5788381907 25200476160000 411 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 2484631090403 10816597549056000 421 NB :=
  (chkN_sound [] sk_nil 2 2484631090403 10816597549056000 421 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near194 : Good 3 14152523 61464576000 33 NB :=
  (good_split (chkN_sound [(2, 2137030973, 9342615552000, 153), (2, 2221946111, 9711403008000, 159), (2, 2306861249, 10080190464000, 165), (2, 394699713947, 1724511608832000, 169), (2, 423570860867, 1850268131328000, 175), (2, 2731436939, 11924127744000, 195), (2, 549245265107, 2397548716032000, 199), (2, 2816352077, 12292915200000, 201), (2, 2986182353, 13030490112000, 213), (2, 3240927767, 14136852480000, 231)] (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 sk_nil)))))))))) 3 14152523 61464576000 33 231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 934759991627, 4075531640832000, 259), (2, 1024090716803, 4464233619456000, 271), (2, 3835333733, 16718364672000, 273), (2, 3920248871, 17087152128000, 279), (2, 1117497368603, 4870637395968000, 283), (2, 4005164009, 17455939584000, 285), (2, 4090079147, 17824727040000, 291), (2, 1214979947027, 5294742970368000, 295), (2, 1368846177083, 5964092203008000, 313), (2, 4429739699, 19299876864000, 315)] (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 sk_nil)))))))))) 3 14152523 61464576000 231 315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2076019446347, 9039779586048000, 385), (2, 5618551631, 24462901248000, 399), (2, 5788381907, 25200476160000, 411), (2, 2484631090403, 10816597549056000, 421)] (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 sk_nil)))) 3 14152523 61464576000 315 421 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14152523 61464576000 421 NB (by decide +kernel) rfl (by decide)))))

private theorem near195 : Good 3 13600574603 59128922112000 33 NB :=
  (chkN_sound [] sk_nil 3 13600574603 59128922112000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near196 : Good 2 116367065969 508953580032000 85 NB :=
  (good_split (chkN_sound [] sk_nil 2 116367065969 508953580032000 85 1805 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 116367065969 508953580032000 1805 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near197 : Good 2 133799322041 584716353024000 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 133799322041 584716353024000 91 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 133799322041 584716353024000 1515 NB (by decide +kernel) rfl (by decide)))

private theorem near198 : Good 2 172312445921 752007562752000 103 NB :=
  (chkN_sound [] sk_nil 2 172312445921 752007562752000 103 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 1739847263 7590875136000 105 NB :=
  (chkN_sound [] sk_nil 2 1739847263 7590875136000 105 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 289878824081 1262201958912000 133 NB :=
  (chkN_sound [] sk_nil 2 289878824081 1262201958912000 133 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 2550649871 11094355968000 153 NB :=
  (chkN_sound [] sk_nil 2 2550649871 11094355968000 153 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 2652000197 11532291072000 159 NB :=
  (chkN_sound [] sk_nil 2 2652000197 11532291072000 159 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 2753350523 11970226176000 165 NB :=
  (chkN_sound [] sk_nil 2 2753350523 11970226176000 165 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 471093206969 2047857535488000 169 NB :=
  (chkN_sound [] sk_nil 2 471093206969 2047857535488000 169 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 505552317809 2197193405952000 175 NB :=
  (chkN_sound [] sk_nil 2 505552317809 2197193405952000 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near206 : Good 3 16891721 72989184000 39 NB :=
  (good_split (chkN_sound [(2, 116367065969, 508953580032000, 85), (2, 133799322041, 584716353024000, 91), (2, 172312445921, 752007562752000, 103), (2, 1739847263, 7590875136000, 105), (2, 289878824081, 1262201958912000, 133), (2, 2550649871, 11094355968000, 153), (2, 2652000197, 11532291072000, 159), (2, 2753350523, 11970226176000, 165), (2, 471093206969, 2047857535488000, 169), (2, 505552317809, 2197193405952000, 175)] (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 sk_nil)))))))))) 3 16891721 72989184000 39 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 16891721 72989184000 175 NB (by decide +kernel) rfl (by decide)))

private theorem near207 : Good 2 3769336865987 16399209861120000 165 NB :=
  (chkN_sound [] sk_nil 2 3769336865987 16399209861120000 165 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 4601828443751 19999036416000000 201 NB :=
  (chkN_sound [] sk_nil 2 4601828443751 19999036416000000 201 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 4879325636339 21198978600960000 213 NB :=
  (chkN_sound [] sk_nil 2 4879325636339 21198978600960000 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near210 : Good 3 23124766049 99995182080000 39 NB :=
  (good_split (chkN_sound [(2, 3769336865987, 16399209861120000, 165), (2, 4601828443751, 19999036416000000, 201), (2, 4879325636339, 21198978600960000, 213)] (sk_cons near207 (sk_cons near208 (sk_cons near209 sk_nil))) 3 23124766049 99995182080000 39 221 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 23124766049 99995182080000 221 NB (by decide +kernel) rfl (by decide)))

private theorem near211 : Good 2 67568253599 294791789568000 69 NB :=
  (chkN_sound [] sk_nil 2 67568253599 294791789568000 69 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 79670030363 346813870080000 81 NB :=
  (chkN_sound [] sk_nil 2 79670030363 346813870080000 81 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 10287518730797 44665291292928000 103 NB :=
  (chkN_sound [] sk_nil 2 10287518730797 44665291292928000 103 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 103873583891 450858031104000 105 NB :=
  (chkN_sound [] sk_nil 2 103873583891 450858031104000 105 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 12877298958293 55850038603008000 115 NB :=
  (chkN_sound [] sk_nil 2 12877298958293 55850038603008000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near216 : Good 3 1008481397 4335173376000 49 NB :=
  (good_split (chkN_sound [(2, 67568253599, 294791789568000, 69), (2, 79670030363, 346813870080000, 81), (2, 10287518730797, 44665291292928000, 103), (2, 103873583891, 450858031104000, 105), (2, 12877298958293, 55850038603008000, 115)] (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 sk_nil))))) 3 1008481397 4335173376000 49 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1008481397 4335173376000 125 NB (by decide +kernel) rfl (by decide)))

private theorem near217 : Good 2 163686711419 707349706752000 105 NB :=
  (chkN_sound [] sk_nil 2 163686711419 707349706752000 105 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 201827304371 870584254464000 129 NB :=
  (chkN_sound [] sk_nil 2 201827304371 870584254464000 129 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 3 1589191373 6801439488000 61 NB :=
  (chkN_sound [(2, 163686711419, 707349706752000, 105), (2, 201827304371, 870584254464000, 129)] (sk_cons near217 (sk_cons near218 sk_nil)) 3 1589191373 6801439488000 61 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 3 30587711 130612224000 69 NB :=
  (chkN_sound [] sk_nil 3 30587711 130612224000 69 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 3 33326909 142136832000 75 NB :=
  (chkN_sound [] sk_nil 3 33326909 142136832000 75 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 3 36066107 153661440000 81 NB :=
  (chkN_sound [] sk_nil 3 36066107 153661440000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near223 : Good 4 456533 1920768000 17 NB :=
  (good_split (chkN_sound [(3, 383944253, 1672988928000, 31), (3, 14152523, 61464576000, 33), (3, 13600574603, 59128922112000, 33), (3, 16891721, 72989184000, 39), (3, 23124766049, 99995182080000, 39), (3, 1008481397, 4335173376000, 49), (3, 1589191373, 6801439488000, 61), (3, 30587711, 130612224000, 69), (3, 33326909, 142136832000, 75), (3, 36066107, 153661440000, 81)] (sk_cons near169 (sk_cons near194 (sk_cons near195 (sk_cons near206 (sk_cons near210 (sk_cons near216 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 sk_nil)))))))))) 4 456533 1920768000 17 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 456533 1920768000 81 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near224 : Good 2 30728779697 134385273600000 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 30728779697 134385273600000 213 1933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30728779697 134385273600000 1933 3653 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30728779697 134385273600000 3653 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near225 : Good 2 33350192183 145795344000000 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 33350192183 145795344000000 231 1915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33350192183 145795344000000 1915 2891 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33350192183 145795344000000 2891 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near226 : Good 2 39466821317 172418841600000 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 39466821317 172418841600000 273 1501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39466821317 172418841600000 1501 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near227 : Good 2 40340625479 176222198400000 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 40340625479 176222198400000 279 1459 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40340625479 176222198400000 1459 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near228 : Good 2 41214429641 180025555200000 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 41214429641 180025555200000 285 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41214429641 180025555200000 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near229 : Good 2 45583450451 199042339200000 315 NB :=
  (chkN_sound [] sk_nil 2 45583450451 199042339200000 315 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 48204862937 210452409600000 333 NB :=
  (chkN_sound [] sk_nil 2 48204862937 210452409600000 333 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 49078667099 214255766400000 339 NB :=
  (chkN_sound [] sk_nil 2 49078667099 214255766400000 339 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 52573883747 229469193600000 363 NB :=
  (chkN_sound [] sk_nil 2 52573883747 229469193600000 363 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 53447687909 233272550400000 369 NB :=
  (chkN_sound [] sk_nil 2 53447687909 233272550400000 369 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 59564317043 259896048000000 411 NB :=
  (chkN_sound [] sk_nil 2 59564317043 259896048000000 411 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 61311925367 267502761600000 423 NB :=
  (chkN_sound [] sk_nil 2 61311925367 267502761600000 423 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near236 : Good 3 145634027 633892800000 31 NB :=
  (good_split (chkN_sound [(2, 30728779697, 134385273600000, 213), (2, 33350192183, 145795344000000, 231), (2, 39466821317, 172418841600000, 273), (2, 40340625479, 176222198400000, 279), (2, 41214429641, 180025555200000, 285), (2, 45583450451, 199042339200000, 315), (2, 48204862937, 210452409600000, 333), (2, 49078667099, 214255766400000, 339), (2, 52573883747, 229469193600000, 363), (2, 53447687909, 233272550400000, 369)] (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 sk_nil)))))))))) 3 145634027 633892800000 31 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 59564317043, 259896048000000, 411), (2, 61311925367, 267502761600000, 423)] (sk_cons near234 (sk_cons near235 sk_nil)) 3 145634027 633892800000 369 431 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 145634027 633892800000 431 515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 145634027 633892800000 515 NB (by decide +kernel) rfl (by decide)))))

private theorem near237 : Good 2 1313473289513 5742054539520000 313 NB :=
  (chkN_sound [] sk_nil 2 1313473289513 5742054539520000 313 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 1321920063079 5778862581440000 315 NB :=
  (chkN_sound [] sk_nil 2 1321920063079 5778862581440000 315 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 1338813610211 5852478665280000 319 NB :=
  (chkN_sound [] sk_nil 2 1338813610211 5852478665280000 319 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 1397941025173 6110134958720000 333 NB :=
  (chkN_sound [] sk_nil 2 1397941025173 6110134958720000 333 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 1423281345871 6220559084480000 339 NB :=
  (chkN_sound [] sk_nil 2 1423281345871 6220559084480000 339 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 1490855534399 6515023419840000 355 NB :=
  (chkN_sound [] sk_nil 2 1490855534399 6515023419840000 355 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 1524642628663 6662255587520000 363 NB :=
  (chkN_sound [] sk_nil 2 1524642628663 6662255587520000 363 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 1549982949361 6772679713280000 369 NB :=
  (chkN_sound [] sk_nil 2 1549982949361 6772679713280000 369 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near245 : Good 3 4223386783 18404020960000 31 NB :=
  (good_split (chkN_sound [(2, 1313473289513, 5742054539520000, 313), (2, 1321920063079, 5778862581440000, 315), (2, 1338813610211, 5852478665280000, 319), (2, 1397941025173, 6110134958720000, 333), (2, 1423281345871, 6220559084480000, 339), (2, 1490855534399, 6515023419840000, 355), (2, 1524642628663, 6662255587520000, 363), (2, 1549982949361, 6772679713280000, 369)] (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 sk_nil)))))))) 3 4223386783 18404020960000 31 371 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4223386783 18404020960000 371 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near246 : Good 2 23195985197 101422848000000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 23195985197 101422848000000 151 1871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23195985197 101422848000000 1871 3219 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23195985197 101422848000000 3219 4171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23195985197 101422848000000 4171 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near247 : Good 2 23507340703 102775152640000 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 23507340703 102775152640000 153 1873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23507340703 102775152640000 1873 2813 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23507340703 102775152640000 2813 3573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23507340703 102775152640000 3573 4333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23507340703 102775152640000 4333 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near248 : Good 2 24441407221 106832066560000 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 24441407221 106832066560000 159 1615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24441407221 106832066560000 1615 2363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24441407221 106832066560000 2363 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near249 : Good 2 25375473739 110888980480000 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 25375473739 110888980480000 165 1425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25375473739 110888980480000 1425 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near250 : Good 2 26932251269 117650503680000 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 26932251269 117650503680000 175 1403 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 26932251269 117650503680000 1403 NB (by decide +kernel) rfl (by decide)))

private theorem near251 : Good 2 29734450823 129821245440000 193 NB :=
  (chkN_sound [] sk_nil 2 29734450823 129821245440000 193 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 30045806329 131173550080000 195 NB :=
  (chkN_sound [] sk_nil 2 30045806329 131173550080000 195 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 30979872847 135230464000000 201 NB :=
  (chkN_sound [] sk_nil 2 30979872847 135230464000000 201 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 32848005883 143344291840000 213 NB :=
  (chkN_sound [] sk_nil 2 32848005883 143344291840000 213 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 35338849931 154162728960000 229 NB :=
  (chkN_sound [] sk_nil 2 35338849931 154162728960000 229 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 35650205437 155515033600000 231 NB :=
  (chkN_sound [] sk_nil 2 35650205437 155515033600000 231 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 42188671063 183913431040000 273 NB :=
  (chkN_sound [] sk_nil 2 42188671063 183913431040000 273 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 43122737581 187970344960000 279 NB :=
  (chkN_sound [] sk_nil 2 43122737581 187970344960000 279 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 43745448593 190674954240000 283 NB :=
  (chkN_sound [] sk_nil 2 43745448593 190674954240000 283 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 44056804099 192027258880000 285 NB :=
  (chkN_sound [] sk_nil 2 44056804099 192027258880000 285 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 44990870617 196084172800000 291 NB :=
  (chkN_sound [] sk_nil 2 44990870617 196084172800000 291 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 48415781183 210959523840000 313 NB :=
  (chkN_sound [] sk_nil 2 48415781183 210959523840000 313 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 48727136689 212311828480000 315 NB :=
  (chkN_sound [] sk_nil 2 48727136689 212311828480000 315 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 49349847701 215016437760000 319 NB :=
  (chkN_sound [] sk_nil 2 49349847701 215016437760000 319 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 51529336243 224482570240000 333 NB :=
  (chkN_sound [] sk_nil 2 51529336243 224482570240000 333 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 61804067941 269108623360000 399 NB :=
  (chkN_sound [] sk_nil 2 61804067941 269108623360000 399 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 62426778953 271813232640000 403 NB :=
  (chkN_sound [] sk_nil 2 62426778953 271813232640000 403 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 65540334013 285336279040000 423 NB :=
  (chkN_sound [] sk_nil 2 65540334013 285336279040000 423 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near269 : Good 3 155677753 676152320000 33 NB :=
  (good_split (chkN_sound [(2, 23195985197, 101422848000000, 151), (2, 23507340703, 102775152640000, 153), (2, 24441407221, 106832066560000, 159), (2, 25375473739, 110888980480000, 165), (2, 26932251269, 117650503680000, 175), (2, 29734450823, 129821245440000, 193), (2, 30045806329, 131173550080000, 195), (2, 30979872847, 135230464000000, 201), (2, 32848005883, 143344291840000, 213), (2, 35338849931, 154162728960000, 229)] (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 sk_nil)))))))))) 3 155677753 676152320000 33 229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 35650205437, 155515033600000, 231), (2, 42188671063, 183913431040000, 273), (2, 43122737581, 187970344960000, 279), (2, 43745448593, 190674954240000, 283), (2, 44056804099, 192027258880000, 285), (2, 44990870617, 196084172800000, 291), (2, 48415781183, 210959523840000, 313), (2, 48727136689, 212311828480000, 315), (2, 49349847701, 215016437760000, 319), (2, 51529336243, 224482570240000, 333)] (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 sk_nil)))))))))) 3 155677753 676152320000 229 333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 61804067941, 269108623360000, 399), (2, 62426778953, 271813232640000, 403), (2, 65540334013, 285336279040000, 423)] (sk_cons near266 (sk_cons near267 (sk_cons near268 sk_nil))) 3 155677753 676152320000 333 425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 155677753 676152320000 425 NB (by decide +kernel) rfl (by decide)))))

private theorem near270 : Good 2 1105156368547 4825825886400000 231 NB :=
  (chkN_sound [] sk_nil 2 1105156368547 4825825886400000 231 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 1307848802953 5707063656960000 273 NB :=
  (chkN_sound [] sk_nil 2 1307848802953 5707063656960000 273 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 1336804865011 5832954767040000 279 NB :=
  (chkN_sound [] sk_nil 2 1336804865011 5832954767040000 279 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 1365760927069 5958845877120000 285 NB :=
  (chkN_sound [] sk_nil 2 1365760927069 5958845877120000 285 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 1394716989127 6084736987200000 291 NB :=
  (chkN_sound [] sk_nil 2 1394716989127 6084736987200000 291 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 1915926106171 8350776968640000 399 NB :=
  (chkN_sound [] sk_nil 2 1915926106171 8350776968640000 399 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 2031750354403 8854341408960000 423 NB :=
  (chkN_sound [] sk_nil 2 2031750354403 8854341408960000 423 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near277 : Good 3 4826010343 20981851680000 33 NB :=
  (good_split (chkN_sound [(2, 1105156368547, 4825825886400000, 231), (2, 1307848802953, 5707063656960000, 273), (2, 1336804865011, 5832954767040000, 279), (2, 1365760927069, 5958845877120000, 285), (2, 1394716989127, 6084736987200000, 291)] (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 sk_nil))))) 3 4826010343 20981851680000 33 299 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1915926106171, 8350776968640000, 399), (2, 2031750354403, 8854341408960000, 423)] (sk_cons near275 (sk_cons near276 sk_nil)) 3 4826010343 20981851680000 299 437 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4826010343 20981851680000 437 NB (by decide +kernel) rfl (by decide))))

private theorem near278 : Good 2 18766702031 81898949760000 103 NB :=
  (chkN_sound [] sk_nil 2 18766702031 81898949760000 103 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 1895436905131 8272596856640000 103 NB :=
  (chkN_sound [] sk_nil 2 1895436905131 8272596856640000 103 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 19138319893 83504811520000 105 NB :=
  (chkN_sound [] sk_nil 2 19138319893 83504811520000 105 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 1971246948979 8601798517440000 105 NB :=
  (chkN_sound [] sk_nil 2 1971246948979 8601798517440000 105 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 20996409203 91534120320000 115 NB :=
  (chkN_sound [] sk_nil 2 20996409203 91534120320000 115 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 2372594239939 10344158527040000 115 NB :=
  (chkN_sound [] sk_nil 2 2372594239939 10344158527040000 115 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 23597734237 102775152640000 129 NB :=
  (chkN_sound [] sk_nil 2 23597734237 102775152640000 129 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 2996912248099 13053247316160000 129 NB :=
  (chkN_sound [] sk_nil 2 2996912248099 13053247316160000 129 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 3188667064891 13885083707840000 133 NB :=
  (chkN_sound [] sk_nil 2 3188667064891 13885083707840000 133 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 25455823547 110804461440000 139 NB :=
  (chkN_sound [] sk_nil 2 25455823547 110804461440000 139 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 29172002167 126863079040000 159 NB :=
  (chkN_sound [] sk_nil 2 29172002167 126863079040000 159 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 30286855753 131680664320000 165 NB :=
  (chkN_sound [] sk_nil 2 30286855753 131680664320000 165 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 5182025276659 22527831700160000 169 NB :=
  (chkN_sound [] sk_nil 2 5182025276659 22527831700160000 169 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 32144945063 139709973120000 175 NB :=
  (chkN_sound [] sk_nil 2 32144945063 139709973120000 175 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 5561075495899 24170628280640000 175 NB :=
  (chkN_sound [] sk_nil 2 5561075495899 24170628280640000 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near293 : Good 3 185808931 802930880000 39 NB :=
  (good_split (chkN_sound [(2, 18766702031, 81898949760000, 103), (2, 1895436905131, 8272596856640000, 103), (2, 19138319893, 83504811520000, 105), (2, 1971246948979, 8601798517440000, 105), (2, 20996409203, 91534120320000, 115), (2, 2372594239939, 10344158527040000, 115), (2, 23597734237, 102775152640000, 129), (2, 2996912248099, 13053247316160000, 129), (2, 3188667064891, 13885083707840000, 133), (2, 25455823547, 110804461440000, 139)] (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 sk_nil)))))))))) 3 185808931 802930880000 39 139 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 29172002167, 126863079040000, 159), (2, 30286855753, 131680664320000, 165), (2, 5182025276659, 22527831700160000, 169), (2, 32144945063, 139709973120000, 175), (2, 5561075495899, 24170628280640000, 175)] (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 sk_nil))))) 3 185808931 802930880000 139 185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 185808931 802930880000 185 NB (by decide +kernel) rfl (by decide))))

private theorem near294 : Good 2 677836002151 2959899040320000 75 NB :=
  (chkN_sound [] sk_nil 2 677836002151 2959899040320000 75 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 733548550273 3199890854400000 81 NB :=
  (chkN_sound [] sk_nil 2 733548550273 3199890854400000 81 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 1457811675859 6319784437440000 159 NB :=
  (chkN_sound [] sk_nil 2 1457811675859 6319784437440000 159 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 1513524223981 6559776251520000 165 NB :=
  (chkN_sound [] sk_nil 2 1513524223981 6559776251520000 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near298 : Good 3 9285424687 39998635680000 45 NB :=
  (good_split (chkN_sound [(2, 677836002151, 2959899040320000, 75), (2, 733548550273, 3199890854400000, 81), (2, 1457811675859, 6319784437440000, 159), (2, 1513524223981, 6559776251520000, 165)] (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 sk_nil)))) 3 9285424687 39998635680000 45 189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9285424687 39998635680000 189 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near299 : Good 2 14397681221 62882165760000 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 14397681221 62882165760000 63 1305 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14397681221 62882165760000 1305 NB (by decide +kernel) rfl (by decide)))

private theorem near300 : Good 2 15813846587 68967536640000 69 NB :=
  (chkN_sound [] sk_nil 2 15813846587 68967536640000 69 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 17230011953 75052907520000 75 NB :=
  (chkN_sound [] sk_nil 2 17230011953 75052907520000 75 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 18646177319 81138278400000 81 NB :=
  (chkN_sound [] sk_nil 2 18646177319 81138278400000 81 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 1625993867729 7072215191040000 85 NB :=
  (chkN_sound [] sk_nil 2 1625993867729 7072215191040000 85 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 1869574310681 8124984353280000 91 NB :=
  (chkN_sound [] sk_nil 2 1869574310681 8124984353280000 91 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 2407717149761 10449596029440000 103 NB :=
  (chkN_sound [] sk_nil 2 2407717149761 10449596029440000 103 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 24310838783 105479761920000 105 NB :=
  (chkN_sound [] sk_nil 2 24310838783 105479761920000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near307 : Good 3 236027561 1014228480000 49 NB :=
  (good_split (chkN_sound [(2, 14397681221, 62882165760000, 63), (2, 15813846587, 68967536640000, 69), (2, 17230011953, 75052907520000, 75), (2, 18646177319, 81138278400000, 81), (2, 1625993867729, 7072215191040000, 85), (2, 1869574310681, 8124984353280000, 91), (2, 2407717149761, 10449596029440000, 103), (2, 24310838783, 105479761920000, 105)] (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 sk_nil)))))))) 3 236027561 1014228480000 49 127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 236027561 1014228480000 127 NB (by decide +kernel) rfl (by decide)))

private theorem near308 : Good 2 743250789589 3242911045760000 69 NB :=
  (chkN_sound [] sk_nil 2 743250789589 3242911045760000 69 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 59116171010743 257668358532960000 75 NB :=
  (chkN_sound [] sk_nil 2 59116171010743 257668358532960000 75 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 1519781465279 6581201828160000 139 NB :=
  (chkN_sound [] sk_nil 2 1519781465279 6581201828160000 139 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 1652901009683 7153480248000000 151 NB :=
  (chkN_sound [] sk_nil 2 1652901009683 7153480248000000 151 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 1675087600417 7248859984640000 153 NB :=
  (chkN_sound [] sk_nil 2 1675087600417 7248859984640000 153 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 1741647372619 7534999194560000 159 NB :=
  (chkN_sound [] sk_nil 2 1741647372619 7534999194560000 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near314 : Good 3 11093295367 47689868320000 49 NB :=
  (good_split (chkN_sound [(2, 743250789589, 3242911045760000, 69), (2, 59116171010743, 257668358532960000, 75)] (sk_cons near308 (sk_cons near309 sk_nil)) 3 11093295367 47689868320000 49 75 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1519781465279, 6581201828160000, 139), (2, 1652901009683, 7153480248000000, 151), (2, 1675087600417, 7248859984640000, 153), (2, 1741647372619, 7534999194560000, 159)] (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 sk_nil)))) 3 11093295367 47689868320000 75 163 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11093295367 47689868320000 163 NB (by decide +kernel) rfl (by decide))))

private theorem near315 : Good 2 23406903443 101422848000000 81 NB :=
  (chkN_sound [] sk_nil 2 23406903443 101422848000000 81 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 2041141238213 8840268988800000 85 NB :=
  (chkN_sound [] sk_nil 2 2041141238213 8840268988800000 85 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 2346912432557 10156230441600000 91 NB :=
  (chkN_sound [] sk_nil 2 2346912432557 10156230441600000 91 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 30517861451 131849702400000 105 NB :=
  (chkN_sound [] sk_nil 2 30517861451 131849702400000 105 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 3783325950173 16332881884800000 115 NB :=
  (chkN_sound [] sk_nil 2 3783325950173 16332881884800000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near320 : Good 3 296289917 1267785600000 61 NB :=
  (good_split (chkN_sound [(2, 23406903443, 101422848000000, 81), (2, 2041141238213, 8840268988800000, 85), (2, 2346912432557, 10156230441600000, 91), (2, 30517861451, 131849702400000, 105), (2, 3783325950173, 16332881884800000, 115)] (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 sk_nil))))) 3 296289917 1267785600000 61 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 296289917 1267785600000 123 NB (by decide +kernel) rfl (by decide)))

private theorem near321 : Good 2 1765591615403 7631688976320000 103 NB :=
  (chkN_sound [] sk_nil 2 1765591615403 7631688976320000 103 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 1800553825609 7781329936640000 105 NB :=
  (chkN_sound [] sk_nil 2 1800553825609 7781329936640000 105 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 1975364876639 8529534738240000 115 NB :=
  (chkN_sound [] sk_nil 2 1975364876639 8529534738240000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near324 : Good 3 17481105103 74820480160000 61 NB :=
  (good_split (chkN_sound [(2, 1765591615403, 7631688976320000, 103), (2, 1800553825609, 7781329936640000, 105), (2, 1975364876639, 8529534738240000, 115)] (sk_cons near321 (sk_cons near322 (sk_cons near323 sk_nil))) 3 17481105103 74820480160000 61 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17481105103 74820480160000 133 NB (by decide +kernel) rfl (by decide)))

private theorem near325 : Good 2 24200357797 104803609600000 81 NB :=
  (chkN_sound [] sk_nil 2 24200357797 104803609600000 81 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 2110332466627 9134944621760000 85 NB :=
  (chkN_sound [] sk_nil 2 2110332466627 9134944621760000 85 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 2426468786203 10494771456320000 91 NB :=
  (chkN_sound [] sk_nil 2 2426468786203 10494771456320000 91 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 2882293246987 12454598955840000 99 NB :=
  (chkN_sound [] sk_nil 2 2882293246987 12454598955840000 99 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 30939697943 133624602240000 103 NB :=
  (chkN_sound [] sk_nil 2 30939697943 133624602240000 103 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 3124909492243 13497394871360000 103 NB :=
  (chkN_sound [] sk_nil 2 3124909492243 13497394871360000 103 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 31552365229 136244692480000 105 NB :=
  (chkN_sound [] sk_nil 2 31552365229 136244692480000 105 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 34615701659 149345143680000 115 NB :=
  (chkN_sound [] sk_nil 2 34615701659 149345143680000 115 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 3911574287467 16877311280960000 115 NB :=
  (chkN_sound [] sk_nil 2 3911574287467 16877311280960000 115 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 38904372661 167685775360000 129 NB :=
  (chkN_sound [] sk_nil 2 38904372661 167685775360000 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near335 : Good 3 306333643 1310045120000 63 NB :=
  (good_split (chkN_sound [(2, 24200357797, 104803609600000, 81), (2, 2110332466627, 9134944621760000, 85), (2, 2426468786203, 10494771456320000, 91), (2, 2882293246987, 12454598955840000, 99), (2, 30939697943, 133624602240000, 103), (2, 3124909492243, 13497394871360000, 103), (2, 31552365229, 136244692480000, 105), (2, 34615701659, 149345143680000, 115), (2, 3911574287467, 16877311280960000, 115), (2, 38904372661, 167685775360000, 129)] (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 sk_nil)))))))))) 3 306333643 1310045120000 63 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 306333643 1310045120000 129 NB (by decide +kernel) rfl (by decide)))

private theorem near336 : Good 3 18686352223 79933882080000 63 NB :=
  (chkN_sound [] sk_nil 3 18686352223 79933882080000 63 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 33982946921 146556015360000 103 NB :=
  (chkN_sound [] sk_nil 2 33982946921 146556015360000 103 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 3432277639021 14803594375040000 103 NB :=
  (chkN_sound [] sk_nil 2 3432277639021 14803594375040000 103 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 34655876563 149429662720000 105 NB :=
  (chkN_sound [] sk_nil 2 34655876563 149429662720000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near340 : Good 3 336464821 1436823680000 69 NB :=
  (good_split (chkN_sound [(2, 33982946921, 146556015360000, 103), (2, 3432277639021, 14803594375040000, 103), (2, 34655876563, 149429662720000, 105)] (sk_cons near337 (sk_cons near338 (sk_cons near339 sk_nil))) 3 336464821 1436823680000 69 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 336464821 1436823680000 105 NB (by decide +kernel) rfl (by decide)))

private theorem near341 : Good 3 366595999 1563602240000 75 NB :=
  (chkN_sound [] sk_nil 3 366595999 1563602240000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near342 : Good 4 5021863 21129760000 17 NB :=
  (good_split (chkN_sound [(3, 145634027, 633892800000, 31), (3, 4223386783, 18404020960000, 31), (3, 155677753, 676152320000, 33), (3, 4826010343, 20981851680000, 33), (3, 185808931, 802930880000, 39), (3, 9285424687, 39998635680000, 45), (3, 236027561, 1014228480000, 49), (3, 11093295367, 47689868320000, 49), (3, 296289917, 1267785600000, 61), (3, 17481105103, 74820480160000, 61)] (sk_cons near236 (sk_cons near245 (sk_cons near269 (sk_cons near277 (sk_cons near293 (sk_cons near298 (sk_cons near307 (sk_cons near314 (sk_cons near320 (sk_cons near324 sk_nil)))))))))) 4 5021863 21129760000 17 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 306333643, 1310045120000, 63), (3, 18686352223, 79933882080000, 63), (3, 336464821, 1436823680000, 69), (3, 366595999, 1563602240000, 75)] (sk_cons near335 (sk_cons near336 (sk_cons near340 (sk_cons near341 sk_nil)))) 4 5021863 21129760000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near343 : Good 2 3748564614487 16362986905600000 201 NB :=
  (chkN_sound [] sk_nil 2 3748564614487 16362986905600000 201 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 3974608711843 17344766119936000 213 NB :=
  (chkN_sound [] sk_nil 2 3974608711843 17344766119936000 213 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 4276000841651 18653805072384000 229 NB :=
  (chkN_sound [] sk_nil 2 4276000841651 18653805072384000 229 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 4313674857877 18817434941440000 231 NB :=
  (chkN_sound [] sk_nil 2 4313674857877 18817434941440000 231 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 4502044939007 19635584286720000 241 NB :=
  (chkN_sound [] sk_nil 2 4502044939007 19635584286720000 241 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 4841111085041 21108253108224000 259 NB :=
  (chkN_sound [] sk_nil 2 4841111085041 21108253108224000 259 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near349 : Good 3 18837008113 81814934528000 33 NB :=
  (good_split (chkN_sound [(2, 3748564614487, 16362986905600000, 201), (2, 3974608711843, 17344766119936000, 213), (2, 4276000841651, 18653805072384000, 229), (2, 4313674857877, 18817434941440000, 231), (2, 4502044939007, 19635584286720000, 241), (2, 4841111085041, 21108253108224000, 259)] (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 sk_nil)))))) 3 18837008113 81814934528000 33 269 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 18837008113 81814934528000 269 NB (by decide +kernel) rfl (by decide)))

private theorem near350 : Good 2 3080154649187 13407422395776000 139 NB :=
  (chkN_sound [] sk_nil 2 3080154649187 13407422395776000 139 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 3889538352623 16905010846848000 175 NB :=
  (chkN_sound [] sk_nil 2 3889538352623 16905010846848000 175 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 4294230204341 18653805072384000 193 NB :=
  (chkN_sound [] sk_nil 2 4294230204341 18653805072384000 193 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 4339195965643 18848115541888000 195 NB :=
  (chkN_sound [] sk_nil 2 4339195965643 18848115541888000 195 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 4474093249549 19431046950400000 201 NB :=
  (chkN_sound [] sk_nil 2 4474093249549 19431046950400000 201 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 4743887817361 20596909767424000 213 NB :=
  (chkN_sound [] sk_nil 2 4743887817361 20596909767424000 213 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 5103613907777 22151393523456000 229 NB :=
  (chkN_sound [] sk_nil 2 5103613907777 22151393523456000 229 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 5148579669079 22345703992960000 231 NB :=
  (chkN_sound [] sk_nil 2 5148579669079 22345703992960000 231 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near358 : Good 3 22482880651 97155234752000 39 NB :=
  (good_split (chkN_sound [(2, 3080154649187, 13407422395776000, 139)] (sk_cons near350 sk_nil) 3 22482880651 97155234752000 39 143 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 3889538352623, 16905010846848000, 175), (2, 4294230204341, 18653805072384000, 193), (2, 4339195965643, 18848115541888000, 195), (2, 4474093249549, 19431046950400000, 201), (2, 4743887817361, 20596909767424000, 213), (2, 5103613907777, 22151393523456000, 229), (2, 5148579669079, 22345703992960000, 231)] (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 sk_nil))))))) 3 22482880651 97155234752000 143 NB (by decide +kernel) rfl (by decide)))

private theorem near359 : Good 2 2256187455599 9817792143360000 81 NB :=
  (chkN_sound [] sk_nil 2 2256187455599 9817792143360000 81 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 2941611492743 12763129786368000 105 NB :=
  (chkN_sound [] sk_nil 2 2941611492743 12763129786368000 105 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 3627035529887 15708467429376000 129 NB :=
  (chkN_sound [] sk_nil 2 3627035529887 15708467429376000 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near362 : Good 3 28559334881 122722401792000 49 NB :=
  (good_split (chkN_sound [(2, 2256187455599, 9817792143360000, 81), (2, 2941611492743, 12763129786368000, 105), (2, 3627035529887, 15708467429376000, 129)] (sk_cons near359 (sk_cons near360 (sk_cons near361 sk_nil))) 3 28559334881 122722401792000 49 157 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 28559334881 122722401792000 157 NB (by decide +kernel) rfl (by decide)))

private theorem near363 : Good 3 35851079957 153403002240000 61 NB :=
  (chkN_sound [] sk_nil 3 35851079957 153403002240000 61 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 3 37066370803 158516435648000 63 NB :=
  (chkN_sound [] sk_nil 3 37066370803 158516435648000 63 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 3 44358115879 189197036096000 75 NB :=
  (chkN_sound [] sk_nil 3 44358115879 189197036096000 75 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 4 607645423 2556716704000 17 NB :=
  (chkN_sound [(3, 18837008113, 81814934528000, 33), (3, 22482880651, 97155234752000, 39), (3, 28559334881, 122722401792000, 49), (3, 35851079957, 153403002240000, 61), (3, 37066370803, 158516435648000, 63), (3, 44358115879, 189197036096000, 75)] (sk_cons near349 (sk_cons near358 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 sk_nil)))))) 4 607645423 2556716704000 17 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 4 6684099653 28123885056000 17 NB :=
  (chkN_sound [] sk_nil 4 6684099653 28123885056000 17 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 4 808776058013 3402990107520000 17 NB :=
  (chkN_sound [] sk_nil 4 808776058013 3402990107520000 17 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 175938487571 769259884436160 91 NB :=
  (chkN_sound [] sk_nil 2 175938487571 769259884436160 91 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 226581051851 989350217119680 103 NB :=
  (chkN_sound [] sk_nil 2 226581051851 989350217119680 103 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 2287800053 9986646858240 105 NB :=
  (chkN_sound [] sk_nil 2 2287800053 9986646858240 105 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 283620571619 1237095879564480 115 NB :=
  (chkN_sound [] sk_nil 2 283620571619 1237095879564480 115 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 3353959301 14595868485120 153 NB :=
  (chkN_sound [] sk_nil 2 3353959301 14595868485120 153 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 3487229207 15172021188480 159 NB :=
  (chkN_sound [] sk_nil 2 3487229207 15172021188480 159 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 3620499113 15748173891840 165 NB :=
  (chkN_sound [] sk_nil 2 3620499113 15748173891840 165 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 619460734739 2694186066361920 169 NB :=
  (chkN_sound [] sk_nil 2 619460734739 2694186066361920 169 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 664772502779 2890654138207680 175 NB :=
  (chkN_sound [] sk_nil 2 664772502779 2890654138207680 175 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 4286848643 18628937408640 195 NB :=
  (chkN_sound [] sk_nil 2 4286848643 18628937408640 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near379 : Good 3 22211651 96025450560 31 NB :=
  (good_split (chkN_sound [(2, 175938487571, 769259884436160, 91), (2, 226581051851, 989350217119680, 103), (2, 2287800053, 9986646858240, 105), (2, 283620571619, 1237095879564480, 115), (2, 3353959301, 14595868485120, 153), (2, 3487229207, 15172021188480, 159), (2, 3620499113, 15748173891840, 165), (2, 619460734739, 2694186066361920, 169), (2, 664772502779, 2890654138207680, 175), (2, 4286848643, 18628937408640, 195)] (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 sk_nil)))))))))) 3 22211651 96025450560 31 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22211651 96025450560 195 NB (by decide +kernel) rfl (by decide)))

private theorem near380 : Good 2 3044839754033 13244756660048640 165 NB :=
  (chkN_sound [] sk_nil 2 3044839754033 13244756660048640 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near381 : Good 3 18679998491 80760711341760 31 NB :=
  (good_split (chkN_sound [(2, 3044839754033, 13244756660048640, 165)] (sk_cons near380 sk_nil) 3 18679998491 80760711341760 31 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 18679998491 80760711341760 169 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near382 : Good 2 54855647 239898255360 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 54855647 239898255360 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 239898255360 1789 3509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 239898255360 3509 5229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 239898255360 5229 6501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 239898255360 6501 7513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 239898255360 7513 8469 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 239898255360 8469 9445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 239898255360 9445 10443 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 239898255360 10443 11421 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 54855647 239898255360 11421 NB (by decide +kernel) rfl (by decide)))))))))))

set_option maxHeartbeats 3000000 in
private theorem near383 : Good 2 4127273381 18038232053760 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 4127273381 18038232053760 73 1541 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4127273381 18038232053760 1541 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near384 : Good 2 59768093 261065748480 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 59768093 261065748480 75 1155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 59768093 261065748480 1155 NB (by decide +kernel) rfl (by decide)))

private theorem near385 : Good 2 318504167597 1391480439398400 75 NB :=
  (chkN_sound [] sk_nil 2 318504167597 1391480439398400 75 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 64680539 282233241600 81 NB :=
  (chkN_sound [] sk_nil 2 64680539 282233241600 81 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 403671243899 1761699894067200 81 NB :=
  (chkN_sound [] sk_nil 2 403671243899 1761699894067200 81 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 5640306749 24600154920960 85 NB :=
  (chkN_sound [] sk_nil 2 5640306749 24600154920960 85 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 84330323 366903214080 105 NB :=
  (chkN_sound [] sk_nil 2 84330323 366903214080 105 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 894660396707 3892843101388800 105 NB :=
  (chkN_sound [] sk_nil 2 894660396707 3892843101388800 105 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 10454503829 45450135644160 115 NB :=
  (chkN_sound [] sk_nil 2 10454503829 45450135644160 115 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 128542337 557410652160 159 NB :=
  (chkN_sound [] sk_nil 2 128542337 557410652160 159 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 133454783 578578145280 165 NB :=
  (chkN_sound [] sk_nil 2 133454783 578578145280 165 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 3545760129527 15372821320089600 165 NB :=
  (chkN_sound [] sk_nil 2 3545760129527 15372821320089600 165 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 22833867749 98982725744640 169 NB :=
  (chkN_sound [] sk_nil 2 22833867749 98982725744640 169 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 24504099389 106200840898560 175 NB :=
  (chkN_sound [] sk_nil 2 24504099389 106200840898560 175 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 158017013 684415610880 195 NB :=
  (chkN_sound [] sk_nil 2 158017013 684415610880 195 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 5885975717237 25494481505280000 195 NB :=
  (chkN_sound [] sk_nil 2 5885975717237 25494481505280000 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near399 : Good 3 818741 3527915520 33 NB :=
  (good_split (chkN_sound [(2, 54855647, 239898255360, 69), (2, 4127273381, 18038232053760, 73), (2, 59768093, 261065748480, 75), (2, 318504167597, 1391480439398400, 75), (2, 64680539, 282233241600, 81), (2, 403671243899, 1761699894067200, 81), (2, 5640306749, 24600154920960, 85), (2, 84330323, 366903214080, 105), (2, 894660396707, 3892843101388800, 105), (2, 10454503829, 45450135644160, 115)] (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 sk_nil)))))))))) 3 818741 3527915520 33 115 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 128542337, 557410652160, 159), (2, 133454783, 578578145280, 165), (2, 3545760129527, 15372821320089600, 165), (2, 22833867749, 98982725744640, 169), (2, 24504099389, 106200840898560, 175), (2, 158017013, 684415610880, 195), (2, 5885975717237, 25494481505280000, 195)] (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 sk_nil))))))) 3 818741 3527915520 115 197 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 818741 3527915520 197 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near400 : Good 2 57437137373 251145250037760 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 57437137373 251145250037760 75 1795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 57437137373 251145250037760 1795 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near401 : Good 2 62157997979 271508378419200 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 62157997979 271508378419200 81 1321 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 62157997979 271508378419200 1321 NB (by decide +kernel) rfl (by decide)))

private theorem near402 : Good 2 118808325251 515865918996480 153 NB :=
  (chkN_sound [] sk_nil 2 118808325251 515865918996480 153 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 123529185857 536229047377920 159 NB :=
  (chkN_sound [] sk_nil 2 123529185857 536229047377920 159 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 128250046463 556592175759360 165 NB :=
  (chkN_sound [] sk_nil 2 128250046463 556592175759360 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near405 : Good 3 786810101 3393854730240 33 NB :=
  (good_split (chkN_sound [(2, 57437137373, 251145250037760, 75), (2, 62157997979, 271508378419200, 81), (2, 118808325251, 515865918996480, 153), (2, 123529185857, 536229047377920, 159), (2, 128250046463, 556592175759360, 165)] (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 sk_nil))))) 3 786810101 3393854730240 33 191 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 786810101 3393854730240 191 NB (by decide +kernel) rfl (by decide)))

private theorem near406 : Good 2 3401657567 14834664266880 61 NB :=
  (chkN_sound [] sk_nil 2 3401657567 14834664266880 61 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 59609627 259742780160 63 NB :=
  (chkN_sound [] sk_nil 2 59609627 259742780160 63 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 293907708941 1279107510297600 69 NB :=
  (chkN_sound [] sk_nil 2 293907708941 1279107510297600 69 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 4926100487 21420400563840 73 NB :=
  (chkN_sound [] sk_nil 2 4926100487 21420400563840 73 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 77199353 335151974400 81 NB :=
  (chkN_sound [] sk_nil 2 77199353 335151974400 81 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 481801162073 2092018624204800 81 NB :=
  (chkN_sound [] sk_nil 2 481801162073 2092018624204800 81 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 6731979023 29212683968640 85 NB :=
  (chkN_sound [] sk_nil 2 6731979023 29212683968640 85 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 46376603489447 201246531769534080 85 NB :=
  (chkN_sound [] sk_nil 2 46376603489447 201246531769534080 85 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 7740456647 33561280836480 91 NB :=
  (chkN_sound [] sk_nil 2 7740456647 33561280836480 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near415 : Good 3 977207 4189399680 39 NB :=
  (good_split (chkN_sound [(2, 3401657567, 14834664266880, 61), (2, 59609627, 259742780160, 63), (2, 293907708941, 1279107510297600, 69), (2, 4926100487, 21420400563840, 73), (2, 77199353, 335151974400, 81), (2, 481801162073, 2092018624204800, 81), (2, 6731979023, 29212683968640, 85), (2, 46376603489447, 201246531769534080, 85), (2, 7740456647, 33561280836480, 91)] (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 sk_nil))))))))) 3 977207 4189399680 39 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 977207 4189399680 99 NB (by decide +kernel) rfl (by decide)))

private theorem near416 : Good 2 6743831566703 29345948772460800 73 NB :=
  (chkN_sound [] sk_nil 2 6743831566703 29345948772460800 73 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 105685914257 459158204928000 81 NB :=
  (chkN_sound [] sk_nil 2 105685914257 459158204928000 81 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 9216079282487 40021377037036800 85 NB :=
  (chkN_sound [] sk_nil 2 9216079282487 40021377037036800 85 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 10596685149743 45978954745977600 91 NB :=
  (chkN_sound [] sk_nil 2 10596685149743 45978954745977600 91 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 13646860902983 59133837317164800 103 NB :=
  (chkN_sound [] sk_nil 2 13646860902983 59133837317164800 103 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 137793027449 596905666406400 105 NB :=
  (chkN_sound [] sk_nil 2 137793027449 596905666406400 105 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 17082322014527 73941689426092800 115 NB :=
  (chkN_sound [] sk_nil 2 17082322014527 73941689426092800 115 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 169900140641 734653127884800 129 NB :=
  (chkN_sound [] sk_nil 2 169900140641 734653127884800 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near424 : Good 3 1337796383 5739477561600 39 NB :=
  (good_split (chkN_sound [(2, 6743831566703, 29345948772460800, 73), (2, 105685914257, 459158204928000, 81), (2, 9216079282487, 40021377037036800, 85), (2, 10596685149743, 45978954745977600, 91), (2, 13646860902983, 59133837317164800, 103), (2, 137793027449, 596905666406400, 105), (2, 17082322014527, 73941689426092800, 115), (2, 169900140641, 734653127884800, 129)] (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 sk_nil)))))))) 3 1337796383 5739477561600 39 145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1337796383 5739477561600 145 NB (by decide +kernel) rfl (by decide)))

private theorem near425 : Good 3 90293953211 385887919719360 45 NB :=
  (chkN_sound [] sk_nil 3 90293953211 385887919719360 45 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 595145711699 2563677887530560 103 NB :=
  (chkN_sound [] sk_nil 2 595145711699 2563677887530560 103 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 6009215597 25878142318080 105 NB :=
  (chkN_sound [] sk_nil 2 6009215597 25878142318080 105 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 3 58341899 248828291520 49 NB :=
  (chkN_sound [(2, 595145711699, 2563677887530560, 103), (2, 6009215597, 25878142318080, 105)] (sk_cons near426 (sk_cons near427 sk_nil)) 3 58341899 248828291520 49 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 3 91936691 390385901760 61 NB :=
  (chkN_sound [] sk_nil 3 91936691 390385901760 61 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 3 1611071 6835336320 63 NB :=
  (chkN_sound [] sk_nil 3 1611071 6835336320 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near431 : Good 4 26411 110247360 17 NB :=
  (good_split (chkN_sound [(3, 22211651, 96025450560, 31), (3, 18679998491, 80760711341760, 31), (3, 818741, 3527915520, 33), (3, 786810101, 3393854730240, 33), (3, 977207, 4189399680, 39), (3, 1337796383, 5739477561600, 39), (3, 90293953211, 385887919719360, 45), (3, 58341899, 248828291520, 49), (3, 91936691, 390385901760, 61), (3, 1611071, 6835336320, 63)] (sk_cons near379 (sk_cons near381 (sk_cons near399 (sk_cons near405 (sk_cons near415 (sk_cons near424 (sk_cons near425 (sk_cons near428 (sk_cons near429 (sk_cons near430 sk_nil)))))))))) 4 26411 110247360 17 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 26411 110247360 63 NB (by decide +kernel) rfl (by decide)))

private theorem near432 : Good 2 970227127331 4240867998531840 363 NB :=
  (chkN_sound [] sk_nil 2 970227127331 4240867998531840 363 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 986352785957 4311158628341760 369 NB :=
  (chkN_sound [] sk_nil 2 986352785957 4311158628341760 369 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 1018604103209 4451739887961600 381 NB :=
  (chkN_sound [] sk_nil 2 1018604103209 4451739887961600 381 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 1066981079087 4662611777391360 399 NB :=
  (chkN_sound [] sk_nil 2 1066981079087 4662611777391360 399 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 1099232396339 4803193037011200 411 NB :=
  (chkN_sound [] sk_nil 2 1099232396339 4803193037011200 411 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 1131483713591 4943774296631040 423 NB :=
  (chkN_sound [] sk_nil 2 1131483713591 4943774296631040 423 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 1228237665347 5365518075490560 459 NB :=
  (chkN_sound [] sk_nil 2 1228237665347 5365518075490560 459 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 1308865958477 5716971224540160 489 NB :=
  (chkN_sound [] sk_nil 2 1308865958477 5716971224540160 489 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 1324991617103 5787261854350080 495 NB :=
  (chkN_sound [] sk_nil 2 1324991617103 5787261854350080 495 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 1341117275729 5857552484160000 501 NB :=
  (chkN_sound [] sk_nil 2 1341117275729 5857552484160000 501 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near442 : Good 3 2687609771 11715104968320 31 NB :=
  (good_split (chkN_sound [(2, 970227127331, 4240867998531840, 363), (2, 986352785957, 4311158628341760, 369), (2, 1018604103209, 4451739887961600, 381), (2, 1066981079087, 4662611777391360, 399), (2, 1099232396339, 4803193037011200, 411), (2, 1131483713591, 4943774296631040, 423), (2, 1228237665347, 5365518075490560, 459), (2, 1308865958477, 5716971224540160, 489), (2, 1324991617103, 5787261854350080, 495), (2, 1341117275729, 5857552484160000, 501)] (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 sk_nil)))))))))) 3 2687609771 11715104968320 31 501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2687609771 11715104968320 501 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near443 : Good 2 14959216811 65421665402880 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 14959216811 65421665402880 153 1873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14959216811 65421665402880 1873 3593 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14959216811 65421665402880 3593 5313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14959216811 65421665402880 5313 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near444 : Good 2 15553622777 68004099563520 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 15553622777 68004099563520 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 15553622777 68004099563520 1879 3111 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 15553622777 68004099563520 3111 4065 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 15553622777 68004099563520 4065 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near445 : Good 2 16148028743 70586533724160 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 16148028743 70586533724160 165 1741 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 16148028743 70586533724160 1741 2717 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 16148028743 70586533724160 2717 NB (by decide +kernel) rfl (by decide))))

private theorem near446 : Good 2 19120058573 83498704527360 195 NB :=
  (chkN_sound [] sk_nil 2 19120058573 83498704527360 195 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 19714464539 86081138688000 201 NB :=
  (chkN_sound [] sk_nil 2 19714464539 86081138688000 201 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 20903276471 91246007009280 213 NB :=
  (chkN_sound [] sk_nil 2 20903276471 91246007009280 213 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 22686494369 98993309491200 231 NB :=
  (chkN_sound [] sk_nil 2 22686494369 98993309491200 231 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 27441742097 119652782776320 279 NB :=
  (chkN_sound [] sk_nil 2 27441742097 119652782776320 279 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 28036148063 122235216936960 285 NB :=
  (chkN_sound [] sk_nil 2 28036148063 122235216936960 285 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 28630554029 124817651097600 291 NB :=
  (chkN_sound [] sk_nil 2 28630554029 124817651097600 291 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 37546643519 163554163507200 381 NB :=
  (chkN_sound [] sk_nil 2 37546643519 163554163507200 381 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near454 : Good 3 99067661 430405693440 33 NB :=
  (good_split (chkN_sound [(2, 14959216811, 65421665402880, 153), (2, 15553622777, 68004099563520, 159), (2, 16148028743, 70586533724160, 165), (2, 19120058573, 83498704527360, 195), (2, 19714464539, 86081138688000, 201), (2, 20903276471, 91246007009280, 213), (2, 22686494369, 98993309491200, 231), (2, 27441742097, 119652782776320, 279), (2, 28036148063, 122235216936960, 285), (2, 28630554029, 124817651097600, 291)] (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 sk_nil)))))))))) 3 99067661 430405693440 33 291 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 37546643519, 163554163507200, 381)] (sk_cons near453 sk_nil) 3 99067661 430405693440 291 393 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 99067661 430405693440 393 NB (by decide +kernel) rfl (by decide))))

private theorem near455 : Good 2 12178930841 53155103139840 105 NB :=
  (chkN_sound [] sk_nil 2 12178930841 53155103139840 105 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 1509832698143 6584588401447680 115 NB :=
  (chkN_sound [] sk_nil 2 1509832698143 6584588401447680 115 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 15016739969 65421665402880 129 NB :=
  (chkN_sound [] sk_nil 2 15016739969 65421665402880 129 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 2029151768567 8838569217281280 133 NB :=
  (chkN_sound [] sk_nil 2 2029151768567 8838569217281280 133 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 17854549097 77688227665920 153 NB :=
  (chkN_sound [] sk_nil 2 17854549097 77688227665920 153 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 19273453661 83821508797440 165 NB :=
  (chkN_sound [] sk_nil 2 19273453661 83821508797440 165 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 3297652448783 14340122392254720 169 NB :=
  (chkN_sound [] sk_nil 2 3297652448783 14340122392254720 169 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 3538866224663 15385846825178880 175 NB :=
  (chkN_sound [] sk_nil 2 3538866224663 15385846825178880 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near463 : Good 3 118242047 511106760960 39 NB :=
  (good_split (chkN_sound [(2, 12178930841, 53155103139840, 105), (2, 1509832698143, 6584588401447680, 115), (2, 15016739969, 65421665402880, 129), (2, 2029151768567, 8838569217281280, 133), (2, 17854549097, 77688227665920, 153), (2, 19273453661, 83821508797440, 165), (2, 3297652448783, 14340122392254720, 169), (2, 3538866224663, 15385846825178880, 175)] (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 sk_nil)))))))) 3 118242047 511106760960 39 177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 118242047 511106760960 177 NB (by decide +kernel) rfl (by decide)))

private theorem near464 : Good 2 472977775193 2064279506449920 69 NB :=
  (chkN_sound [] sk_nil 2 472977775193 2064279506449920 69 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 896539961933 3885702600376320 129 NB :=
  (chkN_sound [] sk_nil 2 896539961933 3885702600376320 129 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 1065964836629 4614271837946880 153 NB :=
  (chkN_sound [] sk_nil 2 1065964836629 4614271837946880 153 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 1108321055303 4796414147339520 159 NB :=
  (chkN_sound [] sk_nil 2 1108321055303 4796414147339520 159 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 1150677273977 4978556456732160 165 NB :=
  (chkN_sound [] sk_nil 2 1150677273977 4978556456732160 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near469 : Good 3 7059369779 30357051565440 49 NB :=
  (good_split (chkN_sound [(2, 472977775193, 2064279506449920, 69), (2, 896539961933, 3885702600376320, 129), (2, 1065964836629, 4614271837946880, 153), (2, 1108321055303, 4796414147339520, 159), (2, 1150677273977, 4978556456732160, 165)] (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 sk_nil))))) 3 7059369779 30357051565440 49 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7059369779 30357051565440 169 NB (by decide +kernel) rfl (by decide)))

private theorem near470 : Good 3 11124339611 47627080014720 61 NB :=
  (chkN_sound [] sk_nil 3 11124339611 47627080014720 61 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 3 214113977 914612098560 69 NB :=
  (chkN_sound [] sk_nil 3 214113977 914612098560 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near472 : Good 4 3195731 13450177920 17 NB :=
  (good_split (chkN_sound [(3, 2687609771, 11715104968320, 31), (3, 99067661, 430405693440, 33), (3, 118242047, 511106760960, 39), (3, 7059369779, 30357051565440, 49), (3, 11124339611, 47627080014720, 61), (3, 214113977, 914612098560, 69)] (sk_cons near442 (sk_cons near454 (sk_cons near463 (sk_cons near469 (sk_cons near470 (sk_cons near471 sk_nil)))))) 4 3195731 13450177920 17 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3195731 13450177920 87 NB (by decide +kernel) rfl (by decide)))

private theorem near473 : Good 2 233451345281 1020931896360000 231 NB :=
  (chkN_sound [] sk_nil 2 233451345281 1020931896360000 231 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 276267749219 1207362938304000 273 NB :=
  (chkN_sound [] sk_nil 2 276267749219 1207362938304000 273 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 282384378353 1233995944296000 279 NB :=
  (chkN_sound [] sk_nil 2 282384378353 1233995944296000 279 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 288501007487 1260628950288000 285 NB :=
  (chkN_sound [] sk_nil 2 288501007487 1260628950288000 285 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 319084153157 1393793980248000 315 NB :=
  (chkN_sound [] sk_nil 2 319084153157 1393793980248000 315 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 337434040559 1473692998224000 333 NB :=
  (chkN_sound [] sk_nil 2 337434040559 1473692998224000 333 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 343550669693 1500326004216000 339 NB :=
  (chkN_sound [] sk_nil 2 343550669693 1500326004216000 339 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 368017186229 1606858028184000 363 NB :=
  (chkN_sound [] sk_nil 2 368017186229 1606858028184000 363 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 374133815363 1633491034176000 369 NB :=
  (chkN_sound [] sk_nil 2 374133815363 1633491034176000 369 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 386367073631 1686757046160000 381 NB :=
  (chkN_sound [] sk_nil 2 386367073631 1686757046160000 381 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 404716961033 1766656064136000 399 NB :=
  (chkN_sound [] sk_nil 2 404716961033 1766656064136000 399 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 416950219301 1819922076120000 411 NB :=
  (chkN_sound [] sk_nil 2 416950219301 1819922076120000 411 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 429183477569 1873188088104000 423 NB :=
  (chkN_sound [] sk_nil 2 429183477569 1873188088104000 423 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 502583027177 2192784160008000 495 NB :=
  (chkN_sound [] sk_nil 2 502583027177 2192784160008000 495 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 508699656311 2219417166000000 501 NB :=
  (chkN_sound [] sk_nil 2 508699656311 2219417166000000 501 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 533166172847 2325949189968000 525 NB :=
  (chkN_sound [] sk_nil 2 533166172847 2325949189968000 525 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 539282801981 2352582195960000 531 NB :=
  (chkN_sound [] sk_nil 2 539282801981 2352582195960000 531 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 551516060249 2405848207944000 543 NB :=
  (chkN_sound [] sk_nil 2 551516060249 2405848207944000 543 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 557632689383 2432481213936000 549 NB :=
  (chkN_sound [] sk_nil 2 557632689383 2432481213936000 549 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 588215835053 2565646243896000 579 NB :=
  (chkN_sound [] sk_nil 2 588215835053 2565646243896000 579 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near493 : Good 3 1019438189 4438834332000 31 NB :=
  (good_split (chkN_sound [(2, 233451345281, 1020931896360000, 231), (2, 276267749219, 1207362938304000, 273), (2, 282384378353, 1233995944296000, 279), (2, 288501007487, 1260628950288000, 285), (2, 319084153157, 1393793980248000, 315), (2, 337434040559, 1473692998224000, 333), (2, 343550669693, 1500326004216000, 339), (2, 368017186229, 1606858028184000, 363), (2, 374133815363, 1633491034176000, 369), (2, 386367073631, 1686757046160000, 381)] (sk_cons near473 (sk_cons near474 (sk_cons near475 (sk_cons near476 (sk_cons near477 (sk_cons near478 (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 sk_nil)))))))))) 3 1019438189 4438834332000 31 381 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 404716961033, 1766656064136000, 399), (2, 416950219301, 1819922076120000, 411), (2, 429183477569, 1873188088104000, 423), (2, 502583027177, 2192784160008000, 495), (2, 508699656311, 2219417166000000, 501), (2, 533166172847, 2325949189968000, 525), (2, 539282801981, 2352582195960000, 531), (2, 551516060249, 2405848207944000, 543), (2, 557632689383, 2432481213936000, 549), (2, 588215835053, 2565646243896000, 579)] (sk_cons near483 (sk_cons near484 (sk_cons near485 (sk_cons near486 (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 (sk_cons near492 sk_nil)))))))))) 3 1019438189 4438834332000 381 579 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1019438189 4438834332000 579 NB (by decide +kernel) rfl (by decide))))

private theorem near494 : Good 2 162371896379 710213493120000 151 NB :=
  (chkN_sound [] sk_nil 2 162371896379 710213493120000 151 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 164551384921 719683006361600 153 NB :=
  (chkN_sound [] sk_nil 2 164551384921 719683006361600 153 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 171089850547 748091546086400 159 NB :=
  (chkN_sound [] sk_nil 2 171089850547 748091546086400 159 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 177628316173 776500085811200 165 NB :=
  (chkN_sound [] sk_nil 2 177628316173 776500085811200 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near498 : Good 2 188525758883 823847652019200 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 188525758883 823847652019200 175 1511 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 188525758883 823847652019200 1511 NB (by decide +kernel) rfl (by decide)))

private theorem near499 : Good 2 208141155761 909073271193600 193 NB :=
  (chkN_sound [] sk_nil 2 208141155761 909073271193600 193 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near500 : Good 2 210320644303 918542784435200 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 210320644303 918542784435200 195 1203 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 210320644303 918542784435200 1203 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near501 : Good 2 216859109929 946951324160000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 216859109929 946951324160000 201 1165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 216859109929 946951324160000 1165 NB (by decide +kernel) rfl (by decide)))

private theorem near502 : Good 2 229936041181 1003768403609600 213 NB :=
  (chkN_sound [] sk_nil 2 229936041181 1003768403609600 213 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 2 247371949517 1079524509542400 229 NB :=
  (chkN_sound [] sk_nil 2 247371949517 1079524509542400 229 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 249551438059 1088994022784000 231 NB :=
  (chkN_sound [] sk_nil 2 249551438059 1088994022784000 231 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 260448880769 1136341588992000 241 NB :=
  (chkN_sound [] sk_nil 2 260448880769 1136341588992000 241 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 301859163067 1316262340582400 279 NB :=
  (chkN_sound [] sk_nil 2 301859163067 1316262340582400 279 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 306218140151 1335201367065600 283 NB :=
  (chkN_sound [] sk_nil 2 306218140151 1335201367065600 283 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 2 308397628693 1344670880307200 285 NB :=
  (chkN_sound [] sk_nil 2 308397628693 1344670880307200 285 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 2 314936094319 1373079420032000 291 NB :=
  (chkN_sound [] sk_nil 2 314936094319 1373079420032000 291 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 2 338910468281 1477244065689600 313 NB :=
  (chkN_sound [] sk_nil 2 338910468281 1477244065689600 313 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 2 341089956823 1486713578931200 315 NB :=
  (chkN_sound [] sk_nil 2 341089956823 1486713578931200 315 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 2 345448933907 1505652605414400 319 NB :=
  (chkN_sound [] sk_nil 2 345448933907 1505652605414400 319 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 2 360705353701 1571939198105600 333 NB :=
  (chkN_sound [] sk_nil 2 360705353701 1571939198105600 333 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 2 399936147457 1742390436454400 369 NB :=
  (chkN_sound [] sk_nil 2 399936147457 1742390436454400 369 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 2 413013078709 1799207515904000 381 NB :=
  (chkN_sound [] sk_nil 2 413013078709 1799207515904000 381 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 2 423910521419 1846555082112000 391 NB :=
  (chkN_sound [] sk_nil 2 423910521419 1846555082112000 391 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 2 432628475587 1884433135078400 399 NB :=
  (chkN_sound [] sk_nil 2 432628475587 1884433135078400 399 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 2 436987452671 1903372161561600 403 NB :=
  (chkN_sound [] sk_nil 2 436987452671 1903372161561600 403 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 445705406839 1941250214528000 411 NB :=
  (chkN_sound [] sk_nil 2 445705406839 1941250214528000 411 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 458782338091 1998067293977600 423 NB :=
  (chkN_sound [] sk_nil 2 458782338091 1998067293977600 423 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 476218246427 2073823399910400 439 NB :=
  (chkN_sound [] sk_nil 2 476218246427 2073823399910400 439 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near522 : Good 3 1089744271 4734756620800 33 NB :=
  (good_split (chkN_sound [(2, 162371896379, 710213493120000, 151), (2, 164551384921, 719683006361600, 153), (2, 171089850547, 748091546086400, 159), (2, 177628316173, 776500085811200, 165), (2, 188525758883, 823847652019200, 175), (2, 208141155761, 909073271193600, 193), (2, 210320644303, 918542784435200, 195), (2, 216859109929, 946951324160000, 201), (2, 229936041181, 1003768403609600, 213), (2, 247371949517, 1079524509542400, 229)] (sk_cons near494 (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 (sk_cons near502 (sk_cons near503 sk_nil)))))))))) 3 1089744271 4734756620800 33 229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 249551438059, 1088994022784000, 231), (2, 260448880769, 1136341588992000, 241), (2, 301859163067, 1316262340582400, 279), (2, 306218140151, 1335201367065600, 283), (2, 308397628693, 1344670880307200, 285), (2, 314936094319, 1373079420032000, 291), (2, 338910468281, 1477244065689600, 313), (2, 341089956823, 1486713578931200, 315), (2, 345448933907, 1505652605414400, 319), (2, 360705353701, 1571939198105600, 333)] (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 (sk_cons near508 (sk_cons near509 (sk_cons near510 (sk_cons near511 (sk_cons near512 (sk_cons near513 sk_nil)))))))))) 3 1089744271 4734756620800 229 333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 399936147457, 1742390436454400, 369), (2, 413013078709, 1799207515904000, 381), (2, 423910521419, 1846555082112000, 391), (2, 432628475587, 1884433135078400, 399), (2, 436987452671, 1903372161561600, 403), (2, 445705406839, 1941250214528000, 411), (2, 458782338091, 1998067293977600, 423), (2, 476218246427, 2073823399910400, 439)] (sk_cons near514 (sk_cons near515 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 sk_nil)))))))) 3 1089744271 4734756620800 333 445 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1089744271 4734756620800 445 NB (by decide +kernel) rfl (by decide)))))

private theorem near523 : Good 2 131366914217 573497395694400 103 NB :=
  (chkN_sound [] sk_nil 2 131366914217 573497395694400 103 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 133968239251 584742442668800 105 NB :=
  (chkN_sound [] sk_nil 2 133968239251 584742442668800 105 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 165184139659 719683006361600 129 NB :=
  (chkN_sound [] sk_nil 2 165184139659 719683006361600 129 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 178190764829 775908241233600 139 NB :=
  (chkN_sound [] sk_nil 2 178190764829 775908241233600 139 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 193798715033 843378523080000 151 NB :=
  (chkN_sound [] sk_nil 2 193798715033 843378523080000 151 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 2 196400040067 854623570054400 153 NB :=
  (chkN_sound [] sk_nil 2 196400040067 854623570054400 153 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 2 204204015169 888358710977600 159 NB :=
  (chkN_sound [] sk_nil 2 204204015169 888358710977600 159 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 212007990271 922093851900800 165 NB :=
  (chkN_sound [] sk_nil 2 212007990271 922093851900800 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near531 : Good 3 1300662517 5622523487200 39 NB :=
  (good_split (chkN_sound [(2, 131366914217, 573497395694400, 103), (2, 133968239251, 584742442668800, 105), (2, 165184139659, 719683006361600, 129), (2, 178190764829, 775908241233600, 139), (2, 193798715033, 843378523080000, 151), (2, 196400040067, 854623570054400, 153), (2, 204204015169, 888358710977600, 159), (2, 212007990271, 922093851900800, 165)] (sk_cons near523 (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 sk_nil)))))))) 3 1300662517 5622523487200 39 191 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1300662517 5622523487200 191 NB (by decide +kernel) rfl (by decide)))

private theorem near532 : Good 3 64997972809 280090446349200 45 NB :=
  (chkN_sound [] sk_nil 3 64997972809 280090446349200 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near533 : Good 2 100783768547 440332365734400 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 100783768547 440332365734400 63 1411 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 100783768547 440332365734400 1411 NB (by decide +kernel) rfl (by decide)))

private theorem near534 : Good 2 110696926109 482945175321600 69 NB :=
  (chkN_sound [] sk_nil 2 110696926109 482945175321600 69 NB (by decide +kernel) rfl (by decide))

private theorem near535 : Good 2 11381957074103 49523186875257600 85 NB :=
  (chkN_sound [] sk_nil 2 11381957074103 49523186875257600 85 NB (by decide +kernel) rfl (by decide))

private theorem near536 : Good 2 13087020174767 56895202933843200 91 NB :=
  (chkN_sound [] sk_nil 2 13087020174767 56895202933843200 91 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 16854020048327 73173296196153600 103 NB :=
  (chkN_sound [] sk_nil 2 16854020048327 73173296196153600 103 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 170175871481 738622032844800 105 NB :=
  (chkN_sound [] sk_nil 2 170175871481 738622032844800 105 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 2 209828501729 909073271193600 129 NB :=
  (chkN_sound [] sk_nil 2 209828501729 909073271193600 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near540 : Good 3 1652192927 7102134931200 49 NB :=
  (good_split (chkN_sound [(2, 100783768547, 440332365734400, 63), (2, 110696926109, 482945175321600, 69), (2, 11381957074103, 49523186875257600, 85), (2, 13087020174767, 56895202933843200, 91), (2, 16854020048327, 73173296196153600, 103), (2, 170175871481, 738622032844800, 105), (2, 209828501729, 909073271193600, 129)] (sk_cons near533 (sk_cons near534 (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 sk_nil))))))) 3 1652192927 7102134931200 49 139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1652192927 7102134931200 139 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near541 : Good 3 77653067569 333948302910800 49 NB :=
  (good_split (chkN_sound [] sk_nil 3 77653067569 333948302910800 49 119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 77653067569 333948302910800 119 NB (by decide +kernel) rfl (by decide)))

private theorem near542 : Good 2 16428387027899 71119003667304000 91 NB :=
  (chkN_sound [] sk_nil 2 16428387027899 71119003667304000 91 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 21157174103219 91466620245192000 103 NB :=
  (chkN_sound [] sk_nil 2 21157174103219 91466620245192000 103 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 213625030157 923277541056000 105 NB :=
  (chkN_sound [] sk_nil 2 213625030157 923277541056000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near545 : Good 3 2074029419 8877668664000 61 NB :=
  (good_split (chkN_sound [(2, 16428387027899, 71119003667304000, 91), (2, 21157174103219, 91466620245192000, 103), (2, 213625030157, 923277541056000, 105)] (sk_cons near542 (sk_cons near543 (sk_cons near544 sk_nil))) 3 2074029419 8877668664000 61 107 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2074029419 8877668664000 107 NB (by decide +kernel) rfl (by decide)))

private theorem near546 : Good 3 122367735721 523930412320400 61 NB :=
  (chkN_sound [] sk_nil 3 122367735721 523930412320400 61 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 2 14772327266389 63967449713874400 85 NB :=
  (chkN_sound [] sk_nil 2 14772327266389 63967449713874400 85 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 2 20176052728909 87213329188269600 99 NB :=
  (chkN_sound [] sk_nil 2 20176052728909 87213329188269600 99 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 2 216577885601 935706277185600 103 NB :=
  (chkN_sound [] sk_nil 2 216577885601 935706277185600 103 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 2 21874366445701 94515507586698400 103 NB :=
  (chkN_sound [] sk_nil 2 21874366445701 94515507586698400 103 NB (by decide +kernel) rfl (by decide))

private theorem near551 : Good 2 220866556603 954053459091200 105 NB :=
  (chkN_sound [] sk_nil 2 220866556603 954053459091200 105 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 22749255330109 98276679877346400 105 NB :=
  (chkN_sound [] sk_nil 2 22749255330109 98276679877346400 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near553 : Good 3 2144335501 9173590952800 63 NB :=
  (good_split (chkN_sound [(2, 14772327266389, 63967449713874400, 85), (2, 20176052728909, 87213329188269600, 99), (2, 216577885601, 935706277185600, 103), (2, 21874366445701, 94515507586698400, 103), (2, 220866556603, 954053459091200, 105), (2, 22749255330109, 98276679877346400, 105)] (sk_cons near547 (sk_cons near548 (sk_cons near549 (sk_cons near550 (sk_cons near551 (sk_cons near552 sk_nil)))))) 3 2144335501 9173590952800 63 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2144335501 9173590952800 105 NB (by decide +kernel) rfl (by decide)))

private theorem near554 : Good 2 242591135941 1046381213196800 105 NB :=
  (chkN_sound [] sk_nil 2 242591135941 1046381213196800 105 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 266143673411 1146994791388800 115 NB :=
  (chkN_sound [] sk_nil 2 266143673411 1146994791388800 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near556 : Good 3 2355253747 10061357819200 69 NB :=
  (good_split (chkN_sound [(2, 242591135941, 1046381213196800, 105), (2, 266143673411, 1146994791388800, 115)] (sk_cons near554 (sk_cons near555 sk_nil)) 3 2355253747 10061357819200 69 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2355253747 10061357819200 115 NB (by decide +kernel) rfl (by decide)))

private theorem near557 : Good 3 2566171993 10949124685600 75 NB :=
  (chkN_sound [] sk_nil 3 2566171993 10949124685600 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near558 : Good 4 35153041 147961144400 17 NB :=
  (good_split (chkN_sound [(3, 1019438189, 4438834332000, 31), (3, 1089744271, 4734756620800, 33), (3, 1300662517, 5622523487200, 39), (3, 64997972809, 280090446349200, 45), (3, 1652192927, 7102134931200, 49), (3, 77653067569, 333948302910800, 49), (3, 2074029419, 8877668664000, 61), (3, 122367735721, 523930412320400, 61), (3, 2144335501, 9173590952800, 63), (3, 2355253747, 10061357819200, 69)] (sk_cons near493 (sk_cons near522 (sk_cons near531 (sk_cons near532 (sk_cons near540 (sk_cons near541 (sk_cons near545 (sk_cons near546 (sk_cons near553 (sk_cons near556 sk_nil)))))))))) 4 35153041 147961144400 17 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 2566171993, 10949124685600, 75)] (sk_cons near557 sk_nil) 4 35153041 147961144400 69 NB (by decide +kernel) rfl (by decide)))

private theorem near559 : Good 3 250957559699 1074204523185600 61 NB :=
  (chkN_sound [] sk_nil 3 250957559699 1074204523185600 61 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 3 259464595621 1110011340625120 63 NB :=
  (chkN_sound [] sk_nil 3 259464595621 1110011340625120 63 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 3 310506811153 1324852245262240 75 NB :=
  (chkN_sound [] sk_nil 3 310506811153 1324852245262240 75 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 4 4253517961 17903408719760 17 NB :=
  (chkN_sound [(3, 250957559699, 1074204523185600, 61), (3, 259464595621, 1110011340625120, 63), (3, 310506811153, 1324852245262240, 75)] (sk_cons near559 (sk_cons near560 (sk_cons near561 sk_nil))) 4 4253517961 17903408719760 17 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 4 46788697571 196937505104640 17 NB :=
  (chkN_sound [] sk_nil 4 46788697571 196937505104640 17 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 2 1472244510121 6430127424921600 195 NB :=
  (chkN_sound [] sk_nil 2 1472244510121 6430127424921600 195 NB (by decide +kernel) rfl (by decide))

private theorem near565 : Good 2 1518013769503 6628997345280000 201 NB :=
  (chkN_sound [] sk_nil 2 1518013769503 6628997345280000 201 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 2 1609552288267 7026737185996800 213 NB :=
  (chkN_sound [] sk_nil 2 1609552288267 7026737185996800 213 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 1746860066413 7623346947072000 231 NB :=
  (chkN_sound [] sk_nil 2 1746860066413 7623346947072000 231 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 2067244882087 9015436389580800 273 NB :=
  (chkN_sound [] sk_nil 2 2067244882087 9015436389580800 273 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 2113014141469 9214306309939200 279 NB :=
  (chkN_sound [] sk_nil 2 2113014141469 9214306309939200 279 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 2158783400851 9413176230297600 285 NB :=
  (chkN_sound [] sk_nil 2 2158783400851 9413176230297600 285 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 2204552660233 9612046150656000 291 NB :=
  (chkN_sound [] sk_nil 2 2204552660233 9612046150656000 291 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 2387629697761 10407525832089600 315 NB :=
  (chkN_sound [] sk_nil 2 2387629697761 10407525832089600 315 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 2 2524937475907 11004135593164800 333 NB :=
  (chkN_sound [] sk_nil 2 2524937475907 11004135593164800 333 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near574 : Good 3 7628209897 33144986726400 33 NB :=
  (good_split (chkN_sound [(2, 1472244510121, 6430127424921600, 195), (2, 1518013769503, 6628997345280000, 201), (2, 1609552288267, 7026737185996800, 213), (2, 1746860066413, 7623346947072000, 231), (2, 2067244882087, 9015436389580800, 273), (2, 2113014141469, 9214306309939200, 279), (2, 2158783400851, 9413176230297600, 285), (2, 2204552660233, 9612046150656000, 291), (2, 2387629697761, 10407525832089600, 315), (2, 2524937475907, 11004135593164800, 333)] (sk_cons near564 (sk_cons near565 (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 (sk_cons near572 (sk_cons near573 sk_nil)))))))))) 3 7628209897 33144986726400 33 333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7628209897 33144986726400 333 NB (by decide +kernel) rfl (by decide)))

private theorem near575 : Good 2 1374800280469 5982670104115200 153 NB :=
  (chkN_sound [] sk_nil 2 1374800280469 5982670104115200 153 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 2 1429428106183 6218828134540800 159 NB :=
  (chkN_sound [] sk_nil 2 1429428106183 6218828134540800 159 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 2 1484055931897 6454986164966400 165 NB :=
  (chkN_sound [] sk_nil 2 1484055931897 6454986164966400 165 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 2 1757195060467 7635776317094400 195 NB :=
  (chkN_sound [] sk_nil 2 1757195060467 7635776317094400 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near579 : Good 3 9104637619 39359671737600 39 NB :=
  (good_split (chkN_sound [(2, 1374800280469, 5982670104115200, 153), (2, 1429428106183, 6218828134540800, 159), (2, 1484055931897, 6454986164966400, 165), (2, 1757195060467, 7635776317094400, 195)] (sk_cons near575 (sk_cons near576 (sk_cons near577 (sk_cons near578 sk_nil)))) 3 9104637619 39359671737600 39 211 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9104637619 39359671737600 211 NB (by decide +kernel) rfl (by decide)))

private theorem near580 : Good 3 15010348507 64218411782400 63 NB :=
  (chkN_sound [] sk_nil 3 15010348507 64218411782400 63 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 4 246071287 1035780835200 17 NB :=
  (chkN_sound [(3, 7628209897, 33144986726400, 33), (3, 9104637619, 39359671737600, 39), (3, 15010348507, 64218411782400, 63)] (sk_cons near574 (sk_cons near579 (sk_cons near580 sk_nil))) 4 246071287 1035780835200 17 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 4 29774625727 125330252830080 17 NB :=
  (chkN_sound [] sk_nil 4 29774625727 125330252830080 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near583 : Good 2 2687926703 11755699691520 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 2687926703 11755699691520 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 11755699691520 1789 3509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 11755699691520 3509 5229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 11755699691520 5229 6949 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 11755699691520 6949 8669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 11755699691520 8669 9861 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 11755699691520 9861 10863 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 11755699691520 10863 11851 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 11755699691520 11851 12827 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2687926703 11755699691520 12827 NB (by decide +kernel) rfl (by decide)))))))))))

private theorem near584 : Good 2 202236395669 883924890040320 73 NB :=
  (chkN_sound [] sk_nil 2 202236395669 883924890040320 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near585 : Good 2 2928636557 12792967311360 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 2928636557 12792967311360 75 1339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2928636557 12792967311360 1339 NB (by decide +kernel) rfl (by decide)))

private theorem near586 : Good 2 3169346411 13830234931200 81 NB :=
  (chkN_sound [] sk_nil 2 3169346411 13830234931200 81 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 276375030701 1205477852190720 85 NB :=
  (chkN_sound [] sk_nil 2 276375030701 1205477852190720 85 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 4132185827 17979305410560 105 NB :=
  (chkN_sound [] sk_nil 2 4132185827 17979305410560 105 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 512270687621 2227186457733120 115 NB :=
  (chkN_sound [] sk_nil 2 512270687621 2227186457733120 115 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 5095025243 22128375889920 129 NB :=
  (chkN_sound [] sk_nil 2 5095025243 22128375889920 129 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 6057864659 26277446369280 153 NB :=
  (chkN_sound [] sk_nil 2 6057864659 26277446369280 153 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 6298574513 27314713989120 159 NB :=
  (chkN_sound [] sk_nil 2 6298574513 27314713989120 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near593 : Good 3 40118309 172877936640 33 NB :=
  (good_split (chkN_sound [(2, 2687926703, 11755699691520, 69), (2, 202236395669, 883924890040320, 73), (2, 2928636557, 12792967311360, 75), (2, 3169346411, 13830234931200, 81), (2, 276375030701, 1205477852190720, 85), (2, 4132185827, 17979305410560, 105), (2, 512270687621, 2227186457733120, 115), (2, 5095025243, 22128375889920, 129), (2, 6057864659, 26277446369280, 153), (2, 6298574513, 27314713989120, 159)] (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 (sk_cons near591 (sk_cons near592 sk_nil)))))))))) 3 40118309 172877936640 33 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40118309 172877936640 159 NB (by decide +kernel) rfl (by decide)))

private theorem near594 : Good 2 6052930106993 26276754857533440 159 NB :=
  (chkN_sound [] sk_nil 2 6052930106993 26276754857533440 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near595 : Good 3 38553694949 166308575047680 33 NB :=
  (good_split (chkN_sound [(2, 6052930106993, 26276754857533440, 159)] (sk_cons near594 sk_nil) 3 38553694949 166308575047680 33 171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38553694949 166308575047680 171 NB (by decide +kernel) rfl (by decide)))

private theorem near596 : Good 2 166681220783 726940918700160 61 NB :=
  (chkN_sound [] sk_nil 2 166681220783 726940918700160 61 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 241378923863 1049660806922880 73 NB :=
  (chkN_sound [] sk_nil 2 241378923863 1049660806922880 73 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 2 3782768297 16423403980800 81 NB :=
  (chkN_sound [] sk_nil 2 3782768297 16423403980800 81 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 2 23608256941577 102514887648153600 81 NB :=
  (chkN_sound [] sk_nil 2 23608256941577 102514887648153600 81 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 2 329866972127 1431504949476480 85 NB :=
  (chkN_sound [] sk_nil 2 329866972127 1431504949476480 85 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 2 379282375703 1644598616127360 91 NB :=
  (chkN_sound [] sk_nil 2 379282375703 1644598616127360 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near602 : Good 3 47883143 205292549760 39 NB :=
  (good_split (chkN_sound [(2, 166681220783, 726940918700160, 61), (2, 241378923863, 1049660806922880, 73), (2, 3782768297, 16423403980800, 81), (2, 23608256941577, 102514887648153600, 81), (2, 329866972127, 1431504949476480, 85), (2, 379282375703, 1644598616127360, 91)] (sk_cons near596 (sk_cons near597 (sk_cons near598 (sk_cons near599 (sk_cons near600 (sk_cons near601 sk_nil)))))) 3 47883143 205292549760 39 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 47883143 205292549760 91 NB (by decide +kernel) rfl (by decide)))

private theorem near603 : Good 3 65552022767 281250793171200 39 NB :=
  (chkN_sound [] sk_nil 3 65552022767 281250793171200 39 NB (by decide +kernel) rfl (by decide))

private theorem near604 : Good 3 2858753051 12193296968640 49 NB :=
  (chkN_sound [] sk_nil 3 2858753051 12193296968640 49 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 3 78942479 334951002240 63 NB :=
  (chkN_sound [] sk_nil 3 78942479 334951002240 63 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 3 389229128057 1649471612966400 69 NB :=
  (chkN_sound [] sk_nil 3 389229128057 1649471612966400 69 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 3 6523754699 27622652813760 73 NB :=
  (chkN_sound [] sk_nil 3 6523754699 27622652813760 73 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 3 94472147 399780228480 75 NB :=
  (chkN_sound [] sk_nil 3 94472147 399780228480 75 NB (by decide +kernel) rfl (by decide))

private theorem near609 : Good 4 1294139 5402435520 17 NB :=
  (chkN_sound [(3, 40118309, 172877936640, 33), (3, 38553694949, 166308575047680, 33), (3, 47883143, 205292549760, 39), (3, 65552022767, 281250793171200, 39), (3, 2858753051, 12193296968640, 49), (3, 78942479, 334951002240, 63), (3, 389229128057, 1649471612966400, 69), (3, 6523754699, 27622652813760, 73), (3, 94472147, 399780228480, 75)] (sk_cons near593 (sk_cons near595 (sk_cons near602 (sk_cons near603 (sk_cons near604 (sk_cons near605 (sk_cons near606 (sk_cons near607 (sk_cons near608 sk_nil))))))))) 4 1294139 5402435520 17 NB (by decide +kernel) rfl (by decide))

private theorem near610 : Good 2 791253408407 3458941756293120 165 NB :=
  (chkN_sound [] sk_nil 2 791253408407 3458941756293120 165 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 2 936882870077 4091675004395520 195 NB :=
  (chkN_sound [] sk_nil 2 936882870077 4091675004395520 195 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 2 966008762411 4218221654016000 201 NB :=
  (chkN_sound [] sk_nil 2 966008762411 4218221654016000 201 NB (by decide +kernel) rfl (by decide))

private theorem near613 : Good 2 1024260547079 4471314953256960 213 NB :=
  (chkN_sound [] sk_nil 2 1024260547079 4471314953256960 213 NB (by decide +kernel) rfl (by decide))

private theorem near614 : Good 2 1111638224081 4850954902118400 231 NB :=
  (chkN_sound [] sk_nil 2 1111638224081 4850954902118400 231 NB (by decide +kernel) rfl (by decide))

private theorem near615 : Good 2 1315519470419 5736781449461760 273 NB :=
  (chkN_sound [] sk_nil 2 1315519470419 5736781449461760 273 NB (by decide +kernel) rfl (by decide))

private theorem near616 : Good 2 1344645362753 5863328099082240 279 NB :=
  (chkN_sound [] sk_nil 2 1344645362753 5863328099082240 279 NB (by decide +kernel) rfl (by decide))

private theorem near617 : Good 2 1373771255087 5989874748702720 285 NB :=
  (chkN_sound [] sk_nil 2 1373771255087 5989874748702720 285 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 2 1402897147421 6116421398323200 291 NB :=
  (chkN_sound [] sk_nil 2 1402897147421 6116421398323200 291 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 2 1519400716757 6622607996805120 315 NB :=
  (chkN_sound [] sk_nil 2 1519400716757 6622607996805120 315 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 2 2043666778769 8900447689973760 423 NB :=
  (chkN_sound [] sk_nil 2 2043666778769 8900447689973760 423 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near621 : Good 3 4854315389 21091108270080 33 NB :=
  (good_split (chkN_sound [(2, 791253408407, 3458941756293120, 165), (2, 936882870077, 4091675004395520, 195), (2, 966008762411, 4218221654016000, 201), (2, 1024260547079, 4471314953256960, 213), (2, 1111638224081, 4850954902118400, 231), (2, 1315519470419, 5736781449461760, 273), (2, 1344645362753, 5863328099082240, 279), (2, 1373771255087, 5989874748702720, 285), (2, 1402897147421, 6116421398323200, 291), (2, 1519400716757, 6622607996805120, 315)] (sk_cons near610 (sk_cons near611 (sk_cons near612 (sk_cons near613 (sk_cons near614 (sk_cons near615 (sk_cons near616 (sk_cons near617 (sk_cons near618 (sk_cons near619 sk_nil)))))))))) 3 4854315389 21091108270080 33 315 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 2043666778769, 8900447689973760, 423)] (sk_cons near620 sk_nil) 3 4854315389 21091108270080 315 NB (by decide +kernel) rfl (by decide)))

private theorem near622 : Good 2 596767611209 2604751871354880 105 NB :=
  (chkN_sound [] sk_nil 2 596767611209 2604751871354880 105 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 2 944399229389 4107493335598080 165 NB :=
  (chkN_sound [] sk_nil 2 944399229389 4107493335598080 165 NB (by decide +kernel) rfl (by decide))

private theorem near624 : Good 2 1152978200297 5009138214144000 201 NB :=
  (chkN_sound [] sk_nil 2 1152978200297 5009138214144000 201 NB (by decide +kernel) rfl (by decide))

private theorem near625 : Good 2 1222504523933 5309686506992640 213 NB :=
  (chkN_sound [] sk_nil 2 1222504523933 5309686506992640 213 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 2 1326794009387 5760508946265600 231 NB :=
  (chkN_sound [] sk_nil 2 1326794009387 5760508946265600 231 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near627 : Good 3 5793860303 25045691070720 39 NB :=
  (good_split (chkN_sound [(2, 596767611209, 2604751871354880, 105), (2, 944399229389, 4107493335598080, 165), (2, 1152978200297, 5009138214144000, 201), (2, 1222504523933, 5309686506992640, 213), (2, 1326794009387, 5760508946265600, 231)] (sk_cons near622 (sk_cons near623 (sk_cons near624 (sk_cons near625 (sk_cons near626 sk_nil))))) 3 5793860303 25045691070720 39 245 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5793860303 25045691070720 245 NB (by decide +kernel) rfl (by decide)))

private theorem near628 : Good 4 156590819 659097133440 17 NB :=
  (chkN_sound [(3, 4854315389, 21091108270080, 33), (3, 5793860303, 25045691070720, 39)] (sk_cons near621 (sk_cons near627 sk_nil)) 4 156590819 659097133440 17 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 3 63732463333 275519709490400 39 NB :=
  (chkN_sound [] sk_nil 3 63732463333 275519709490400 39 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 3 80957453423 348024896198400 49 NB :=
  (chkN_sound [] sk_nil 3 80957453423 348024896198400 49 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 3 101627441531 435031120248000 61 NB :=
  (chkN_sound [] sk_nil 3 101627441531 435031120248000 61 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 3 105072439549 449532157589600 63 NB :=
  (chkN_sound [] sk_nil 3 105072439549 449532157589600 63 NB (by decide +kernel) rfl (by decide))

private theorem near633 : Good 3 136077421711 580041493664000 81 NB :=
  (chkN_sound [] sk_nil 3 136077421711 580041493664000 81 NB (by decide +kernel) rfl (by decide))

private theorem near634 : Good 4 1722499009 7250518670800 17 NB :=
  (chkN_sound [(3, 63732463333, 275519709490400, 39), (3, 80957453423, 348024896198400, 49), (3, 101627441531, 435031120248000, 61), (3, 105072439549, 449532157589600, 63), (3, 136077421711, 580041493664000, 81)] (sk_cons near629 (sk_cons near630 (sk_cons near631 (sk_cons near632 (sk_cons near633 sk_nil))))) 4 1722499009 7250518670800 17 NB (by decide +kernel) rfl (by decide))

private theorem near635 : Good 4 208422380089 877318161602320 17 NB :=
  (chkN_sound [] sk_nil 4 208422380089 877318161602320 17 NB (by decide +kernel) rfl (by decide))

private theorem near636 : Good 4 2292646180979 9650500227828480 17 NB :=
  (chkN_sound [] sk_nil 4 2292646180979 9650500227828480 17 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 2 784715418179 3425623099392000 105 NB :=
  (chkN_sound [] sk_nil 2 784715418179 3425623099392000 105 NB (by decide +kernel) rfl (by decide))

private theorem near638 : Good 2 1241831195759 5401944118272000 165 NB :=
  (chkN_sound [] sk_nil 2 1241831195759 5401944118272000 165 NB (by decide +kernel) rfl (by decide))

private theorem near639 : Good 2 1470389084549 6390104627712000 195 NB :=
  (chkN_sound [] sk_nil 2 1470389084549 6390104627712000 195 NB (by decide +kernel) rfl (by decide))

private theorem near640 : Good 2 1607523817823 6983000933376000 213 NB :=
  (chkN_sound [] sk_nil 2 1607523817823 6983000933376000 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near641 : Good 3 7618596293 32938683648000 31 NB :=
  (good_split (chkN_sound [(2, 784715418179, 3425623099392000, 105), (2, 1241831195759, 5401944118272000, 165), (2, 1470389084549, 6390104627712000, 195), (2, 1607523817823, 6983000933376000, 213)] (sk_cons near637 (sk_cons near638 (sk_cons near639 (sk_cons near640 sk_nil)))) 3 7618596293 32938683648000 31 213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7618596293 32938683648000 213 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near642 : Good 2 18815486921 82289983488000 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 18815486921 82289983488000 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18815486921 82289983488000 1789 3509 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 18815486921 82289983488000 3509 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near643 : Good 2 20500455899 89550864384000 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 20500455899 89550864384000 75 1339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 20500455899 89550864384000 1339 NB (by decide +kernel) rfl (by decide)))

private theorem near644 : Good 2 22185424877 96811745280000 81 NB :=
  (chkN_sound [] sk_nil 2 22185424877 96811745280000 81 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 2 2864728090763 12468142645248000 103 NB :=
  (chkN_sound [] sk_nil 2 2864728090763 12468142645248000 103 NB (by decide +kernel) rfl (by decide))

private theorem near646 : Good 2 28925300789 125855268864000 105 NB :=
  (chkN_sound [] sk_nil 2 28925300789 125855268864000 105 NB (by decide +kernel) rfl (by decide))

private theorem near647 : Good 2 3585894813347 15590321430528000 115 NB :=
  (chkN_sound [] sk_nil 2 3585894813347 15590321430528000 115 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 2 35665176701 154898792448000 129 NB :=
  (chkN_sound [] sk_nil 2 35665176701 154898792448000 129 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 2 4819292105243 20927068889088000 133 NB :=
  (chkN_sound [] sk_nil 2 4819292105243 20927068889088000 133 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 2 42405052613 183942316032000 153 NB :=
  (chkN_sound [] sk_nil 2 42405052613 183942316032000 153 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 2 44090021591 191203196928000 159 NB :=
  (chkN_sound [] sk_nil 2 44090021591 191203196928000 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near652 : Good 3 280828163 1210146816000 33 NB :=
  (good_split (chkN_sound [(2, 18815486921, 82289983488000, 69), (2, 20500455899, 89550864384000, 75), (2, 22185424877, 96811745280000, 81), (2, 2864728090763, 12468142645248000, 103), (2, 28925300789, 125855268864000, 105), (2, 3585894813347, 15590321430528000, 115), (2, 35665176701, 154898792448000, 129), (2, 4819292105243, 20927068889088000, 133), (2, 42405052613, 183942316032000, 153), (2, 44090021591, 191203196928000, 159)] (sk_cons near642 (sk_cons near643 (sk_cons near644 (sk_cons near645 (sk_cons near646 (sk_cons near647 (sk_cons near648 (sk_cons near649 (sk_cons near650 (sk_cons near651 sk_nil)))))))))) 3 280828163 1210146816000 33 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 280828163 1210146816000 159 NB (by decide +kernel) rfl (by decide)))

private theorem near653 : Good 2 22457194067 97719355392000 69 NB :=
  (chkN_sound [] sk_nil 2 22457194067 97719355392000 69 NB (by decide +kernel) rfl (by decide))

private theorem near654 : Good 2 1689652467041 7347633295872000 73 NB :=
  (chkN_sound [] sk_nil 2 1689652467041 7347633295872000 73 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 2 26479378079 114963947520000 81 NB :=
  (chkN_sound [] sk_nil 2 26479378079 114963947520000 81 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 2 2309068804889 10020545075712000 85 NB :=
  (chkN_sound [] sk_nil 2 2309068804889 10020545075712000 85 NB (by decide +kernel) rfl (by decide))

private theorem near657 : Good 2 2654976629921 11512202294784000 91 NB :=
  (chkN_sound [] sk_nil 2 2654976629921 11512202294784000 91 NB (by decide +kernel) rfl (by decide))

private theorem near658 : Good 2 3419191592201 14805919391232000 103 NB :=
  (chkN_sound [] sk_nil 2 3419191592201 14805919391232000 103 NB (by decide +kernel) rfl (by decide))

private theorem near659 : Good 2 34523746103 149453131776000 105 NB :=
  (chkN_sound [] sk_nil 2 34523746103 149453131776000 105 NB (by decide +kernel) rfl (by decide))

private theorem near660 : Good 2 42568114127 183942316032000 129 NB :=
  (chkN_sound [] sk_nil 2 42568114127 183942316032000 129 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 2 5752058319161 24850894305792000 133 NB :=
  (chkN_sound [] sk_nil 2 5752058319161 24850894305792000 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near662 : Good 3 335182001 1437049344000 39 NB :=
  (good_split (chkN_sound [(2, 22457194067, 97719355392000, 69), (2, 1689652467041, 7347633295872000, 73), (2, 26479378079, 114963947520000, 81), (2, 2309068804889, 10020545075712000, 85), (2, 2654976629921, 11512202294784000, 91), (2, 3419191592201, 14805919391232000, 103), (2, 34523746103, 149453131776000, 105), (2, 42568114127, 183942316032000, 129), (2, 5752058319161, 24850894305792000, 133)] (sk_cons near653 (sk_cons near654 (sk_cons near655 (sk_cons near656 (sk_cons near657 (sk_cons near658 (sk_cons near659 (sk_cons near660 (sk_cons near661 sk_nil))))))))) 3 335182001 1437049344000 39 147 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 335182001 1437049344000 147 NB (by decide +kernel) rfl (by decide)))

private theorem near663 : Good 3 552597353 2344659456000 63 NB :=
  (chkN_sound [] sk_nil 3 552597353 2344659456000 63 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 3 606951191 2571561984000 69 NB :=
  (chkN_sound [] sk_nil 3 606951191 2571561984000 69 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 3 661305029 2798464512000 75 NB :=
  (chkN_sound [] sk_nil 3 661305029 2798464512000 75 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 4 9058973 37817088000 17 NB :=
  (chkN_sound [(3, 7618596293, 32938683648000, 31), (3, 280828163, 1210146816000, 33), (3, 335182001, 1437049344000, 39), (3, 552597353, 2344659456000, 63), (3, 606951191, 2571561984000, 69), (3, 661305029, 2798464512000, 75)] (sk_cons near641 (sk_cons near652 (sk_cons near662 (sk_cons near663 (sk_cons near664 (sk_cons near665 sk_nil)))))) 4 9058973 37817088000 17 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 3 40557022121 175320019968000 39 NB :=
  (chkN_sound [] sk_nil 3 40557022121 175320019968000 39 NB (by decide +kernel) rfl (by decide))

private theorem near668 : Good 4 1096135733 4613684736000 17 NB :=
  (chkN_sound [(3, 40557022121, 175320019968000, 39)] (sk_cons near667 sk_nil) 4 1096135733 4613684736000 17 NB (by decide +kernel) rfl (by decide))

private theorem near669 : Good 4 12057493063 50753683520000 17 NB :=
  (chkN_sound [] sk_nil 4 12057493063 50753683520000 17 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 4 1458956660623 6141233523008000 17 NB :=
  (chkN_sound [] sk_nil 4 1458956660623 6141233523008000 17 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 3 96324059909 415080429680640 33 NB :=
  (chkN_sound [] sk_nil 3 96324059909 415080429680640 33 NB (by decide +kernel) rfl (by decide))

private theorem near672 : Good 3 114967426343 492908010245760 39 NB :=
  (chkN_sound [] sk_nil 3 114967426343 492908010245760 39 NB (by decide +kernel) rfl (by decide))

private theorem near673 : Good 4 3107227739 12971263427520 17 NB :=
  (chkN_sound [(3, 96324059909, 415080429680640, 33), (3, 114967426343, 492908010245760, 39)] (sk_cons near671 (sk_cons near672 sk_nil)) 4 3107227739 12971263427520 17 NB (by decide +kernel) rfl (by decide))

private theorem near674 : Good 4 375974556419 1582494138157440 17 NB :=
  (chkN_sound [] sk_nil 4 375974556419 1582494138157440 17 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 4 4135720120609 17408516458350800 17 NB :=
  (chkN_sound [] sk_nil 4 4135720120609 17408516458350800 17 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 4 152254159211 635591908263360 17 NB :=
  (chkN_sound [] sk_nil 4 152254159211 635591908263360 17 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 4 1065779114477 4449143357882880 17 NB :=
  (chkN_sound [] sk_nil 4 1065779114477 4449143357882880 17 NB (by decide +kernel) rfl (by decide))

private theorem near678 : Good 3 16290206163 70819864987755 31 NB :=
  (chkN_sound [] sk_nil 3 16290206163 70819864987755 31 NB (by decide +kernel) rfl (by decide))

private theorem near679 : Good 2 76259859291 333040375418880 129 NB :=
  (chkN_sound [] sk_nil 2 76259859291 333040375418880 129 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 2 94273999281 411096713407680 159 NB :=
  (chkN_sound [] sk_nil 2 94273999281 411096713407680 159 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 2 97876827279 426707981005440 165 NB :=
  (chkN_sound [] sk_nil 2 97876827279 426707981005440 165 NB (by decide +kernel) rfl (by decide))

private theorem near682 : Good 2 119493795267 520375586592000 201 NB :=
  (chkN_sound [] sk_nil 2 119493795267 520375586592000 201 NB (by decide +kernel) rfl (by decide))

private theorem near683 : Good 2 126699451263 551598122187520 213 NB :=
  (chkN_sound [] sk_nil 2 126699451263 551598122187520 213 NB (by decide +kernel) rfl (by decide))

private theorem near684 : Good 2 137507935257 598431924580800 231 NB :=
  (chkN_sound [] sk_nil 2 137507935257 598431924580800 231 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 2 162727731243 707710797765120 273 NB :=
  (chkN_sound [] sk_nil 2 162727731243 707710797765120 273 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near686 : Good 3 600471333 2601877932960 33 NB :=
  (good_split (chkN_sound [(2, 76259859291, 333040375418880, 129), (2, 94273999281, 411096713407680, 159), (2, 97876827279, 426707981005440, 165), (2, 119493795267, 520375586592000, 201), (2, 126699451263, 551598122187520, 213), (2, 137507935257, 598431924580800, 231), (2, 162727731243, 707710797765120, 273)] (sk_cons near679 (sk_cons near680 (sk_cons near681 (sk_cons near682 (sk_cons near683 (sk_cons near684 (sk_cons near685 sk_nil))))))) 3 600471333 2601877932960 33 273 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 600471333 2601877932960 273 NB (by decide +kernel) rfl (by decide)))

private theorem near687 : Good 2 56618635689 247178403631200 81 NB :=
  (chkN_sound [] sk_nil 2 56618635689 247178403631200 81 NB (by decide +kernel) rfl (by decide))

private theorem near688 : Good 2 91019832057 395485445809920 129 NB :=
  (chkN_sound [] sk_nil 2 91019832057 395485445809920 129 NB (by decide +kernel) rfl (by decide))

private theorem near689 : Good 2 108220430241 469638966899280 153 NB :=
  (chkN_sound [] sk_nil 2 108220430241 469638966899280 153 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 2 112520579787 488177347171620 159 NB :=
  (chkN_sound [] sk_nil 2 112520579787 488177347171620 159 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 2 116820729333 506715727443960 165 NB :=
  (chkN_sound [] sk_nil 2 116820729333 506715727443960 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near692 : Good 3 716691591 3089730045390 39 NB :=
  (good_split (chkN_sound [(2, 56618635689, 247178403631200, 81), (2, 91019832057, 395485445809920, 129), (2, 108220430241, 469638966899280, 153), (2, 112520579787, 488177347171620, 159), (2, 116820729333, 506715727443960, 165)] (sk_cons near687 (sk_cons near688 (sk_cons near689 (sk_cons near690 (sk_cons near691 sk_nil))))) 3 716691591 3089730045390 39 191 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 716691591 3089730045390 191 NB (by decide +kernel) rfl (by decide)))

private theorem near693 : Good 2 2572322340357 11207589196225200 81 NB :=
  (chkN_sound [] sk_nil 2 2572322340357 11207589196225200 81 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 2 4135252369941 17932142713960320 129 NB :=
  (chkN_sound [] sk_nil 2 4135252369941 17932142713960320 129 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 2 4916717384733 21294419472827880 153 NB :=
  (chkN_sound [] sk_nil 2 4916717384733 21294419472827880 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near696 : Good 3 32561042283 140094864952815 43 NB :=
  (good_split (chkN_sound [(2, 2572322340357, 11207589196225200, 81), (2, 4135252369941, 17932142713960320, 129), (2, 4916717384733, 21294419472827880, 153)] (sk_cons near693 (sk_cons near694 (sk_cons near695 sk_nil))) 3 32561042283 140094864952815 43 181 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32561042283 140094864952815 181 NB (by decide +kernel) rfl (by decide)))

private theorem near697 : Good 3 42788424987 183513702959085 49 NB :=
  (chkN_sound [] sk_nil 3 42788424987 183513702959085 49 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 3 67427119683 287914055019105 61 NB :=
  (chkN_sound [] sk_nil 3 67427119683 287914055019105 61 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 3 1181572623 5041138495110 63 NB :=
  (chkN_sound [] sk_nil 3 1181572623 5041138495110 63 NB (by decide +kernel) rfl (by decide))

private theorem near700 : Good 4 19370043 81308685405 17 NB :=
  (chkN_sound [(3, 16290206163, 70819864987755, 31), (3, 600471333, 2601877932960, 33), (3, 716691591, 3089730045390, 39), (3, 32561042283, 140094864952815, 43), (3, 42788424987, 183513702959085, 49), (3, 67427119683, 287914055019105, 61), (3, 1181572623, 5041138495110, 63)] (sk_cons near678 (sk_cons near686 (sk_cons near692 (sk_cons near696 (sk_cons near697 (sk_cons near698 (sk_cons near699 sk_nil))))))) 4 19370043 81308685405 17 NB (by decide +kernel) rfl (by decide))

private theorem near701 : Good 3 142970287383 609981514112094 63 NB :=
  (chkN_sound [] sk_nil 3 142970287383 609981514112094 63 NB (by decide +kernel) rfl (by decide))

private theorem near702 : Good 4 2343775203 9838411517937 17 NB :=
  (chkN_sound [(3, 142970287383, 609981514112094, 63)] (sk_cons near701 sk_nil) 4 2343775203 9838411517937 17 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 2 8824371633 38511823833600 105 NB :=
  (chkN_sound [] sk_nil 2 8824371633 38511823833600 105 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 2 1093965061959 4770652177387200 115 NB :=
  (chkN_sound [] sk_nil 2 1093965061959 4770652177387200 115 NB (by decide +kernel) rfl (by decide))

private theorem near705 : Good 2 10880535897 47399167795200 129 NB :=
  (chkN_sound [] sk_nil 2 10880535897 47399167795200 129 NB (by decide +kernel) rfl (by decide))

private theorem near706 : Good 2 1470243122271 6403701630331200 133 NB :=
  (chkN_sound [] sk_nil 2 1470243122271 6403701630331200 133 NB (by decide +kernel) rfl (by decide))

private theorem near707 : Good 2 12936700161 56286511756800 153 NB :=
  (chkN_sound [] sk_nil 2 12936700161 56286511756800 153 NB (by decide +kernel) rfl (by decide))

private theorem near708 : Good 2 13450741227 58508347747200 159 NB :=
  (chkN_sound [] sk_nil 2 13450741227 58508347747200 159 NB (by decide +kernel) rfl (by decide))

private theorem near709 : Good 2 13964782293 60730183737600 165 NB :=
  (chkN_sound [] sk_nil 2 13964782293 60730183737600 165 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 2 2389348548279 10389675397108800 169 NB :=
  (chkN_sound [] sk_nil 2 2389348548279 10389675397108800 169 NB (by decide +kernel) rfl (by decide))

private theorem near711 : Good 2 2564122510719 11147321469835200 175 NB :=
  (chkN_sound [] sk_nil 2 2564122510719 11147321469835200 175 NB (by decide +kernel) rfl (by decide))

private theorem near712 : Good 2 16534987623 71839363689600 195 NB :=
  (chkN_sound [] sk_nil 2 16534987623 71839363689600 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near713 : Good 3 85673511 370305998400 31 NB :=
  (good_split (chkN_sound [(2, 8824371633, 38511823833600, 105), (2, 1093965061959, 4770652177387200, 115), (2, 10880535897, 47399167795200, 129), (2, 1470243122271, 6403701630331200, 133), (2, 12936700161, 56286511756800, 153), (2, 13450741227, 58508347747200, 159), (2, 13964782293, 60730183737600, 165), (2, 2389348548279, 10389675397108800, 169), (2, 2564122510719, 11147321469835200, 175), (2, 16534987623, 71839363689600, 195)] (sk_cons near703 (sk_cons near704 (sk_cons near705 (sk_cons near706 (sk_cons near707 (sk_cons near708 (sk_cons near709 (sk_cons near710 (sk_cons near711 (sk_cons near712 sk_nil)))))))))) 3 85673511 370305998400 31 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 85673511 370305998400 195 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near714 : Good 2 211586067 925127270400 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 211586067 925127270400 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 211586067 925127270400 1789 3129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 211586067 925127270400 3129 4101 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 211586067 925127270400 4101 5109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 211586067 925127270400 5109 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near715 : Good 2 15919483041 69561407846400 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 15919483041 69561407846400 73 1433 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 15919483041 69561407846400 1433 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near716 : Good 2 230534073 1006756147200 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 230534073 1006756147200 75 1111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 230534073 1006756147200 1111 NB (by decide +kernel) rfl (by decide)))

private theorem near717 : Good 2 249482079 1088385024000 81 NB :=
  (chkN_sound [] sk_nil 2 249482079 1088385024000 81 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 2 1557017655039 6793699319808000 81 NB :=
  (chkN_sound [] sk_nil 2 1557017655039 6793699319808000 81 NB (by decide +kernel) rfl (by decide))

private theorem near719 : Good 2 21755468889 94866359654400 85 NB :=
  (chkN_sound [] sk_nil 2 21755468889 94866359654400 85 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 2 25014525921 108988155340800 91 NB :=
  (chkN_sound [] sk_nil 2 25014525921 108988155340800 91 NB (by decide +kernel) rfl (by decide))

private theorem near721 : Good 2 32214768201 140170386278400 103 NB :=
  (chkN_sound [] sk_nil 2 32214768201 140170386278400 103 NB (by decide +kernel) rfl (by decide))

private theorem near722 : Good 2 325274103 1414900531200 105 NB :=
  (chkN_sound [] sk_nil 2 325274103 1414900531200 105 NB (by decide +kernel) rfl (by decide))

private theorem near723 : Good 2 40324514769 175270803302400 115 NB :=
  (chkN_sound [] sk_nil 2 40324514769 175270803302400 115 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 2 94515811929 409545679718400 175 NB :=
  (chkN_sound [] sk_nil 2 94515811929 409545679718400 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near725 : Good 3 3158001 13604812800 33 NB :=
  (good_split (chkN_sound [(2, 211586067, 925127270400, 69), (2, 15919483041, 69561407846400, 73), (2, 230534073, 1006756147200, 75), (2, 249482079, 1088385024000, 81), (2, 1557017655039, 6793699319808000, 81), (2, 21755468889, 94866359654400, 85), (2, 25014525921, 108988155340800, 91), (2, 32214768201, 140170386278400, 103), (2, 325274103, 1414900531200, 105), (2, 40324514769, 175270803302400, 115)] (sk_cons near714 (sk_cons near715 (sk_cons near716 (sk_cons near717 (sk_cons near718 (sk_cons near719 (sk_cons near720 (sk_cons near721 (sk_cons near722 (sk_cons near723 sk_nil)))))))))) 3 3158001 13604812800 33 115 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 94515811929, 409545679718400, 175)] (sk_cons near724 sk_nil) 3 3158001 13604812800 115 191 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3158001 13604812800 191 NB (by decide +kernel) rfl (by decide))))

private theorem near726 : Good 2 221543244153 968499413606400 75 NB :=
  (chkN_sound [] sk_nil 2 221543244153 968499413606400 75 NB (by decide +kernel) rfl (by decide))

private theorem near727 : Good 2 239752277919 1047026393088000 81 NB :=
  (chkN_sound [] sk_nil 2 239752277919 1047026393088000 81 NB (by decide +kernel) rfl (by decide))

private theorem near728 : Good 3 3034838961 13087829913600 33 NB :=
  (chkN_sound [(2, 221543244153, 968499413606400, 75), (2, 239752277919, 1047026393088000, 81)] (sk_cons near726 (sk_cons near727 sk_nil)) 3 3034838961 13087829913600 33 NB (by decide +kernel) rfl (by decide))

private theorem near729 : Good 2 855542913687 3728157462412800 63 NB :=
  (chkN_sound [] sk_nil 2 855542913687 3728157462412800 63 NB (by decide +kernel) rfl (by decide))

private theorem near730 : Good 2 252538209 1098588633600 69 NB :=
  (chkN_sound [] sk_nil 2 252538209 1098588633600 69 NB (by decide +kernel) rfl (by decide))

private theorem near731 : Good 2 1133644020201 4932662964864000 69 NB :=
  (chkN_sound [] sk_nil 2 1133644020201 4932662964864000 69 NB (by decide +kernel) rfl (by decide))

private theorem near732 : Good 2 19000673307 82604171817600 73 NB :=
  (chkN_sound [] sk_nil 2 19000673307 82604171817600 73 NB (by decide +kernel) rfl (by decide))

private theorem near733 : Good 2 297768933 1292457216000 81 NB :=
  (chkN_sound [] sk_nil 2 297768933 1292457216000 81 NB (by decide +kernel) rfl (by decide))

private theorem near734 : Good 2 1858375910853 8067517942272000 81 NB :=
  (chkN_sound [] sk_nil 2 1858375910853 8067517942272000 81 NB (by decide +kernel) rfl (by decide))

private theorem near735 : Good 2 25966204803 112653802089600 85 NB :=
  (chkN_sound [] sk_nil 2 25966204803 112653802089600 85 NB (by decide +kernel) rfl (by decide))

private theorem near736 : Good 2 29856047067 129423434467200 91 NB :=
  (chkN_sound [] sk_nil 2 29856047067 129423434467200 91 NB (by decide +kernel) rfl (by decide))

private theorem near737 : Good 2 38449884627 166452333705600 103 NB :=
  (chkN_sound [] sk_nil 2 38449884627 166452333705600 103 NB (by decide +kernel) rfl (by decide))

private theorem near738 : Good 2 388230381 1680194380800 105 NB :=
  (chkN_sound [] sk_nil 2 388230381 1680194380800 105 NB (by decide +kernel) rfl (by decide))

private theorem near739 : Good 2 4118736112029 17826862380288000 105 NB :=
  (chkN_sound [] sk_nil 2 4118736112029 17826862380288000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near740 : Good 3 3769227 16155715200 39 NB :=
  (good_split (chkN_sound [(2, 855542913687, 3728157462412800, 63), (2, 252538209, 1098588633600, 69), (2, 1133644020201, 4932662964864000, 69), (2, 19000673307, 82604171817600, 73), (2, 297768933, 1292457216000, 81), (2, 1858375910853, 8067517942272000, 81), (2, 25966204803, 112653802089600, 85), (2, 29856047067, 129423434467200, 91), (2, 38449884627, 166452333705600, 103), (2, 388230381, 1680194380800, 105), (2, 4118736112029, 17826862380288000, 105)] (sk_cons near729 (sk_cons near730 (sk_cons near731 (sk_cons near732 (sk_cons near733 (sk_cons near734 (sk_cons near735 (sk_cons near736 (sk_cons near737 (sk_cons near738 (sk_cons near739 sk_nil))))))))))) 3 3769227 16155715200 39 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3769227 16155715200 105 NB (by decide +kernel) rfl (by decide)))

private theorem near741 : Good 2 407645669277 1770666385920000 81 NB :=
  (chkN_sound [] sk_nil 2 407645669277 1770666385920000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near742 : Good 3 5160071763 22133329824000 39 NB :=
  (good_split (chkN_sound [(2, 407645669277, 1770666385920000, 81)] (sk_cons near741 sk_nil) 3 5160071763 22133329824000 39 119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5160071763 22133329824000 119 NB (by decide +kernel) rfl (by decide)))

private theorem near743 : Good 2 378280538559 1653329552174400 49 NB :=
  (chkN_sound [] sk_nil 2 378280538559 1653329552174400 49 NB (by decide +kernel) rfl (by decide))

private theorem near744 : Good 2 863246806191 3745447053729600 73 NB :=
  (chkN_sound [] sk_nil 2 863246806191 3745447053729600 73 NB (by decide +kernel) rfl (by decide))

private theorem near745 : Good 2 12500896023 54207526300800 75 NB :=
  (chkN_sound [] sk_nil 2 12500896023 54207526300800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near746 : Good 3 171245151 732534139200 43 NB :=
  (good_split (chkN_sound [(2, 378280538559, 1653329552174400, 49), (2, 863246806191, 3745447053729600, 73), (2, 12500896023, 54207526300800, 75)] (sk_cons near743 (sk_cons near744 (sk_cons near745 sk_nil))) 3 171245151 732534139200 43 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 171245151 732534139200 81 NB (by decide +kernel) rfl (by decide)))

private theorem near747 : Good 3 225033039 959564452800 49 NB :=
  (chkN_sound [] sk_nil 3 225033039 959564452800 49 NB (by decide +kernel) rfl (by decide))

private theorem near748 : Good 3 354612951 1505457566400 61 NB :=
  (chkN_sound [] sk_nil 3 354612951 1505457566400 61 NB (by decide +kernel) rfl (by decide))

private theorem near749 : Good 3 6214131 26359324800 63 NB :=
  (chkN_sound [] sk_nil 3 6214131 26359324800 63 NB (by decide +kernel) rfl (by decide))

private theorem near750 : Good 3 23122781451 98109406905600 63 NB :=
  (chkN_sound [] sk_nil 3 23122781451 98109406905600 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near751 : Good 4 101871 425150400 17 NB :=
  (good_split (chkN_sound [(3, 85673511, 370305998400, 31), (3, 3158001, 13604812800, 33), (3, 3034838961, 13087829913600, 33), (3, 3769227, 16155715200, 39), (3, 5160071763, 22133329824000, 39), (3, 171245151, 732534139200, 43), (3, 225033039, 959564452800, 49), (3, 354612951, 1505457566400, 61), (3, 6214131, 26359324800, 63), (3, 23122781451, 98109406905600, 63)] (sk_cons near713 (sk_cons near725 (sk_cons near728 (sk_cons near740 (sk_cons near742 (sk_cons near746 (sk_cons near747 (sk_cons near748 (sk_cons near749 (sk_cons near750 sk_nil)))))))))) 4 101871 425150400 17 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 101871 425150400 63 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near752 : Good 2 57699836271 252287648563200 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 57699836271 252287648563200 153 1873 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 57699836271 252287648563200 1873 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near753 : Good 2 59992544997 262246371532800 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 59992544997 262246371532800 159 1755 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 59992544997 262246371532800 1755 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near754 : Good 2 62285253723 272205094502400 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 62285253723 272205094502400 165 1581 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 62285253723 272205094502400 1581 NB (by decide +kernel) rfl (by decide)))

private theorem near755 : Good 2 73748797353 321998709350400 195 NB :=
  (chkN_sound [] sk_nil 2 73748797353 321998709350400 195 NB (by decide +kernel) rfl (by decide))

private theorem near756 : Good 2 76041506079 331957432320000 201 NB :=
  (chkN_sound [] sk_nil 2 76041506079 331957432320000 201 NB (by decide +kernel) rfl (by decide))

private theorem near757 : Good 2 80626923531 351874878259200 213 NB :=
  (chkN_sound [] sk_nil 2 80626923531 351874878259200 213 NB (by decide +kernel) rfl (by decide))

private theorem near758 : Good 2 105846719517 461420830924800 279 NB :=
  (chkN_sound [] sk_nil 2 105846719517 461420830924800 279 NB (by decide +kernel) rfl (by decide))

private theorem near759 : Good 2 108139428243 471379553894400 285 NB :=
  (chkN_sound [] sk_nil 2 108139428243 471379553894400 285 NB (by decide +kernel) rfl (by decide))

private theorem near760 : Good 2 110432136969 481338276864000 291 NB :=
  (chkN_sound [] sk_nil 2 110432136969 481338276864000 291 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near761 : Good 3 382118121 1659787161600 33 NB :=
  (good_split (chkN_sound [(2, 57699836271, 252287648563200, 153), (2, 59992544997, 262246371532800, 159), (2, 62285253723, 272205094502400, 165), (2, 73748797353, 321998709350400, 195), (2, 76041506079, 331957432320000, 201), (2, 80626923531, 351874878259200, 213), (2, 105846719517, 461420830924800, 279), (2, 108139428243, 471379553894400, 285), (2, 110432136969, 481338276864000, 291)] (sk_cons near752 (sk_cons near753 (sk_cons near754 (sk_cons near755 (sk_cons near756 (sk_cons near757 (sk_cons near758 (sk_cons near759 (sk_cons near760 sk_nil))))))))) 3 382118121 1659787161600 33 307 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 382118121 1659787161600 307 415 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 382118121 1659787161600 415 NB (by decide +kernel) rfl (by decide))))

private theorem near762 : Good 2 46975876101 204983714457600 105 NB :=
  (chkN_sound [] sk_nil 2 46975876101 204983714457600 105 NB (by decide +kernel) rfl (by decide))

private theorem near763 : Good 2 68867546517 299591582668800 153 NB :=
  (chkN_sound [] sk_nil 2 68867546517 299591582668800 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near764 : Good 3 456076467 1970997254400 39 NB :=
  (good_split (chkN_sound [(2, 46975876101, 204983714457600, 105), (2, 68867546517, 299591582668800, 153)] (sk_cons near762 (sk_cons near763 sk_nil)) 3 456076467 1970997254400 39 163 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 456076467 1970997254400 163 NB (by decide +kernel) rfl (by decide)))

private theorem near765 : Good 2 2631524235417 11439253117747200 129 NB :=
  (chkN_sound [] sk_nil 2 2631524235417 11439253117747200 129 NB (by decide +kernel) rfl (by decide))

private theorem near766 : Good 2 3128820153921 13584113077324800 153 NB :=
  (chkN_sound [] sk_nil 2 3128820153921 13584113077324800 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near767 : Good 3 20720663271 89369164982400 43 NB :=
  (good_split (chkN_sound [(2, 2631524235417, 11439253117747200, 129), (2, 3128820153921, 13584113077324800, 153)] (sk_cons near765 (sk_cons near766 sk_nil)) 3 20720663271 89369164982400 43 167 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20720663271 89369164982400 167 NB (by decide +kernel) rfl (by decide)))

private theorem near768 : Good 2 2804586765057 12174953777126400 105 NB :=
  (chkN_sound [] sk_nil 2 2804586765057 12174953777126400 105 NB (by decide +kernel) rfl (by decide))

private theorem near769 : Good 2 3458082710313 14984558494924800 129 NB :=
  (chkN_sound [] sk_nil 2 3458082710313 14984558494924800 129 NB (by decide +kernel) rfl (by decide))

private theorem near770 : Good 2 4111578655569 17794163212723200 153 NB :=
  (chkN_sound [] sk_nil 2 4111578655569 17794163212723200 153 NB (by decide +kernel) rfl (by decide))

private theorem near771 : Good 2 4274952641883 18496564392172800 159 NB :=
  (chkN_sound [] sk_nil 2 4274952641883 18496564392172800 159 NB (by decide +kernel) rfl (by decide))

private theorem near772 : Good 2 4438326628197 19198965571622400 165 NB :=
  (chkN_sound [] sk_nil 2 4438326628197 19198965571622400 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near773 : Good 3 27228997719 117066863241600 49 NB :=
  (good_split (chkN_sound [(2, 2804586765057, 12174953777126400, 105), (2, 3458082710313, 14984558494924800, 129), (2, 4111578655569, 17794163212723200, 153), (2, 4274952641883, 18496564392172800, 159), (2, 4438326628197, 19198965571622400, 165)] (sk_cons near768 (sk_cons near769 (sk_cons near770 (sk_cons near771 (sk_cons near772 sk_nil))))) 3 27228997719 117066863241600 49 173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 27228997719 117066863241600 173 NB (by decide +kernel) rfl (by decide)))

private theorem near774 : Good 3 42908167071 183665823100800 61 NB :=
  (chkN_sound [] sk_nil 3 42908167071 183665823100800 61 NB (by decide +kernel) rfl (by decide))

private theorem near775 : Good 3 825868197 3527047718400 69 NB :=
  (chkN_sound [] sk_nil 3 825868197 3527047718400 69 NB (by decide +kernel) rfl (by decide))

private theorem near776 : Good 3 899826543 3838257811200 75 NB :=
  (chkN_sound [] sk_nil 3 899826543 3838257811200 75 NB (by decide +kernel) rfl (by decide))

private theorem near777 : Good 4 12326391 51868348800 17 NB :=
  (chkN_sound [(3, 382118121, 1659787161600, 33), (3, 456076467, 1970997254400, 39), (3, 20720663271, 89369164982400, 43), (3, 27228997719, 117066863241600, 49), (3, 42908167071, 183665823100800, 61), (3, 825868197, 3527047718400, 69), (3, 899826543, 3838257811200, 75)] (sk_cons near761 (sk_cons near764 (sk_cons near767 (sk_cons near773 (sk_cons near774 (sk_cons near775 (sk_cons near776 sk_nil))))))) 4 12326391 51868348800 17 NB (by decide +kernel) rfl (by decide))

private theorem near778 : Good 2 1089196887933 4758697798440000 279 NB :=
  (chkN_sound [] sk_nil 2 1089196887933 4758697798440000 279 NB (by decide +kernel) rfl (by decide))

private theorem near779 : Good 2 1112789600307 4861403506320000 285 NB :=
  (chkN_sound [] sk_nil 2 1112789600307 4861403506320000 285 NB (by decide +kernel) rfl (by decide))

private theorem near780 : Good 2 1230753162177 5374932045720000 315 NB :=
  (chkN_sound [] sk_nil 2 1230753162177 5374932045720000 315 NB (by decide +kernel) rfl (by decide))

private theorem near781 : Good 2 1301531299299 5683049169360000 333 NB :=
  (chkN_sound [] sk_nil 2 1301531299299 5683049169360000 333 NB (by decide +kernel) rfl (by decide))

private theorem near782 : Good 2 1325124011673 5785754877240000 339 NB :=
  (chkN_sound [] sk_nil 2 1325124011673 5785754877240000 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near783 : Good 3 3932118729 17117617980000 31 NB :=
  (good_split (chkN_sound [(2, 1089196887933, 4758697798440000, 279), (2, 1112789600307, 4861403506320000, 285), (2, 1230753162177, 5374932045720000, 315), (2, 1301531299299, 5683049169360000, 333), (2, 1325124011673, 5785754877240000, 339)] (sk_cons near778 (sk_cons near779 (sk_cons near780 (sk_cons near781 (sk_cons near782 sk_nil))))) 3 3932118729 17117617980000 31 355 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3932118729 17117617980000 355 NB (by decide +kernel) rfl (by decide)))

private theorem near784 : Good 2 659917994967 2884889216896000 159 NB :=
  (chkN_sound [] sk_nil 2 659917994967 2884889216896000 159 NB (by decide +kernel) rfl (by decide))

private theorem near785 : Good 2 685137790953 2994441971968000 165 NB :=
  (chkN_sound [] sk_nil 2 685137790953 2994441971968000 165 NB (by decide +kernel) rfl (by decide))

private theorem near786 : Good 2 727170784263 3177029897088000 175 NB :=
  (chkN_sound [] sk_nil 2 727170784263 3177029897088000 175 NB (by decide +kernel) rfl (by decide))

private theorem near787 : Good 2 802830172221 3505688162304000 193 NB :=
  (chkN_sound [] sk_nil 2 802830172221 3505688162304000 193 NB (by decide +kernel) rfl (by decide))

private theorem near788 : Good 2 811236770883 3542205747328000 195 NB :=
  (chkN_sound [] sk_nil 2 811236770883 3542205747328000 195 NB (by decide +kernel) rfl (by decide))

private theorem near789 : Good 2 836456566869 3651758502400000 201 NB :=
  (chkN_sound [] sk_nil 2 836456566869 3651758502400000 201 NB (by decide +kernel) rfl (by decide))

private theorem near790 : Good 2 886896158841 3870864012544000 213 NB :=
  (chkN_sound [] sk_nil 2 886896158841 3870864012544000 213 NB (by decide +kernel) rfl (by decide))

private theorem near791 : Good 2 954148948137 4163004692736000 229 NB :=
  (chkN_sound [] sk_nil 2 954148948137 4163004692736000 229 NB (by decide +kernel) rfl (by decide))

private theorem near792 : Good 2 962555546799 4199522277760000 231 NB :=
  (chkN_sound [] sk_nil 2 962555546799 4199522277760000 231 NB (by decide +kernel) rfl (by decide))

private theorem near793 : Good 2 1004588540109 4382110202880000 241 NB :=
  (chkN_sound [] sk_nil 2 1004588540109 4382110202880000 241 NB (by decide +kernel) rfl (by decide))

private theorem near794 : Good 2 1164313914687 5075944318336000 279 NB :=
  (chkN_sound [] sk_nil 2 1164313914687 5075944318336000 279 NB (by decide +kernel) rfl (by decide))

private theorem near795 : Good 2 1181127112011 5148979488384000 283 NB :=
  (chkN_sound [] sk_nil 2 1181127112011 5148979488384000 283 NB (by decide +kernel) rfl (by decide))

private theorem near796 : Good 2 1189533710673 5185497073408000 285 NB :=
  (chkN_sound [] sk_nil 2 1189533710673 5185497073408000 285 NB (by decide +kernel) rfl (by decide))

private theorem near797 : Good 2 1214753506659 5295049828480000 291 NB :=
  (chkN_sound [] sk_nil 2 1214753506659 5295049828480000 291 NB (by decide +kernel) rfl (by decide))

private theorem near798 : Good 2 1307226091941 5696743263744000 313 NB :=
  (chkN_sound [] sk_nil 2 1307226091941 5696743263744000 313 NB (by decide +kernel) rfl (by decide))

private theorem near799 : Good 2 1315632690603 5733260848768000 315 NB :=
  (chkN_sound [] sk_nil 2 1315632690603 5733260848768000 315 NB (by decide +kernel) rfl (by decide))

private theorem near800 : Good 2 1332445887927 5806296018816000 319 NB :=
  (chkN_sound [] sk_nil 2 1332445887927 5806296018816000 319 NB (by decide +kernel) rfl (by decide))

private theorem near801 : Good 2 1391292078561 6061919113984000 333 NB :=
  (chkN_sound [] sk_nil 2 1391292078561 6061919113984000 333 NB (by decide +kernel) rfl (by decide))

private theorem near802 : Good 2 1416511874547 6171471869056000 339 NB :=
  (chkN_sound [] sk_nil 2 1416511874547 6171471869056000 339 NB (by decide +kernel) rfl (by decide))

private theorem near803 : Good 2 1458544867857 6354059794176000 349 NB :=
  (chkN_sound [] sk_nil 2 1458544867857 6354059794176000 349 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near804 : Good 3 4203299331 18258792512000 33 NB :=
  (good_split (chkN_sound [(2, 659917994967, 2884889216896000, 159), (2, 685137790953, 2994441971968000, 165), (2, 727170784263, 3177029897088000, 175), (2, 802830172221, 3505688162304000, 193), (2, 811236770883, 3542205747328000, 195), (2, 836456566869, 3651758502400000, 201), (2, 886896158841, 3870864012544000, 213), (2, 954148948137, 4163004692736000, 229), (2, 962555546799, 4199522277760000, 231), (2, 1004588540109, 4382110202880000, 241)] (sk_cons near784 (sk_cons near785 (sk_cons near786 (sk_cons near787 (sk_cons near788 (sk_cons near789 (sk_cons near790 (sk_cons near791 (sk_cons near792 (sk_cons near793 sk_nil)))))))))) 3 4203299331 18258792512000 33 241 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1164313914687, 5075944318336000, 279), (2, 1181127112011, 5148979488384000, 283), (2, 1189533710673, 5185497073408000, 285), (2, 1214753506659, 5295049828480000, 291), (2, 1307226091941, 5696743263744000, 313), (2, 1315632690603, 5733260848768000, 315), (2, 1332445887927, 5806296018816000, 319), (2, 1391292078561, 6061919113984000, 333), (2, 1416511874547, 6171471869056000, 339), (2, 1458544867857, 6354059794176000, 349)] (sk_cons near794 (sk_cons near795 (sk_cons near796 (sk_cons near797 (sk_cons near798 (sk_cons near799 (sk_cons near800 (sk_cons near801 (sk_cons near802 (sk_cons near803 sk_nil)))))))))) 3 4203299331 18258792512000 241 349 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4203299331 18258792512000 349 NB (by decide +kernel) rfl (by decide))))

private theorem near805 : Good 2 506700954837 2211596243016000 103 NB :=
  (chkN_sound [] sk_nil 2 506700954837 2211596243016000 103 NB (by decide +kernel) rfl (by decide))

private theorem near806 : Good 2 516734637111 2254960875232000 105 NB :=
  (chkN_sound [] sk_nil 2 516734637111 2254960875232000 105 NB (by decide +kernel) rfl (by decide))

private theorem near807 : Good 2 687307235769 2992159622904000 139 NB :=
  (chkN_sound [] sk_nil 2 687307235769 2992159622904000 139 NB (by decide +kernel) rfl (by decide))

private theorem near808 : Good 2 747509329413 3252347416200000 151 NB :=
  (chkN_sound [] sk_nil 2 747509329413 3252347416200000 151 NB (by decide +kernel) rfl (by decide))

private theorem near809 : Good 2 757543011687 3295712048416000 153 NB :=
  (chkN_sound [] sk_nil 2 757543011687 3295712048416000 153 NB (by decide +kernel) rfl (by decide))

private theorem near810 : Good 2 787644058509 3425805945064000 159 NB :=
  (chkN_sound [] sk_nil 2 787644058509 3425805945064000 159 NB (by decide +kernel) rfl (by decide))

private theorem near811 : Good 2 817745105331 3555899841712000 165 NB :=
  (chkN_sound [] sk_nil 2 817745105331 3555899841712000 165 NB (by decide +kernel) rfl (by decide))

private theorem near812 : Good 2 867913516701 3772723002792000 175 NB :=
  (chkN_sound [] sk_nil 2 867913516701 3772723002792000 175 NB (by decide +kernel) rfl (by decide))

private theorem near813 : Good 2 958216657167 4163004692736000 193 NB :=
  (chkN_sound [] sk_nil 2 958216657167 4163004692736000 193 NB (by decide +kernel) rfl (by decide))

private theorem near814 : Good 2 968250339441 4206369324952000 195 NB :=
  (chkN_sound [] sk_nil 2 968250339441 4206369324952000 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near815 : Good 3 5016841137 21682316108000 39 NB :=
  (good_split (chkN_sound [(2, 506700954837, 2211596243016000, 103), (2, 516734637111, 2254960875232000, 105), (2, 687307235769, 2992159622904000, 139), (2, 747509329413, 3252347416200000, 151), (2, 757543011687, 3295712048416000, 153), (2, 787644058509, 3425805945064000, 159), (2, 817745105331, 3555899841712000, 165), (2, 867913516701, 3772723002792000, 175), (2, 958216657167, 4163004692736000, 193), (2, 968250339441, 4206369324952000, 195)] (sk_cons near805 (sk_cons near806 (sk_cons near807 (sk_cons near808 (sk_cons near809 (sk_cons near810 (sk_cons near811 (sk_cons near812 (sk_cons near813 (sk_cons near814 sk_nil)))))))))) 3 5016841137 21682316108000 39 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5016841137 21682316108000 195 NB (by decide +kernel) rfl (by decide)))

private theorem near816 : Good 2 388737392967 1698067703616000 63 NB :=
  (chkN_sound [] sk_nil 2 388737392967 1698067703616000 63 NB (by decide +kernel) rfl (by decide))

private theorem near817 : Good 2 426973857849 1862396836224000 69 NB :=
  (chkN_sound [] sk_nil 2 426973857849 1862396836224000 69 NB (by decide +kernel) rfl (by decide))

private theorem near818 : Good 2 809338506669 3505688162304000 129 NB :=
  (chkN_sound [] sk_nil 2 809338506669 3505688162304000 129 NB (by decide +kernel) rfl (by decide))

private theorem near819 : Good 2 1000520831079 4327333825344000 159 NB :=
  (chkN_sound [] sk_nil 2 1000520831079 4327333825344000 159 NB (by decide +kernel) rfl (by decide))

private theorem near820 : Good 3 6372744147 27388188768000 49 NB :=
  (chkN_sound [(2, 388737392967, 1698067703616000, 63), (2, 426973857849, 1862396836224000, 69), (2, 809338506669, 3505688162304000, 129), (2, 1000520831079, 4327333825344000, 159)] (sk_cons near816 (sk_cons near817 (sk_cons near818 (sk_cons near819 sk_nil)))) 3 6372744147 27388188768000 49 NB (by decide +kernel) rfl (by decide))

private theorem near821 : Good 3 7999827759 34235235960000 61 NB :=
  (chkN_sound [] sk_nil 3 7999827759 34235235960000 61 NB (by decide +kernel) rfl (by decide))

private theorem near822 : Good 3 8271008361 35376410492000 63 NB :=
  (chkN_sound [] sk_nil 3 8271008361 35376410492000 63 NB (by decide +kernel) rfl (by decide))

private theorem near823 : Good 3 504531510021 2158531627278000 63 NB :=
  (chkN_sound [] sk_nil 3 504531510021 2158531627278000 63 NB (by decide +kernel) rfl (by decide))

private theorem near824 : Good 3 9084550167 38799934088000 69 NB :=
  (chkN_sound [] sk_nil 3 9084550167 38799934088000 69 NB (by decide +kernel) rfl (by decide))

private theorem near825 : Good 3 683510707341 2917412691058000 73 NB :=
  (chkN_sound [] sk_nil 3 683510707341 2917412691058000 73 NB (by decide +kernel) rfl (by decide))

private theorem near826 : Good 3 9898091973 42223457684000 75 NB :=
  (chkN_sound [] sk_nil 3 9898091973 42223457684000 75 NB (by decide +kernel) rfl (by decide))

private theorem near827 : Good 3 722560714029 3082882998198000 75 NB :=
  (chkN_sound [] sk_nil 3 722560714029 3082882998198000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near828 : Good 4 135590301 570587266000 17 NB :=
  (good_split (chkN_sound [(3, 3932118729, 17117617980000, 31), (3, 4203299331, 18258792512000, 33), (3, 5016841137, 21682316108000, 39), (3, 6372744147, 27388188768000, 49), (3, 7999827759, 34235235960000, 61), (3, 8271008361, 35376410492000, 63), (3, 504531510021, 2158531627278000, 63), (3, 9084550167, 38799934088000, 69), (3, 683510707341, 2917412691058000, 73), (3, 9898091973, 42223457684000, 75), (3, 722560714029, 3082882998198000, 75)] (sk_cons near783 (sk_cons near804 (sk_cons near815 (sk_cons near820 (sk_cons near821 (sk_cons near822 (sk_cons near823 (sk_cons near824 (sk_cons near825 (sk_cons near826 (sk_cons near827 sk_nil))))))))))) 4 135590301 570587266000 17 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 135590301 570587266000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near829 : Good 4 16406426421 69041484336400 17 NB :=
  (chkN_sound [] sk_nil 4 16406426421 69041484336400 17 NB (by decide +kernel) rfl (by decide))

private theorem near830 : Good 4 180470690631 759456363129600 17 NB :=
  (chkN_sound [] sk_nil 4 180470690631 759456363129600 17 NB (by decide +kernel) rfl (by decide))

private theorem near831 : Good 2 61770601431 269679046394784 105 NB :=
  (chkN_sound [] sk_nil 2 61770601431 269679046394784 105 NB (by decide +kernel) rfl (by decide))

private theorem near832 : Good 2 90556901127 394146298576992 153 NB :=
  (chkN_sound [] sk_nil 2 90556901127 394146298576992 153 NB (by decide +kernel) rfl (by decide))

private theorem near833 : Good 2 94155188589 409704705099768 159 NB :=
  (chkN_sound [] sk_nil 2 94155188589 409704705099768 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near834 : Good 3 599714577 2593067753796 31 NB :=
  (good_split (chkN_sound [(2, 61770601431, 269679046394784, 105), (2, 90556901127, 394146298576992, 153), (2, 94155188589, 409704705099768, 159)] (sk_cons near831 (sk_cons near832 (sk_cons near833 sk_nil))) 3 599714577 2593067753796 31 171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 599714577 2593067753796 171 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near835 : Good 2 1481102469 6478203710976 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 1481102469 6478203710976 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1481102469 6478203710976 1789 3509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1481102469 6478203710976 3509 5229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1481102469 6478203710976 5229 6949 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1481102469 6478203710976 6949 8669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1481102469 6478203710976 8669 10389 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1481102469 6478203710976 10389 12109 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1481102469 6478203710976 12109 13829 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1481102469 6478203710976 13829 15549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1481102469 6478203710976 15549 17269 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1481102469 6478203710976 17269 NB (by decide +kernel) rfl (by decide))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near836 : Good 2 111436381287 487103758444416 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 111436381287 487103758444416 73 1673 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 111436381287 487103758444416 1673 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near837 : Good 2 1613738511 7049809920768 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 1613738511 7049809920768 75 1375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1613738511 7049809920768 1375 NB (by decide +kernel) rfl (by decide)))

private theorem near838 : Good 2 1746374553 7621416130560 81 NB :=
  (chkN_sound [] sk_nil 2 1746374553 7621416130560 81 NB (by decide +kernel) rfl (by decide))

private theorem near839 : Good 2 152288282223 664301683479936 85 NB :=
  (chkN_sound [] sk_nil 2 152288282223 664301683479936 85 NB (by decide +kernel) rfl (by decide))

private theorem near840 : Good 2 2276918721 9907840969728 105 NB :=
  (chkN_sound [] sk_nil 2 2276918721 9907840969728 105 NB (by decide +kernel) rfl (by decide))

private theorem near841 : Good 2 282271603383 1227333800125056 115 NB :=
  (chkN_sound [] sk_nil 2 282271603383 1227333800125056 115 NB (by decide +kernel) rfl (by decide))

private theorem near842 : Good 2 2807462889 12194265808896 129 NB :=
  (chkN_sound [] sk_nil 2 2807462889 12194265808896 129 NB (by decide +kernel) rfl (by decide))

private theorem near843 : Good 2 379361186127 1647464364322176 133 NB :=
  (chkN_sound [] sk_nil 2 379361186127 1647464364322176 133 NB (by decide +kernel) rfl (by decide))

private theorem near844 : Good 2 3338007057 14480690648064 153 NB :=
  (chkN_sound [] sk_nil 2 3338007057 14480690648064 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near845 : Good 3 22106007 95267701632 33 NB :=
  (good_split (chkN_sound [(2, 1481102469, 6478203710976, 69), (2, 111436381287, 487103758444416, 73), (2, 1613738511, 7049809920768, 75), (2, 1746374553, 7621416130560, 81), (2, 152288282223, 664301683479936, 85), (2, 2276918721, 9907840969728, 105), (2, 282271603383, 1227333800125056, 115), (2, 2807462889, 12194265808896, 129), (2, 379361186127, 1647464364322176, 133), (2, 3338007057, 14480690648064, 153)] (sk_cons near835 (sk_cons near836 (sk_cons near837 (sk_cons near838 (sk_cons near839 (sk_cons near840 (sk_cons near841 (sk_cons near842 (sk_cons near843 (sk_cons near844 sk_nil)))))))))) 3 22106007 95267701632 33 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22106007 95267701632 153 NB (by decide +kernel) rfl (by decide)))

private theorem near846 : Good 2 2697971836329 11730883708157952 129 NB :=
  (chkN_sound [] sk_nil 2 2697971836329 11730883708157952 129 NB (by decide +kernel) rfl (by decide))

private theorem near847 : Good 2 3207824781777 13930424403437568 153 NB :=
  (chkN_sound [] sk_nil 2 3207824781777 13930424403437568 153 NB (by decide +kernel) rfl (by decide))

private theorem near848 : Good 2 3335288018139 14480309577257472 159 NB :=
  (chkN_sound [] sk_nil 2 3335288018139 14480309577257472 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near849 : Good 3 21243872727 91647528969984 33 NB :=
  (good_split (chkN_sound [(2, 2697971836329, 11730883708157952, 129), (2, 3207824781777, 13930424403437568, 153), (2, 3335288018139, 14480309577257472, 159)] (sk_cons near846 (sk_cons near847 (sk_cons near848 sk_nil))) 3 21243872727 91647528969984 33 177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 21243872727 91647528969984 177 NB (by decide +kernel) rfl (by decide)))

private theorem near850 : Good 2 91844754309 400594731131208 61 NB :=
  (chkN_sound [] sk_nil 2 91844754309 400594731131208 61 NB (by decide +kernel) rfl (by decide))

private theorem near851 : Good 2 7935508141407 34540972411460160 69 NB :=
  (chkN_sound [] sk_nil 2 7935508141407 34540972411460160 69 NB (by decide +kernel) rfl (by decide))

private theorem near852 : Good 2 133004713149 578435713152744 73 NB :=
  (chkN_sound [] sk_nil 2 133004713149 578435713152744 73 NB (by decide +kernel) rfl (by decide))

private theorem near853 : Good 2 2084382531 9050431655040 81 NB :=
  (chkN_sound [] sk_nil 2 2084382531 9050431655040 81 NB (by decide +kernel) rfl (by decide))

private theorem near854 : Good 2 13008631375971 56492794390759680 81 NB :=
  (chkN_sound [] sk_nil 2 13008631375971 56492794390759680 81 NB (by decide +kernel) rfl (by decide))

private theorem near855 : Good 2 181763433621 788858249132424 85 NB :=
  (chkN_sound [] sk_nil 2 181763433621 788858249132424 85 NB (by decide +kernel) rfl (by decide))

private theorem near856 : Good 2 208992329469 906287599856568 91 NB :=
  (chkN_sound [] sk_nil 2 208992329469 906287599856568 91 NB (by decide +kernel) rfl (by decide))

private theorem near857 : Good 2 269149192389 1165582466773464 103 NB :=
  (chkN_sound [] sk_nil 2 269149192389 1165582466773464 103 NB (by decide +kernel) rfl (by decide))

private theorem near858 : Good 2 2717612667 11765561151552 105 NB :=
  (chkN_sound [] sk_nil 2 2717612667 11765561151552 105 NB (by decide +kernel) rfl (by decide))

private theorem near859 : Good 2 28831152784203 124832603817966720 105 NB :=
  (chkN_sound [] sk_nil 2 28831152784203 124832603817966720 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near860 : Good 3 26384589 113130395688 39 NB :=
  (good_split (chkN_sound [(2, 91844754309, 400594731131208, 61), (2, 7935508141407, 34540972411460160, 69), (2, 133004713149, 578435713152744, 73), (2, 2084382531, 9050431655040, 81), (2, 13008631375971, 56492794390759680, 81), (2, 181763433621, 788858249132424, 85), (2, 208992329469, 906287599856568, 91), (2, 269149192389, 1165582466773464, 103), (2, 2717612667, 11765561151552, 105), (2, 28831152784203, 124832603817966720, 105)] (sk_cons near850 (sk_cons near851 (sk_cons near852 (sk_cons near853 (sk_cons near854 (sk_cons near855 (sk_cons near856 (sk_cons near857 (sk_cons near858 (sk_cons near859 sk_nil)))))))))) 3 26384589 113130395688 39 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 26384589 113130395688 105 NB (by decide +kernel) rfl (by decide)))

private theorem near861 : Good 3 36120502341 154988642092560 39 NB :=
  (chkN_sound [] sk_nil 3 36120502341 154988642092560 39 NB (by decide +kernel) rfl (by decide))

private theorem near862 : Good 2 6042727643337 26227492993741524 73 NB :=
  (chkN_sound [] sk_nil 2 6042727643337 26227492993741524 73 NB (by decide +kernel) rfl (by decide))

private theorem near863 : Good 2 87506272161 379588202921352 75 NB :=
  (chkN_sound [] sk_nil 2 87506272161 379588202921352 75 NB (by decide +kernel) rfl (by decide))

private theorem near864 : Good 2 94698568503 410365624779840 81 NB :=
  (chkN_sound [] sk_nil 2 94698568503 410365624779840 81 NB (by decide +kernel) rfl (by decide))

private theorem near865 : Good 2 8257954916673 35768493769872804 85 NB :=
  (chkN_sound [] sk_nil 2 8257954916673 35768493769872804 85 NB (by decide +kernel) rfl (by decide))

private theorem near866 : Good 2 12228102497457 52849962901333644 103 NB :=
  (chkN_sound [] sk_nil 2 12228102497457 52849962901333644 103 NB (by decide +kernel) rfl (by decide))

private theorem near867 : Good 2 123467753871 533475312213792 105 NB :=
  (chkN_sound [] sk_nil 2 123467753871 533475312213792 105 NB (by decide +kernel) rfl (by decide))

private theorem near868 : Good 2 15306405331833 66084254300483484 115 NB :=
  (chkN_sound [] sk_nil 2 15306405331833 66084254300483484 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near869 : Good 3 1198716057 5129570309748 43 NB :=
  (good_split (chkN_sound [(2, 6042727643337, 26227492993741524, 73), (2, 87506272161, 379588202921352, 75), (2, 94698568503, 410365624779840, 81), (2, 8257954916673, 35768493769872804, 85), (2, 12228102497457, 52849962901333644, 103), (2, 123467753871, 533475312213792, 105), (2, 15306405331833, 66084254300483484, 115)] (sk_cons near862 (sk_cons near863 (sk_cons near864 (sk_cons near865 (sk_cons near866 (sk_cons near867 (sk_cons near868 sk_nil))))))) 3 1198716057 5129570309748 43 121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1198716057 5129570309748 121 NB (by decide +kernel) rfl (by decide)))

private theorem near870 : Good 3 1575231273 6719350080732 49 NB :=
  (chkN_sound [] sk_nil 3 1575231273 6719350080732 49 NB (by decide +kernel) rfl (by decide))

private theorem near871 : Good 3 43498917 184581171912 63 NB :=
  (chkN_sound [] sk_nil 3 43498917 184581171912 63 NB (by decide +kernel) rfl (by decide))

private theorem near872 : Good 3 47777499 202443865968 69 NB :=
  (chkN_sound [] sk_nil 3 47777499 202443865968 69 NB (by decide +kernel) rfl (by decide))

private theorem near873 : Good 3 277406855649 1174233964927920 75 NB :=
  (chkN_sound [] sk_nil 3 277406855649 1174233964927920 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near874 : Good 4 713097 2977115676 17 NB :=
  (good_split (chkN_sound [(3, 599714577, 2593067753796, 31), (3, 22106007, 95267701632, 33), (3, 21243872727, 91647528969984, 33), (3, 26384589, 113130395688, 39), (3, 36120502341, 154988642092560, 39), (3, 1198716057, 5129570309748, 43), (3, 1575231273, 6719350080732, 49), (3, 43498917, 184581171912, 63), (3, 47777499, 202443865968, 69), (3, 277406855649, 1174233964927920, 75)] (sk_cons near834 (sk_cons near845 (sk_cons near849 (sk_cons near860 (sk_cons near861 (sk_cons near869 (sk_cons near870 (sk_cons near871 (sk_cons near872 (sk_cons near873 sk_nil)))))))))) 4 713097 2977115676 17 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 713097 2977115676 75 NB (by decide +kernel) rfl (by decide)))

private theorem near875 : Good 2 403898853897 1766644259063808 153 NB :=
  (chkN_sound [] sk_nil 2 403898853897 1766644259063808 153 NB (by decide +kernel) rfl (by decide))

private theorem near876 : Good 2 419947814979 1836380216658432 159 NB :=
  (chkN_sound [] sk_nil 2 419947814979 1836380216658432 159 NB (by decide +kernel) rfl (by decide))

private theorem near877 : Good 2 516241581471 2254795962226176 195 NB :=
  (chkN_sound [] sk_nil 2 516241581471 2254795962226176 195 NB (by decide +kernel) rfl (by decide))

private theorem near878 : Good 2 532290542553 2324531919820800 201 NB :=
  (chkN_sound [] sk_nil 2 532290542553 2324531919820800 201 NB (by decide +kernel) rfl (by decide))

private theorem near879 : Good 2 564388464717 2464003835010048 213 NB :=
  (chkN_sound [] sk_nil 2 564388464717 2464003835010048 213 NB (by decide +kernel) rfl (by decide))

private theorem near880 : Good 2 612535347963 2673211707793920 231 NB :=
  (chkN_sound [] sk_nil 2 612535347963 2673211707793920 231 NB (by decide +kernel) rfl (by decide))

private theorem near881 : Good 2 724878075537 3161363410956288 273 NB :=
  (chkN_sound [] sk_nil 2 724878075537 3161363410956288 273 NB (by decide +kernel) rfl (by decide))

private theorem near882 : Good 2 740927036619 3231099368550912 279 NB :=
  (chkN_sound [] sk_nil 2 740927036619 3231099368550912 279 NB (by decide +kernel) rfl (by decide))

private theorem near883 : Good 2 756975997701 3300835326145536 285 NB :=
  (chkN_sound [] sk_nil 2 756975997701 3300835326145536 285 NB (by decide +kernel) rfl (by decide))

private theorem near884 : Good 2 837220803111 3649515114118656 315 NB :=
  (chkN_sound [] sk_nil 2 837220803111 3649515114118656 315 NB (by decide +kernel) rfl (by decide))

private theorem near885 : Good 2 1061906258259 4625818520443392 399 NB :=
  (chkN_sound [] sk_nil 2 1061906258259 4625818520443392 399 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near886 : Good 3 2674826847 11622659599104 33 NB :=
  (good_split (chkN_sound [(2, 403898853897, 1766644259063808, 153), (2, 419947814979, 1836380216658432, 159), (2, 516241581471, 2254795962226176, 195), (2, 532290542553, 2324531919820800, 201), (2, 564388464717, 2464003835010048, 213), (2, 612535347963, 2673211707793920, 231), (2, 724878075537, 3161363410956288, 273), (2, 740927036619, 3231099368550912, 279), (2, 756975997701, 3300835326145536, 285), (2, 837220803111, 3649515114118656, 315)] (sk_cons near875 (sk_cons near876 (sk_cons near877 (sk_cons near878 (sk_cons near879 (sk_cons near880 (sk_cons near881 (sk_cons near882 (sk_cons near883 (sk_cons near884 sk_nil)))))))))) 3 2674826847 11622659599104 33 315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1061906258259, 4625818520443392, 399)] (sk_cons near885 sk_nil) 3 2674826847 11622659599104 315 411 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2674826847 11622659599104 411 NB (by decide +kernel) rfl (by decide))))

private theorem near887 : Good 2 328831132707 1435398460489344 105 NB :=
  (chkN_sound [] sk_nil 2 328831132707 1435398460489344 105 NB (by decide +kernel) rfl (by decide))

private theorem near888 : Good 2 520383248847 2263512956925504 165 NB :=
  (chkN_sound [] sk_nil 2 520383248847 2263512956925504 165 NB (by decide +kernel) rfl (by decide))

private theorem near889 : Good 2 616159306917 2677570205143584 195 NB :=
  (chkN_sound [] sk_nil 2 616159306917 2677570205143584 195 NB (by decide +kernel) rfl (by decide))

private theorem near890 : Good 2 635314518531 2760381654787200 201 NB :=
  (chkN_sound [] sk_nil 2 635314518531 2760381654787200 201 NB (by decide +kernel) rfl (by decide))

private theorem near891 : Good 2 731090576601 3174438903005280 231 NB :=
  (chkN_sound [] sk_nil 2 731090576601 3174438903005280 231 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near892 : Good 3 3192535269 13801908273936 39 NB :=
  (good_split (chkN_sound [(2, 328831132707, 1435398460489344, 105), (2, 520383248847, 2263512956925504, 165), (2, 616159306917, 2677570205143584, 195), (2, 635314518531, 2760381654787200, 201), (2, 731090576601, 3174438903005280, 231)] (sk_cons near887 (sk_cons near888 (sk_cons near889 (sk_cons near890 (sk_cons near891 sk_nil))))) 3 3192535269 13801908273936 39 243 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3192535269 13801908273936 243 NB (by decide +kernel) rfl (by decide)))

private theorem near893 : Good 3 5781077379 24698151648096 69 NB :=
  (chkN_sound [] sk_nil 3 5781077379 24698151648096 69 NB (by decide +kernel) rfl (by decide))

private theorem near894 : Good 3 6298785801 26877400322928 75 NB :=
  (chkN_sound [] sk_nil 3 6298785801 26877400322928 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near895 : Good 4 86284737 363208112472 17 NB :=
  (good_split (chkN_sound [(3, 2674826847, 11622659599104, 33), (3, 3192535269, 13801908273936, 39), (3, 5781077379, 24698151648096, 69), (3, 6298785801, 26877400322928, 75)] (sk_cons near886 (sk_cons near892 (sk_cons near893 (sk_cons near894 sk_nil)))) 4 86284737 363208112472 17 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 86284737 363208112472 99 NB (by decide +kernel) rfl (by decide)))

private theorem near896 : Good 3 29423095317 127857194565280 33 NB :=
  (chkN_sound [] sk_nil 3 29423095317 127857194565280 33 NB (by decide +kernel) rfl (by decide))

private theorem near897 : Good 2 5302801081809 23078223619033040 153 NB :=
  (chkN_sound [] sk_nil 2 5302801081809 23078223619033040 153 NB (by decide +kernel) rfl (by decide))

private theorem near898 : Good 2 5513508409563 23989206130310660 159 NB :=
  (chkN_sound [] sk_nil 2 5513508409563 23989206130310660 159 NB (by decide +kernel) rfl (by decide))

private theorem near899 : Good 2 5724215737317 24900188641588280 165 NB :=
  (chkN_sound [] sk_nil 2 5724215737317 24900188641588280 165 NB (by decide +kernel) rfl (by decide))

private theorem near900 : Good 2 6075394616907 26418492827050980 175 NB :=
  (chkN_sound [] sk_nil 2 6075394616907 26418492827050980 175 NB (by decide +kernel) rfl (by decide))

private theorem near901 : Good 2 6707516600169 29151440360883840 193 NB :=
  (chkN_sound [] sk_nil 2 6707516600169 29151440360883840 193 NB (by decide +kernel) rfl (by decide))

private theorem near902 : Good 2 6777752376087 29455101197976380 195 NB :=
  (chkN_sound [] sk_nil 2 6777752376087 29455101197976380 195 NB (by decide +kernel) rfl (by decide))

private theorem near903 : Good 2 6988459703841 30366083709254000 201 NB :=
  (chkN_sound [] sk_nil 2 6988459703841 30366083709254000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near904 : Good 3 35117887959 151830418546270 39 NB :=
  (good_split (chkN_sound [(2, 5302801081809, 23078223619033040, 153), (2, 5513508409563, 23989206130310660, 159), (2, 5724215737317, 24900188641588280, 165), (2, 6075394616907, 26418492827050980, 175), (2, 6707516600169, 29151440360883840, 193), (2, 6777752376087, 29455101197976380, 195), (2, 6988459703841, 30366083709254000, 201)] (sk_cons near897 (sk_cons near898 (sk_cons near899 (sk_cons near900 (sk_cons near901 (sk_cons near902 (sk_cons near903 sk_nil))))))) 3 35117887959 151830418546270 39 227 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 35117887959 151830418546270 227 NB (by decide +kernel) rfl (by decide)))

private theorem near905 : Good 2 4594748529987 19945722352183680 105 NB :=
  (chkN_sound [] sk_nil 2 4594748529987 19945722352183680 105 NB (by decide +kernel) rfl (by decide))

private theorem near906 : Good 2 6735990563379 29151440360883840 153 NB :=
  (chkN_sound [] sk_nil 2 6735990563379 29151440360883840 153 NB (by decide +kernel) rfl (by decide))

private theorem near907 : Good 2 7003645817553 30302155111971360 159 NB :=
  (chkN_sound [] sk_nil 2 7003645817553 30302155111971360 159 NB (by decide +kernel) rfl (by decide))

private theorem near908 : Good 2 7271301071727 31452869863058880 165 NB :=
  (chkN_sound [] sk_nil 2 7271301071727 31452869863058880 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near909 : Good 3 44609209029 191785791847920 49 NB :=
  (good_split (chkN_sound [(2, 4594748529987, 19945722352183680, 105), (2, 6735990563379, 29151440360883840, 153), (2, 7003645817553, 30302155111971360, 159), (2, 7271301071727, 31452869863058880, 165)] (sk_cons near905 (sk_cons near906 (sk_cons near907 (sk_cons near908 sk_nil)))) 3 44609209029 191785791847920 49 167 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 44609209029 191785791847920 167 NB (by decide +kernel) rfl (by decide)))

private theorem near910 : Good 3 55998794313 239732239809900 61 NB :=
  (chkN_sound [] sk_nil 3 55998794313 239732239809900 61 NB (by decide +kernel) rfl (by decide))

private theorem near911 : Good 3 57897058527 247723314470230 63 NB :=
  (chkN_sound [] sk_nil 3 57897058527 247723314470230 63 NB (by decide +kernel) rfl (by decide))

private theorem near912 : Good 3 95862342807 407544807676830 103 NB :=
  (chkN_sound [] sk_nil 3 95862342807 407544807676830 103 NB (by decide +kernel) rfl (by decide))

private theorem near913 : Good 4 949132107 3995537330165 17 NB :=
  (chkN_sound [(3, 29423095317, 127857194565280, 33), (3, 35117887959, 151830418546270, 39), (3, 44609209029, 191785791847920, 49), (3, 55998794313, 239732239809900, 61), (3, 57897058527, 247723314470230, 63), (3, 95862342807, 407544807676830, 103)] (sk_cons near896 (sk_cons near904 (sk_cons near909 (sk_cons near910 (sk_cons near911 (sk_cons near912 sk_nil)))))) 4 949132107 3995537330165 17 NB (by decide +kernel) rfl (by decide))

private theorem near914 : Good 4 114844984947 483462994065641 17 NB :=
  (chkN_sound [] sk_nil 4 114844984947 483462994065641 17 NB (by decide +kernel) rfl (by decide))

private theorem near915 : Good 4 1263294834417 5318093182815024 17 NB :=
  (chkN_sound [] sk_nil 4 1263294834417 5318093182815024 17 NB (by decide +kernel) rfl (by decide))

private theorem near916 : Good 4 6643924749 27970187779320 17 NB :=
  (chkN_sound [] sk_nil 4 6643924749 27970187779320 17 NB (by decide +kernel) rfl (by decide))

private theorem near917 : Good 4 803914894629 3384413562170328 17 NB :=
  (chkN_sound [] sk_nil 4 803914894629 3384413562170328 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near918 : Good 2 79073187039 345460821240576 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 79073187039 345460821240576 75 1399 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 79073187039 345460821240576 1399 NB (by decide +kernel) rfl (by decide)))

private theorem near919 : Good 2 85572353097 373471158097920 81 NB :=
  (chkN_sound [] sk_nil 2 85572353097 373471158097920 81 NB (by decide +kernel) rfl (by decide))

private theorem near920 : Good 2 163562345793 709595200386048 153 NB :=
  (chkN_sound [] sk_nil 2 163562345793 709595200386048 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near921 : Good 3 1083194343 4668389476224 33 NB :=
  (good_split (chkN_sound [(2, 79073187039, 345460821240576, 75), (2, 85572353097, 373471158097920, 81), (2, 163562345793, 709595200386048, 153)] (sk_cons near918 (sk_cons near919 (sk_cons near920 sk_nil))) 3 1083194343 4668389476224 33 161 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1083194343 4668389476224 161 NB (by decide +kernel) rfl (by decide)))

private theorem near922 : Good 2 102134744019 443497000241280 81 NB :=
  (chkN_sound [] sk_nil 2 102134744019 443497000241280 81 NB (by decide +kernel) rfl (by decide))

private theorem near923 : Good 2 8906408247429 38656307283530568 85 NB :=
  (chkN_sound [] sk_nil 2 8906408247429 38656307283530568 85 NB (by decide +kernel) rfl (by decide))

private theorem near924 : Good 2 10240624143981 44410680861661176 91 NB :=
  (chkN_sound [] sk_nil 2 10240624143981 44410680861661176 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near925 : Good 3 1292844861 5543712503016 39 NB :=
  (good_split (chkN_sound [(2, 102134744019, 443497000241280, 81), (2, 8906408247429, 38656307283530568, 85), (2, 10240624143981, 44410680861661176, 91)] (sk_cons near922 (sk_cons near923 (sk_cons near924 sk_nil))) 3 1292844861 5543712503016 39 101 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1292844861 5543712503016 101 NB (by decide +kernel) rfl (by decide)))

private theorem near926 : Good 3 58737086793 251363595860436 43 NB :=
  (chkN_sound [] sk_nil 3 58737086793 251363595860436 43 NB (by decide +kernel) rfl (by decide))

private theorem near927 : Good 3 2341097451 9920327636976 69 NB :=
  (chkN_sound [] sk_nil 3 2341097451 9920327636976 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near928 : Good 4 34941753 145887171132 17 NB :=
  (good_split (chkN_sound [(3, 1083194343, 4668389476224, 33), (3, 1292844861, 5543712503016, 39), (3, 58737086793, 251363595860436, 43), (3, 2341097451, 9920327636976, 69)] (sk_cons near921 (sk_cons near925 (sk_cons near926 (sk_cons near927 sk_nil)))) 4 34941753 145887171132 17 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 34941753 145887171132 69 NB (by decide +kernel) rfl (by decide)))

private theorem near929 : Good 4 4227952113 17798234878104 17 NB :=
  (chkN_sound [] sk_nil 4 4227952113 17798234878104 17 NB (by decide +kernel) rfl (by decide))

private theorem near930 : Good 4 46507473243 195792740923405 17 NB :=
  (chkN_sound [] sk_nil 4 46507473243 195792740923405 17 NB (by decide +kernel) rfl (by decide))

private theorem near931 : Good 2 553512309273 2418228265574400 75 NB :=
  (chkN_sound [] sk_nil 2 553512309273 2418228265574400 75 NB (by decide +kernel) rfl (by decide))

private theorem near932 : Good 2 599006471679 2614300827648000 81 NB :=
  (chkN_sound [] sk_nil 2 599006471679 2614300827648000 81 NB (by decide +kernel) rfl (by decide))

private theorem near933 : Good 3 7582360401 32678760345600 33 NB :=
  (chkN_sound [(2, 553512309273, 2418228265574400, 75), (2, 599006471679, 2614300827648000, 81)] (sk_cons near931 (sk_cons near932 sk_nil)) 3 7582360401 32678760345600 33 NB (by decide +kernel) rfl (by decide))

private theorem near934 : Good 2 932141144781 4035826902681600 105 NB :=
  (chkN_sound [] sk_nil 2 932141144781 4035826902681600 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near935 : Good 3 9049914027 38806027910400 39 NB :=
  (good_split (chkN_sound [(2, 932141144781, 4035826902681600, 105)] (sk_cons near934 sk_nil) 3 9049914027 38806027910400 39 143 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9049914027 38806027910400 143 NB (by decide +kernel) rfl (by decide)))

private theorem near936 : Good 4 244592271 1021211260800 17 NB :=
  (chkN_sound [(3, 7582360401, 32678760345600, 33), (3, 9049914027, 38806027910400, 39)] (sk_cons near933 (sk_cons near935 sk_nil)) 4 244592271 1021211260800 17 NB (by decide +kernel) rfl (by decide))

private theorem near937 : Good 4 29595664791 124587773817600 17 NB :=
  (chkN_sound [] sk_nil 4 29595664791 124587773817600 17 NB (by decide +kernel) rfl (by decide))

private theorem near938 : Good 4 325552312701 1370550612932000 17 NB :=
  (chkN_sound [] sk_nil 4 325552312701 1370550612932000 17 NB (by decide +kernel) rfl (by decide))

private theorem near939 : Good 4 83895148953 350275523038332 17 NB :=
  (chkN_sound [] sk_nil 4 83895148953 350275523038332 17 NB (by decide +kernel) rfl (by decide))

private theorem near940 : Good 4 4110862298697 17163500637381276 17 NB :=
  (chkN_sound [] sk_nil 4 4110862298697 17163500637381276 17 NB (by decide +kernel) rfl (by decide))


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
    (hnd : ¬ p ∣ m) (hm : 0 < m) (hk : 7 ≤ p ^ k) (hb : 168399 ∣ m * p ^ k)
    (hs : ∑ d ∈ m.divisors, d ≤ 4 * m) (hc : Cov (m * p ^ k))
    (hr : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % p = c) :
    Cov (m * p ^ (k + 1)) := by
  refine cov_lift hp hnd hm 13 hc hr ?_ ?_
  · intro t ht hu
    obtain ⟨T,hT,hs⟩ := base_facts t ht (by omega)
    exact ⟨T, hT.trans (prop_mono (hb.trans ⟨p, by rw [pow_succ, mul_assoc]⟩) (by positivity)), hs⟩
  · have h3 := three_le_prop ((by decide : 3 ∣ 168399).trans hb) (by positivity)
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

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (2187 * (7 * 11 ^ b)) := by
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
  rw [← mul_assoc]
  exact cov11 j

private lemma base_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 168399 ∣ 2187 * (7 ^ a * 11 ^ b) := by
  exact Nat.mul_dvd_mul_left 2187 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 11 hb))

private lemma cov7 {b : ℕ} (hb : 1 ≤ b) : ∀ k, Cov (2187 * 11 ^ b * 7 ^ (k + 1))
  | 0 => by simpa [mul_assoc, mul_left_comm, mul_comm] using covM0 hb
  | k + 1 => by
    have hn : ¬ 7 ∣ 2187 * 11 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 2187) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (by decide) (by decide) (by decide) hn (by positivity)
      (pow_ge_self (by decide) (Nat.succ_pos k)) ?_ ?_ (cov7 hb k) ?_
    · rw [show 2187 * 11 ^ b * 7 ^ (k + 1) = 2187 * (7 ^ (k + 1) * 11 ^ b) by ring]
      exact base_dvd (Nat.succ_pos k) hb
    · exact sig_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 11) (by decide) 7 b
    · exact residues7 (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 2187) _)

private lemma cov3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ k, Cov (7 ^ a * 11 ^ b * 3 ^ (7 + k))
  | 0 => by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a-1, by omega⟩
    rw [show 7 ^ (j+1) * 11 ^ b * 3 ^ (7+0) = 2187 * 11 ^ b * 7 ^ (j+1) by ring]
    exact cov7 hb j
  | k + 1 => by
    have hn : ¬ 3 ∣ 7 ^ a * 11 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h with h | h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (k := 7 + k) (by decide) (by decide) (by decide) hn (by positivity) ?_ ?_
      (sig_pair (by decide) (by decide) (by decide) _ _) (cov3 ha hb k) ?_
    · exact (by decide : 7 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [show 7 ^ a * 11 ^ b * 3 ^ (7 + k) = 2187 * (7 ^ a * 11 ^ b) * 3 ^ k by ring]
      exact dvd_mul_of_dvd_left (base_dvd ha hb) _
    · exact residues3 (by positivity) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 7 ha) _)



/- A seed records both certificates for a single triple of exponents. -/
private def Seed (t a b : ℕ) : Prop :=
  let u := 3 ^ t * (7 ^ a * 11 ^ b)
  let s := sigmaPE 3 (7 + t) * sigmaPE 7 a * sigmaPE 11 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {t a b u s : ℕ} (hu : 3 ^ t * (7 ^ a * 11 ^ b) = u)
    (hs : sigmaPE 3 (7 + t) * sigmaPE 7 a * sigmaPE 11 b = s) (hinv : 4000 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed t a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl le_rfl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private def size (t a b : ℕ) := 2187 * (3 ^ t * (7 ^ a * 11 ^ b)) * 17 ^ 4

private lemma size_mono {t a b k i j : ℕ} (ht : k ≤ t) (ha : i ≤ a) (hb : j ≤ b) :
    size k i j ≤ size t a b :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ht) (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb))))

private theorem seed_0_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 2 b < NB) : Seed 0 2 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 2 11))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 539) (s := 2243520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5929) (s := 24865680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 65219) (s := 273709440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 717409) (s := 3010990800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near42 (by decide +kernel)
  · exact seed_of_checks (u := 7891499) (s := 33121085760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 86806489) (s := 364332130320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near54 (by decide +kernel)
  · exact seed_of_checks (u := 954871379) (s := 4007653620480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 10503585169) (s := 44084190012240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 115539436859) (s := 484926090321600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1270933805449) (s := 5334186993724560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near55 (by decide +kernel)

private theorem seed_0_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 3 b < NB) : Seed 0 3 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 3 10))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3773) (s := 15744000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near145 (by decide +kernel)
  · exact seed_of_checks (u := 41503) (s := 174496000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 456533) (s := 1920768000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near223 (by decide +kernel)
  · exact seed_of_checks (u := 5021863) (s := 21129760000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near342 (by decide +kernel)
  · exact seed_of_checks (u := 55240493) (s := 232428672000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 607645423) (s := 2556716704000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near366 (by decide +kernel)
  · exact seed_of_checks (u := 6684099653) (s := 28123885056000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near367 (by decide +kernel)
  · exact seed_of_checks (u := 73525096183) (s := 309362736928000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 808776058013) (s := 3402990107520000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near368 (by decide +kernel)

private theorem seed_0_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 4 b < NB) : Seed 0 4 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 4 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 26411) (s := 110247360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near431 (by decide +kernel)
  · exact seed_of_checks (u := 290521) (s := 1221908240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3195731) (s := 13450177920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near472 (by decide +kernel)
  · exact seed_of_checks (u := 35153041) (s := 147961144400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near558 (by decide +kernel)
  · exact seed_of_checks (u := 386683451) (s := 1627581775680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4253517961) (s := 17903408719760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near562 (by decide +kernel)
  · exact seed_of_checks (u := 46788697571) (s := 196937505104640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near563 (by decide +kernel)
  · exact seed_of_checks (u := 514675673281) (s := 2166312565338320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 5 b < NB) : Seed 0 5 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 5 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 184877) (s := 771770880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2033647) (s := 8553793920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 22370117) (s := 94156047360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 246071287) (s := 1035780835200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near581 (by decide +kernel)
  · exact seed_of_checks (u := 2706784157) (s := 11393653501440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 29774625727) (s := 125330252830080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near582 (by decide +kernel)
  · exact seed_of_checks (u := 327520882997) (s := 1378632845445120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3602729712967) (s := 15164961364210560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 6 b < NB) : Seed 0 6 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 6 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1294139) (s := 5402435520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near609 (by decide +kernel)
  · exact seed_of_checks (u := 14235529) (s := 59876993680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 156590819) (s := 659097133440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near628 (by decide +kernel)
  · exact seed_of_checks (u := 1722499009) (s := 7250518670800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near634 (by decide +kernel)
  · exact seed_of_checks (u := 18947489099) (s := 79756155581760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 208422380089) (s := 877318161602320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near635 (by decide +kernel)
  · exact seed_of_checks (u := 2292646180979) (s := 9650500227828480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near636 (by decide +kernel)

private theorem seed_0_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 7 b < NB) : Seed 0 7 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 7 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 9058973) (s := 37817088000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near666 (by decide +kernel)
  · exact seed_of_checks (u := 99648703) (s := 419139392000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1096135733) (s := 4613684736000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near668 (by decide +kernel)
  · exact seed_of_checks (u := 12057493063) (s := 50753683520000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near669 (by decide +kernel)
  · exact seed_of_checks (u := 132632423693) (s := 558293670144000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1458956660623) (s := 6141233523008000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near670 (by decide +kernel)

private theorem seed_0_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 8 b < NB) : Seed 0 8 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 8 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 63412811) (s := 264719655360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 697540921) (s := 2933976180240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7672950131) (s := 32295797953920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 84402451441) (s := 355275837464400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 928426965851) (s := 3908056272079680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 9 b < NB) : Seed 0 9 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 9 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 443889677) (s := 1853037626880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4882786447) (s := 20537833697920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 53710650917) (s := 226070590479360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 590817160087) (s := 2486930915075200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 10 b < NB) : Seed 0 10 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 10 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3107227739) (s := 12971263427520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near673 (by decide +kernel)
  · exact seed_of_checks (u := 34179505129) (s := 143764836321680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 375974556419) (s := 1582494138157440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near674 (by decide +kernel)
  · exact seed_of_checks (u := 4135720120609) (s := 17408516458350800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near675 (by decide +kernel)

private theorem seed_0_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 11 b < NB) : Seed 0 11 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 11 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 21750594173) (s := 90798844032000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 239256535903) (s := 1006353854688000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2631821894933) (s := 11077458971904000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 12 b < NB) : Seed 0 12 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 12 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 152254159211) (s := 635591908263360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near676 (by decide +kernel)
  · exact seed_of_checks (u := 1674795751321) (s := 7044476983252240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_13 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 13 b < NB) : Seed 0 13 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 13 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1065779114477) (s := 4449143357882880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near677 (by decide +kernel)

private theorem seed_0 {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (h : size 0 a b < NB) : Seed 0 a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 14 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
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
  · exact seed_0_12 hb h
  · exact seed_0_13 hb h

private theorem seed_2_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 1 b < NB) : Seed 2 1 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 1 11))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 693) (s := 2834304) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7623) (s := 31413536) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 83853) (s := 345785088) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 922383) (s := 3803872160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 10146213) (s := 41842829952) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 111608343) (s := 460271365664) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1227691773) (s := 5062985258496) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 13504609503) (s := 55692838079648) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 148550704533) (s := 612621219112320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1634057749863) (s := 6738833410471712) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 2 b < NB) : Seed 2 2 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 2 10))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4851) (s := 20194416) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 53361) (s := 223821444) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 586971) (s := 2463718752) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6456681) (s := 27102589140) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 71023491) (s := 298130163408) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 781258401) (s := 3279433480356) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8593842411) (s := 36073769966784) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 94532266521) (s := 396811471317492) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1039854931731) (s := 4364926186175280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 3 b < NB) : Seed 2 3 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 3 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 33957) (s := 141715200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 373527) (s := 1570676800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4108797) (s := 17289254400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 45196767) (s := 190193608000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 497164437) (s := 2092141497600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5468808807) (s := 23013568283200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 60156896877) (s := 253149262924800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 661725865647) (s := 2784641903982400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 4 b < NB) : Seed 2 4 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 4 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 237699) (s := 992360688) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2614689) (s := 10998664292) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 28761579) (s := 121068003936) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 316377369) (s := 1331830740020) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3480151059) (s := 14650220836944) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 38281661649) (s := 161152511903108) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 421098278139) (s := 1772677713630912) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4632081059529) (s := 19499454932636756) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 5 b < NB) : Seed 2 5 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 5 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1663893) (s := 6946879104) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 18302823) (s := 76994576736) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 201331053) (s := 847519250688) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2214641583) (s := 9323290664160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 24361057413) (s := 102556776212352) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 267971631543) (s := 1128125117242464) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2947687946973) (s := 12409376868573696) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 6 b < NB) : Seed 2 6 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 6 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 11647251) (s := 48628508016) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 128119761) (s := 538965963844) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1409317371) (s := 5932677977952) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 15502491081) (s := 65263510133140) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 170527401891) (s := 717902663840208) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1875801420801) (s := 7896933354617956) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 7 b < NB) : Seed 2 7 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 7 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 81530757) (s := 340399910400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 896838327) (s := 3772765673600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9865221597) (s := 41528789068800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 108517437567) (s := 456845046416000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1193691813237) (s := 5025323877235200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 8 b < NB) : Seed 2 8 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 8 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 570715299) (s := 2382799727088) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6277868289) (s := 26409363641892) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 69056551179) (s := 290701566704736) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 759622062969) (s := 3197915800396020) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 9 b < NB) : Seed 2 9 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 9 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3995007093) (s := 16679598443904) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 43945078023) (s := 184865549419936) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 483395858253) (s := 2034911010156288) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5317354440783) (s := 22385411078256160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 10 b < NB) : Seed 2 10 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 10 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 27965049651) (s := 116757189461616) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 307615546161) (s := 1294058849866244) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3383771007771) (s := 14244377114317152) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 11 b < NB) : Seed 2 11 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 11 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 195755347557) (s := 817300326585600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2153308823127) (s := 9058411952990400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 12 b < NB) : Seed 2 12 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 12 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1370287432899) (s := 5721102286453488) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_2 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 2 a b < NB) : Seed 2 a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 1))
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
  · exact seed_2_10 hb h
  · exact seed_2_11 hb h
  · exact seed_2_12 hb h

private theorem seed_3_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 2 b < NB) : Seed 3 2 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 2 10))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 14553) (s := 60583932) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 160083) (s := 671471913) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1760913) (s := 7391239704) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 19370043) (s := 81308685405) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near700 (by decide +kernel)
  · exact seed_of_checks (u := 213070473) (s := 894400588116) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2343775203) (s := 9838411517937) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near702 (by decide +kernel)
  · exact seed_of_checks (u := 25781527233) (s := 108222531745968) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 283596799563) (s := 1190447854254309) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3119564795193) (s := 13094926401846060) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 3 b < NB) : Seed 3 3 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 3 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 101871) (s := 425150400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near751 (by decide +kernel)
  · exact seed_of_checks (u := 1120581) (s := 4712083600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12326391) (s := 51868348800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near777 (by decide +kernel)
  · exact seed_of_checks (u := 135590301) (s := 570587266000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near828 (by decide +kernel)
  · exact seed_of_checks (u := 1491493311) (s := 6276495355200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 16406426421) (s := 69041484336400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near829 (by decide +kernel)
  · exact seed_of_checks (u := 180470690631) (s := 759456363129600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near830 (by decide +kernel)
  · exact seed_of_checks (u := 1985177596941) (s := 8354020029854800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 4 b < NB) : Seed 3 4 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 4 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 713097) (s := 2977115676) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near874 (by decide +kernel)
  · exact seed_of_checks (u := 7844067) (s := 32996365409) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 86284737) (s := 363208112472) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near895 (by decide +kernel)
  · exact seed_of_checks (u := 949132107) (s := 3995537330165) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near913 (by decide +kernel)
  · exact seed_of_checks (u := 10440453177) (s := 43951158724788) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 114844984947) (s := 483462994065641) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near914 (by decide +kernel)
  · exact seed_of_checks (u := 1263294834417) (s := 5318093182815024) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near915 (by decide +kernel)

private theorem seed_3_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 5 b < NB) : Seed 3 5 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 5 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4991679) (s := 20840872608) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 54908469) (s := 230986338072) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 603993159) (s := 2542586458176) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6643924749) (s := 27970187779320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near916 (by decide +kernel)
  · exact seed_of_checks (u := 73083172239) (s := 307673802311904) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 803914894629) (s := 3384413562170328) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near917 (by decide +kernel)

private theorem seed_3_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 6 b < NB) : Seed 3 6 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 6 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 34941753) (s := 145887171132) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near928 (by decide +kernel)
  · exact seed_of_checks (u := 384359283) (s := 1616916146713) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4227952113) (s := 17798234878104) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near929 (by decide +kernel)
  · exact seed_of_checks (u := 46507473243) (s := 195792740923405) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near930 (by decide +kernel)
  · exact seed_of_checks (u := 511582205673) (s := 2153732307421716) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 7 b < NB) : Seed 3 7 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 7 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 244592271) (s := 1021211260800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near936 (by decide +kernel)
  · exact seed_of_checks (u := 2690514981) (s := 11318424807200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 29595664791) (s := 124587773817600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near937 (by decide +kernel)
  · exact seed_of_checks (u := 325552312701) (s := 1370550612932000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near938 (by decide +kernel)
  · exact seed_of_checks (u := 3581075439711) (s := 15076141843190400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 8 b < NB) : Seed 3 8 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 8 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1712145897) (s := 7148479888476) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 18833604867) (s := 79228985430609) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 207169653537) (s := 872114546394072) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2278866188907) (s := 9593855716992165) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 9 b < NB) : Seed 3 9 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 9 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 11985021279) (s := 50039360282208) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 131835234069) (s := 554602909794472) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1450187574759) (s := 6104801954429376) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 10 b < NB) : Seed 3 10 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 10 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 83895148953) (s := 350275523038332) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near939 (by decide +kernel)
  · exact seed_of_checks (u := 922846638483) (s := 3882220380341513) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 11 b < NB) : Seed 3 11 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 11 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 587266042671) (s := 2451928662331200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 12 b < NB) : Seed 3 12 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 12 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4110862298697) (s := 17163500637381276) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near940 (by decide +kernel)

private theorem seed_3 {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (h : size 3 a b < NB) : Seed 3 a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_3_2 hb h
  · exact seed_3_3 hb h
  · exact seed_3_4 hb h
  · exact seed_3_5 hb h
  · exact seed_3_6 hb h
  · exact seed_3_7 hb h
  · exact seed_3_8 hb h
  · exact seed_3_9 hb h
  · exact seed_3_10 hb h
  · exact seed_3_11 hb h
  · exact seed_3_12 hb h

private theorem seed_4_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 1 b < NB) : Seed 4 1 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 1 10))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 6237) (s := 25509120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 68607) (s := 282726080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 754677) (s := 3112112640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8301447) (s := 34235364800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 91315917) (s := 376591138560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1004475087) (s := 4142504649920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 11049225957) (s := 45567553274880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 121541485527) (s := 501243088149440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1336956340797) (s := 5513673971769600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 2 b < NB) : Seed 4 2 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 2 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 43659) (s := 181752480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 480249) (s := 2014423320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5282739) (s := 22173802560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 58110129) (s := 243926974200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 639211419) (s := 2683211862240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7031325609) (s := 29515345630680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 77344581699) (s := 324668817083520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 850790398689) (s := 3571357003064760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 3 b < NB) : Seed 4 3 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 3 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 305613) (s := 1275456000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3361743) (s := 14136304000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 36979173) (s := 155605632000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 406770903) (s := 1711768240000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4474479933) (s := 18829556928000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 49219279263) (s := 207125232496000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 541412071893) (s := 2278377663744000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 4 b < NB) : Seed 4 4 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 4 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2139291) (s := 8931380640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 23532201) (s := 98989468760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 258854211) (s := 1089628438080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2847396321) (s := 11986657100600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 31321359531) (s := 131853972388320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 344534954841) (s := 1450394440553240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3789884503251) (s := 15954339590367360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 5 b < NB) : Seed 4 5 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 5 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 14975037) (s := 62522853120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 164725407) (s := 692961622080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1811979477) (s := 7627788080640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 19931774247) (s := 83910879124800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 219249516717) (s := 923024880610560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2411744683887) (s := 10153278896953920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 6 b < NB) : Seed 4 6 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 6 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 104825259) (s := 437663160480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1153077849) (s := 4850766695320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12683856339) (s := 53394905578560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 139522419729) (s := 587380433294200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1534746617019) (s := 6461221238166240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 7 b < NB) : Seed 4 7 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 7 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 733776813) (s := 3063645312000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8071544943) (s := 33955402208000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 88786994373) (s := 373764728064000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 976656938103) (s := 4111667312480000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 8 b < NB) : Seed 4 8 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 8 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 5136437691) (s := 21445520372640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 56500814601) (s := 237687850796760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 621508960611) (s := 2616353485462080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 9 b < NB) : Seed 4 9 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 9 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 35955063837) (s := 150118645797120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 395505702207) (s := 1663814990918080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4350562724277) (s := 18314474787248640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 10 b < NB) : Seed 4 10 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 10 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 251685446859) (s := 1050830523768480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2768539915449) (s := 11646704971767320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 11 b < NB) : Seed 4 11 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 11 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1761798128013) (s := 7355813669568000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 4 a b < NB) : Seed 4 a b := by
  have hmax : a ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 12 1))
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
  · exact seed_4_9 hb h
  · exact seed_4_10 hb h
  · exact seed_4_11 hb h

private theorem seed_all {t a b : ℕ} (ht : t ≤ 4 ∧ t ≠ 1 ∧ ((t = 0 ∨ t = 3) → 2 ≤ a))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : size t a b < NB) : Seed t a b := by
  rcases ht with ⟨h4,h1,h23⟩
  interval_cases t
  · exact seed_0 (h23 (Or.inl rfl)) hb h
  · exact (h1 rfl).elim
  · exact seed_2 ha hb h
  · exact seed_3 (h23 (Or.inr rfl)) hb h
  · exact seed_4 ha hb h

private lemma nd_zero {q t a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 2187 * (3 ^ t * (7 ^ a * 11 ^ b)) := by
  rw [show 2187 * (3 ^ t * (7 ^ a * 11 ^ b)) = 3 ^ (7 + t) * 7 ^ a * 11 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1

private lemma sigma7 (t a b : ℕ) :
    ∑ d ∈ (2187 * (3 ^ t * (7 ^ a * 11 ^ b))).divisors, d =
      sigmaPE 3 (7 + t) * sigmaPE 7 a * sigmaPE 11 b := by
  have hn : ¬ 11 ∣ 3 ^ (7 + t) * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 11).dvd_mul.mp hd with h | h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  have h7 : ¬ 7 ∣ 3 ^ (7 + t) := not_dvd_pow (by decide) (by decide) (by decide)
  rw [show 2187 * (3 ^ t * (7 ^ a * 11 ^ b)) = 3 ^ (7 + t) * 7 ^ a * 11 ^ b by ring,
    sig_mul_pow (by decide) hn, sig_mul_pow (by decide) h7,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]

private lemma core {t a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (ht : t ≤ 4 ∧ t ≠ 1 ∧ ((t = 0 ∨ t = 3) → 2 ≤ a)) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 2187 * (3 ^ t * (7 ^ a * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (2187 * (3 ^ t * (7 ^ a * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (2187 * (3 ^ t * (7 ^ a * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 77 ≤ 3 ^ t * (7 ^ a * 11 ^ b) := by
    have hu : 77 ≤ 7 ^ a * 11 ^ b :=
      Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 11) (by decide) hb)
    exact hu.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h168399 : 168399 ∣ 2187 * (3 ^ t * (7 ^ a * 11 ^ b)) :=
    (base_dvd ha hb).trans ⟨3 ^ t, by ring⟩
  have hcov : Cov (2187 * (3 ^ t * (7 ^ a * 11 ^ b))) := by
    rw [show 2187 * (3 ^ t * (7 ^ a * 11 ^ b)) = 7 ^ a * 11 ^ b * 3 ^ (7 + t) by ring]
    exact cov3 ha hb t
  have small : 2187 * (3 ^ t * (7 ^ a * 11 ^ b)) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 2187 * (3 ^ t * (7 ^ a * 11 ^ b)) * 17 ^ 4 =
      2187 * (3 ^ t * (7 ^ a * 11 ^ b) * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all ht ha hb small
  exact core_gen hu0 (sigma7 t a b) hcov h168399 (fun q hq h => nd_zero hq h) hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef


end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by

  intro _ seven ten high eight six xs ys ⟨hxs, hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  by_cases h6 : e3 = 6
  · exact six ((p3', e3) :: xs1) ys
      ⟨.cons ⟨h3.1, h3.2.1, h6.ge, fun _ => h6.symm⟩ hxs1, hys, hlen⟩ hsorted
  by_cases h8 : e3 = 8
  · exact eight ((p3', e3) :: xs1) ys
      ⟨.cons ⟨h3.1, h3.2.1, h8.ge, fun _ => h8.symm⟩ hxs1, hys, hlen⟩ hsorted
  by_cases hhigh : 12 ≤ e3
  · exact high ((p3', e3) :: xs1) ys
      ⟨.cons ⟨h3.1, h3.2.1, hhigh, fun h => by contradiction⟩ hxs1, hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  by_cases h71 : e3 = 7 ∧ a = 1
  · exact seven ((p3', e3) :: (p7', a) :: xs2) ys
      ⟨.cons ⟨h3.1, h3.2.1, h71.1.ge, fun _ => h71.1.symm⟩
        (.cons ⟨h7.1, h7.2.1, h71.2.ge, fun _ => h71.2.symm⟩ hxs2), hys, hlen⟩ hsorted
  by_cases h101 : e3 = 10 ∧ a = 1
  · exact ten ((p3', e3) :: (p7', a) :: xs2) ys
      ⟨.cons ⟨h3.1, h3.2.1, h101.1.ge, fun _ => h101.1.symm⟩
        (.cons ⟨h7.1, h7.2.1, h101.2.ge, fun _ => h101.2.symm⟩ hxs2), hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, he3min, _⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h11 with ⟨_, rfl, hb, _⟩
  change 6 ≤ e3 at he3min
  change 1 ≤ a at ha
  obtain ⟨t, rfl⟩ : ∃ t, e3 = 7 + t := ⟨e3 - 7, by omega⟩
  have ht : t ≤ 4 ∧ t ≠ 1 ∧ ((t = 0 ∨ t = 3) → 2 ≤ a) := by omega
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hfirst : 17 ≤ q1 := by
    by_contra! ht
    change 15 ≤ q1 at h17
    interval_cases q1 <;> revert hq1 <;> decide
  have hn_eq : n = 2187 * (3 ^ t * (7 ^ a * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact Eleven.core ht ha hb hq1 hq2 hq3 hq4 hfirst h12 h23 h34 he1 he2 he3 he4 hn hW hdef

