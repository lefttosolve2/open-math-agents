import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Use the third premise when a=1 and b≥2. The size bound then leaves 76 pairs (a,b) with a≥1, b≥1.
The proper divisors of 56133 = 3^6·7·11 cover [46,48749]. Lift via residues
modulo 11 and 7, then certify the four remaining lifts
under σ(m) ≥ 1334·(m/729). Prune exceptional excesses 2,5,6,26 by divisibility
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
  | u, s, _, [] => s = 2 * (729 * u) + D ∧ 729 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (729 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (729 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (729 * (u * T)) + D ∧ 729 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (729 * (u * q ^ e * T)) + D := hW
        _ = 2 * (729 * (u * (q ^ e * T))) + D := by ring
    · calc 729 * (u * (q ^ e * T)) = 729 * (u * q ^ e * T) := by ring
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
    2 * (729 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 729 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (729 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (729 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (729 * u) * (q - 1) ^ ys.length)
          = 2 * (729 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 729 * u * q ^ ys.length ≤ 729 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 729 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (729 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (729 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (729 * (u * T)) := by
    rw [show 2 * (729 * (u * T)) = 2 * (729 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (729 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (729 * u))) 0) && Nat.blt s (2 * (729 * u))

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
  let m := 729 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (729 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (729 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (729 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (729 * u)) ∣ D)
    (hlt : s < 2 * (729 * u)) : okB u s = true := by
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
    have heq' : s * sigmaPE q e = 2 * (729 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 729 * u * q ^ e < NB := by
      calc 729 * u * q ^ e = 729 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (729 * u) - s) - 1) / (2 * (729 * u) - s)) = true then
        (s - D + (2 * (729 * u) - s) - 1) / (2 * (729 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (729 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 729 * (u * q ^ j * T) := by
          have hp : 0 < 729 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 729 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 729 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 729 * u * q ^ j * q ^ k' ≤ 729 * (u * q ^ e * T) := by
        calc 729 * u * q ^ j * q ^ k' ≤ 729 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 729 * (u * q ^ e * T) := by ring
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

private def baseL : List ℕ := [18711, 8019, 6237, 5103, 2673, 2079, 1701, 891, 729, 693, 567, 297, 243, 231, 189, 99, 81, 77, 63, 33, 27, 21, 11, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (56133 % d) 0 && Nat.blt d 56133) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 46 && Nat.ble 48749 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 46 ≤ t → t ≤ 48749 → ∃ T ⊆ (56133 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (56133 : ℕ).properDivisors := by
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 56133 % d = 0 ∧ d < 56133) {N : ℕ}
    (hN : 56133 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (56133 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 56133 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sig5103 : ∑ d ∈ Nat.divisors 5103, d = 8744 := by
  rw [show (5103 : ℕ) = 3 ^ 6 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma base_sum : ∑ d ∈ (56133 : ℕ).properDivisors, d = 48795 := by
  have h := propsum (N := 5103 * 11 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig5103,
    show sigmaPE 11 1 = 12 by rfl, show 5103 * 11 ^ 1 = 56133 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 8744 * 12 = 48795 + 56133))

private lemma cov_base : Cov 56133 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma sub5103 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 5103) : R ⊆ Nat.divisors 5103 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private lemma res11 : ∀ c, c < 11 →
    ∃ R ⊆ Nat.divisors 5103, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 11 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub5103 (by decide), by decide⟩
  · exact ⟨{1}, sub5103 (by decide), by decide⟩
  · exact ⟨{189}, sub5103 (by decide), by decide⟩
  · exact ⟨{3}, sub5103 (by decide), by decide⟩
  · exact ⟨{81}, sub5103 (by decide), by decide⟩
  · exact ⟨{27}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub5103 (by decide), by decide⟩
  · exact ⟨{7}, sub5103 (by decide), by decide⟩
  · exact ⟨{63}, sub5103 (by decide), by decide⟩
  · exact ⟨{9}, sub5103 (by decide), by decide⟩
  · exact ⟨{21}, sub5103 (by decide), by decide⟩

private lemma cov11 : ∀ k, Cov (5103 * 11 ^ (k + 1))
  | 0 => by
    rw [show 5103 * 11 ^ (0 + 1) = 56133 by decide]
    exact cov_base
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov11 k) res11 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨11^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 56133) (N := 5103 * 11 ^ (k+1)) ⟨11 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at h
      rw [sig5103]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (8748 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 8748 * x * x ≤ 8748 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (729 * (u * q ^ e)) < s * sigmaPE q e ∧ 729 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (729 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 729 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (729 * (u * T)) < s * W ∧ 729 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (729 * (u * (q ^ e * T))) = 2 * (729 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 729 * (u * (q ^ e * T)) = 729 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 1334 * u ≤ s) : 1334 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 1334 * (u * q ^ e) = (1334 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 1334 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 8748 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 12 * u ≤ q := by omega
      have h1 : 8748 * u * u ≤ 729 * (u * T) := by
        calc 8748 * u * u = 729 * u * (12 * u) := by ring
          _ ≤ 729 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 729 * (u * T) := by ring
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
    have e1 : 2 * (729 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (729 * u) * (t - 1) ^ ys.length * T
          = 2 * (729 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 729 * u * t ^ ys.length ≤ 729 * u * T := Nat.mul_le_mul_left _ htT
      _ = 729 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 729 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    729 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 729 * u - 46) / 50 < q := by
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
      (if Nat.blt (s * se) (2 * (729 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 1334 * u ≤ s)
    (hnext : ∀ u' s', 1334 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 1334 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  1334 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 1334 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 1334 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 729 * u)
    (hs : ∑ d ∈ (729 * u).divisors, d = s) :
    ∑ d ∈ (729 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 729 * (u * q ^ e) = 729 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 729 * u) : ¬ q ∣ 729 * (u * p ^ k) := by
  rw [show 729 * (u * p ^ k) = 729 * u * p ^ k by ring]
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
    (hu0 : 77 ≤ u0) (hS0 : ∑ d ∈ (729 * u0).divisors, d = S0)
    (hcov0 : Cov (729 * u0)) (h56133 : 56133 ∣ 729 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 729 * u0)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 729 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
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
  have hdvd1 : 729 * u0 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 729 * u0 ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 729 * (u0 * q1 ^ e1) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 729 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 729 * u0) (by omega)
  have hP1 := propsum (N := 729 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h56133 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 729 * u := fun u => ⟨243 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (729 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 729 * u0 * q1 ^ e1 = 729 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 729 * (u0 * q1 ^ e1) * q2 ^ e2 = 729 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 3360203 4896360192 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 3360203 4896360192 153 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 4896360192 1789 2489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3360203 4896360192 2489 3199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3360203 4896360192 3199 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 76615988603 111646805097984 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 76615988603 111646805097984 153 1873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76615988603 111646805097984 1873 2849 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 76615988603 111646805097984 2849 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 3493721 5089637568 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 3493721 5089637568 159 1473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3493721 5089637568 1473 2145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3493721 5089637568 2145 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 3627239 5282914944 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 3627239 5282914944 165 1321 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3627239 5282914944 1321 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 2 96372112991 140367050062080 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 96372112991 140367050062080 165 1489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 96372112991 140367050062080 1489 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near5 : Good 2 620613917 903797223072 169 NB :=
  (good_split (chkN_sound [] sk_nil 2 620613917 903797223072 169 1261 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 620613917 903797223072 1261 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near6 : Good 2 666010037 969704808288 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 666010037 969704808288 175 1187 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 666010037 969704808288 1187 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near7 : Good 2 4294829 6249301824 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 4294829 6249301824 195 973 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4294829 6249301824 973 NB (by decide +kernel) rfl (by decide)))

private theorem near8 : Good 2 159978085421 232786492944000 195 NB :=
  (chkN_sound [] sk_nil 2 159978085421 232786492944000 195 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 863616677 1256528434272 199 NB :=
  (chkN_sound [] sk_nil 2 863616677 1256528434272 199 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 4428347 6442579200 201 NB :=
  (chkN_sound [] sk_nil 2 4428347 6442579200 201 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 175366969547 255139021478400 201 NB :=
  (chkN_sound [] sk_nil 2 175366969547 255139021478400 201 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 4695383 6829133952 213 NB :=
  (chkN_sound [] sk_nil 2 4695383 6829133952 213 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 209043146543 304046701810944 213 NB :=
  (chkN_sound [] sk_nil 2 209043146543 304046701810944 213 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 1146674837 1667242858272 229 NB :=
  (chkN_sound [] sk_nil 2 1146674837 1667242858272 229 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 5095937 7408966080 231 NB :=
  (chkN_sound [] sk_nil 2 5095937 7408966080 231 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 1271113613 1847763927456 241 NB :=
  (chkN_sound [] sk_nil 2 1271113613 1847763927456 241 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 1469788397 2135940495072 259 NB :=
  (chkN_sound [] sk_nil 2 1469788397 2135940495072 259 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 1610249333 2339654849376 271 NB :=
  (chkN_sound [] sk_nil 2 1610249333 2339654849376 271 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 6164081 8955185088 279 NB :=
  (chkN_sound [] sk_nil 2 6164081 8955185088 279 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 472963771049 687131351802240 279 NB :=
  (chkN_sound [] sk_nil 2 472963771049 687131351802240 279 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 504368406311 732700358741760 285 NB :=
  (chkN_sound [] sk_nil 2 504368406311 732700358741760 285 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 6431117 9341739840 291 NB :=
  (chkN_sound [] sk_nil 2 6431117 9341739840 291 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 537133322957 780240794916480 291 NB :=
  (chkN_sound [] sk_nil 2 537133322957 780240794916480 291 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 1910397797 2774915500128 295 NB :=
  (chkN_sound [] sk_nil 2 1910397797 2774915500128 295 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 2152332413 3125713937568 313 NB :=
  (chkN_sound [] sk_nil 2 2152332413 3125713937568 313 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 6965189 10114849344 315 NB :=
  (chkN_sound [] sk_nil 2 6965189 10114849344 315 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 682372601141 990951790231680 315 NB :=
  (chkN_sound [] sk_nil 2 682372601141 990951790231680 315 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 2321633237 3371176205088 325 NB :=
  (chkN_sound [] sk_nil 2 2321633237 3371176205088 325 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 7365743 10694681472 333 NB :=
  (chkN_sound [] sk_nil 2 7365743 10694681472 333 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 806998168823 1171730691435264 333 NB :=
  (chkN_sound [] sk_nil 2 806998168823 1171730691435264 333 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 3264270317 4737647253408 385 NB :=
  (chkN_sound [] sk_nil 2 3264270317 4737647253408 385 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 8834441 12820732608 399 NB :=
  (chkN_sound [] sk_nil 2 8834441 12820732608 399 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 1392387411569 2020675666346880 399 NB :=
  (chkN_sound [] sk_nil 2 1392387411569 2020675666346880 399 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 9101477 13207287360 411 NB :=
  (chkN_sound [] sk_nil 2 9101477 13207287360 411 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 1522504174037 2209341444155520 411 NB :=
  (chkN_sound [] sk_nil 2 1522504174037 2209341444155520 411 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 3 22253 32212896 19 NB :=
  (good_split (chkN_sound [(2, 3360203, 4896360192, 153), (2, 76615988603, 111646805097984, 153), (2, 3493721, 5089637568, 159), (2, 3627239, 5282914944, 165), (2, 96372112991, 140367050062080, 165), (2, 620613917, 903797223072, 169), (2, 666010037, 969704808288, 175), (2, 4294829, 6249301824, 195), (2, 159978085421, 232786492944000, 195), (2, 863616677, 1256528434272, 199)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 22253 32212896 19 199 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4428347, 6442579200, 201), (2, 175366969547, 255139021478400, 201), (2, 4695383, 6829133952, 213), (2, 209043146543, 304046701810944, 213), (2, 1146674837, 1667242858272, 229), (2, 5095937, 7408966080, 231), (2, 1271113613, 1847763927456, 241), (2, 1469788397, 2135940495072, 259), (2, 1610249333, 2339654849376, 271), (2, 6164081, 8955185088, 279), (2, 472963771049, 687131351802240, 279)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 sk_nil))))))))))) 3 22253 32212896 199 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 504368406311, 732700358741760, 285), (2, 6431117, 9341739840, 291), (2, 537133322957, 780240794916480, 291), (2, 1910397797, 2774915500128, 295), (2, 2152332413, 3125713937568, 313), (2, 6965189, 10114849344, 315), (2, 682372601141, 990951790231680, 315), (2, 2321633237, 3371176205088, 325), (2, 7365743, 10694681472, 333), (2, 806998168823, 1171730691435264, 333)] (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 sk_nil)))))))))) 3 22253 32212896 279 333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3264270317, 4737647253408, 385), (2, 8834441, 12820732608, 399), (2, 1392387411569, 2020675666346880, 399), (2, 9101477, 13207287360, 411), (2, 1522504174037, 2209341444155520, 411)] (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 sk_nil))))) 3 22253 32212896 333 415 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22253 32212896 415 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near37 : Good 2 971098667 1415335178496 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 971098667 1415335178496 153 1873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 971098667 1415335178496 1873 3197 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 971098667 1415335178496 3197 4161 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 971098667 1415335178496 4161 5145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 971098667 1415335178496 5145 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near38 : Good 2 1009685369 1471203672384 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 1009685369 1471203672384 159 1749 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1009685369 1471203672384 1749 2715 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1009685369 1471203672384 2715 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near39 : Good 2 1048272071 1527072166272 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 1048272071 1527072166272 165 1561 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1048272071 1527072166272 1561 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near40 : Good 2 179357422013 261250388835936 169 NB :=
  (good_split (chkN_sound [] sk_nil 2 179357422013 261250388835936 169 1505 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 179357422013 261250388835936 1505 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near41 : Good 2 192476900693 280301545251744 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 192476900693 280301545251744 175 1451 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 192476900693 280301545251744 1451 NB (by decide +kernel) rfl (by decide)))

private theorem near42 : Good 2 1241205581 1806414635712 195 NB :=
  (chkN_sound [] sk_nil 2 1241205581 1806414635712 195 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 249585219653 363210390181536 199 NB :=
  (chkN_sound [] sk_nil 2 249585219653 363210390181536 199 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 1279792283 1862283129600 201 NB :=
  (chkN_sound [] sk_nil 2 1279792283 1862283129600 201 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 1356965687 1974020117376 213 NB :=
  (chkN_sound [] sk_nil 2 1356965687 1974020117376 213 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 331389027893 481930939693536 229 NB :=
  (chkN_sound [] sk_nil 2 331389027893 481930939693536 229 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 1472725793 2141625599040 231 NB :=
  (chkN_sound [] sk_nil 2 1472725793 2141625599040 231 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 424768846733 617412037371936 259 NB :=
  (chkN_sound [] sk_nil 2 424768846733 617412037371936 259 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 465362057237 676297429929888 271 NB :=
  (chkN_sound [] sk_nil 2 465362057237 676297429929888 271 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 1781419409 2588573550144 279 NB :=
  (chkN_sound [] sk_nil 2 1781419409 2588573550144 279 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 507807429437 737864510194464 283 NB :=
  (chkN_sound [] sk_nil 2 507807429437 737864510194464 283 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 1820006111 2644442044032 285 NB :=
  (chkN_sound [] sk_nil 2 1820006111 2644442044032 285 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 1858592813 2700310537920 291 NB :=
  (chkN_sound [] sk_nil 2 1858592813 2700310537920 291 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 552104963333 802113278165664 295 NB :=
  (chkN_sound [] sk_nil 2 552104963333 802113278165664 295 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 622024067357 903514594572384 313 NB :=
  (chkN_sound [] sk_nil 2 622024067357 903514594572384 313 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 2012939621 2923784513472 315 NB :=
  (chkN_sound [] sk_nil 2 2012939621 2923784513472 315 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 2360219939 3426600958464 369 NB :=
  (chkN_sound [] sk_nil 2 2360219939 3426600958464 369 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 2437393343 3538337946240 381 NB :=
  (chkN_sound [] sk_nil 2 2437393343 3538337946240 381 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 943374121613 1369457833598304 385 NB :=
  (chkN_sound [] sk_nil 2 943374121613 1369457833598304 385 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 2553153449 3705943427904 399 NB :=
  (chkN_sound [] sk_nil 2 2553153449 3705943427904 399 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 2630326853 3817680415680 411 NB :=
  (chkN_sound [] sk_nil 2 2630326853 3817680415680 411 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 1129053331637 1638632237150688 421 NB :=
  (chkN_sound [] sk_nil 2 1129053331637 1638632237150688 421 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near63 : Good 3 6431117 9311415648 19 NB :=
  (good_split (chkN_sound [(2, 971098667, 1415335178496, 153), (2, 1009685369, 1471203672384, 159), (2, 1048272071, 1527072166272, 165), (2, 179357422013, 261250388835936, 169), (2, 192476900693, 280301545251744, 175), (2, 1241205581, 1806414635712, 195), (2, 249585219653, 363210390181536, 199), (2, 1279792283, 1862283129600, 201), (2, 1356965687, 1974020117376, 213), (2, 331389027893, 481930939693536, 229)] (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 sk_nil)))))))))) 3 6431117 9311415648 19 229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1472725793, 2141625599040, 231), (2, 424768846733, 617412037371936, 259), (2, 465362057237, 676297429929888, 271), (2, 1781419409, 2588573550144, 279), (2, 507807429437, 737864510194464, 283), (2, 1820006111, 2644442044032, 285), (2, 1858592813, 2700310537920, 291), (2, 552104963333, 802113278165664, 295), (2, 622024067357, 903514594572384, 313), (2, 2012939621, 2923784513472, 315)] (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 sk_nil)))))))))) 3 6431117 9311415648 229 315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2360219939, 3426600958464, 369), (2, 2437393343, 3538337946240, 381), (2, 943374121613, 1369457833598304, 385), (2, 2553153449, 3705943427904, 399), (2, 2630326853, 3817680415680, 411), (2, 1129053331637, 1638632237150688, 421)] (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 sk_nil)))))) 3 6431117 9311415648 315 421 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6431117 9311415648 421 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near64 : Good 2 280647514763 409032153668352 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 280647514763 409032153668352 153 1873 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 280647514763 409032153668352 1873 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near65 : Good 2 291799071641 425178159734208 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 291799071641 425178159734208 159 1749 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 291799071641 425178159734208 1749 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near66 : Good 2 302950628519 441324165800064 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 302950628519 441324165800064 165 1561 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 302950628519 441324165800064 1561 NB (by decide +kernel) rfl (by decide)))

private theorem near67 : Good 2 358708412909 522054196129344 195 NB :=
  (chkN_sound [] sk_nil 2 358708412909 522054196129344 195 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 369859969787 538200202195200 201 NB :=
  (chkN_sound [] sk_nil 2 369859969787 538200202195200 201 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 392163083543 570492214326912 213 NB :=
  (chkN_sound [] sk_nil 2 392163083543 570492214326912 213 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 525981766079 764244287117184 285 NB :=
  (chkN_sound [] sk_nil 2 525981766079 764244287117184 285 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 537133322957 780390293183040 291 NB :=
  (chkN_sound [] sk_nil 2 537133322957 780390293183040 291 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 581739550469 844974317446464 315 NB :=
  (chkN_sound [] sk_nil 2 581739550469 844974317446464 315 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 615194221103 893412335644032 333 NB :=
  (chkN_sound [] sk_nil 2 615194221103 893412335644032 333 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near74 : Good 3 1858592813 2691001010976 19 NB :=
  (good_split (chkN_sound [(2, 280647514763, 409032153668352, 153), (2, 291799071641, 425178159734208, 159), (2, 302950628519, 441324165800064, 165), (2, 358708412909, 522054196129344, 195), (2, 369859969787, 538200202195200, 201), (2, 392163083543, 570492214326912, 213), (2, 525981766079, 764244287117184, 285), (2, 537133322957, 780390293183040, 291), (2, 581739550469, 844974317446464, 315), (2, 615194221103, 893412335644032, 333)] (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 sk_nil)))))))))) 3 1858592813 2691001010976 19 333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1858592813 2691001010976 333 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near75 : Good 2 89243 130110720 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 89243 130110720 63 1783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 1783 3503 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 3503 5223 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 5223 6943 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 6943 8663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 8663 10383 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 10383 12103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 12103 13823 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 13823 15543 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 15543 17263 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 17263 18983 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 18983 20703 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 20703 22423 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 22423 23675 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 23675 24363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 24363 25149 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 25149 26151 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 26151 27103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 27103 28067 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 28067 29025 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 29025 29989 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 29989 30965 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 30965 31911 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 31911 32889 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 32889 33873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 33873 34837 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 34837 35813 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 35813 36753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 36753 37717 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 37717 38673 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 38673 39649 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 39649 40601 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 40601 41589 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 41589 42573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 42573 43533 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 43533 44509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 44509 45461 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 89243 130110720 45461 46437 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 89243 130110720 46437 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near76 : Good 2 98021 142702080 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 98021 142702080 69 1015 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 98021 142702080 1015 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near77 : Good 2 440016269 640732339200 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 440016269 640732339200 69 1215 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 440016269 640732339200 1215 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near78 : Good 2 29481090023 42929068824960 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 29481090023 42929068824960 69 1335 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29481090023 42929068824960 1335 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near79 : Good 2 7374983 10729937280 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 7374983 10729937280 73 941 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7374983 10729937280 941 NB (by decide +kernel) rfl (by decide)))

private theorem near80 : Good 2 106799 155293440 75 NB :=
  (chkN_sound [] sk_nil 2 106799 155293440 75 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 569131871 827714035200 75 NB :=
  (chkN_sound [] sk_nil 2 569131871 827714035200 75 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 41546626583 60423126668160 75 NB :=
  (chkN_sound [] sk_nil 2 41546626583 60423126668160 75 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 115577 167884800 81 NB :=
  (chkN_sound [] sk_nil 2 115577 167884800 81 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 69431523623 100808696703360 85 NB :=
  (chkN_sound [] sk_nil 2 69431523623 100808696703360 85 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 14924063 21621463680 103 NB :=
  (chkN_sound [] sk_nil 2 14924063 21621463680 103 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 150689 218250240 105 NB :=
  (chkN_sound [] sk_nil 2 150689 218250240 105 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 1598659601 2315635046400 105 NB :=
  (chkN_sound [] sk_nil 2 1598659601 2315635046400 105 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 191769456263 277673486770560 109 NB :=
  (chkN_sound [] sk_nil 2 191769456263 277673486770560 109 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 206514389543 298971730239360 111 NB :=
  (chkN_sound [] sk_nil 2 206514389543 298971730239360 111 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 18681047 27035748480 115 NB :=
  (chkN_sound [] sk_nil 2 18681047 27035748480 115 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 185801 268615680 129 NB :=
  (chkN_sound [] sk_nil 2 185801 268615680 129 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 2996784329 4332770918400 129 NB :=
  (chkN_sound [] sk_nil 2 2996784329 4332770918400 129 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 380591609783 550261908735360 129 NB :=
  (chkN_sound [] sk_nil 2 380591609783 550261908735360 129 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 25106543 36290398080 133 NB :=
  (chkN_sound [] sk_nil 2 25106543 36290398080 133 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 430853384423 622779798460800 133 NB :=
  (chkN_sound [] sk_nil 2 430853384423 622779798460800 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near96 : Good 3 1463 2098560 21 NB :=
  (good_split (chkN_sound [(2, 89243, 130110720, 63), (2, 98021, 142702080, 69), (2, 440016269, 640732339200, 69), (2, 29481090023, 42929068824960, 69), (2, 7374983, 10729937280, 73), (2, 106799, 155293440, 75), (2, 569131871, 827714035200, 75), (2, 41546626583, 60423126668160, 75), (2, 115577, 167884800, 81), (2, 69431523623, 100808696703360, 85)] (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 sk_nil)))))))))) 3 1463 2098560 21 85 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 14924063, 21621463680, 103), (2, 150689, 218250240, 105), (2, 1598659601, 2315635046400, 105), (2, 191769456263, 277673486770560, 109), (2, 206514389543, 298971730239360, 111), (2, 18681047, 27035748480, 115), (2, 185801, 268615680, 129), (2, 2996784329, 4332770918400, 129), (2, 380591609783, 550261908735360, 129), (2, 25106543, 36290398080, 133), (2, 430853384423, 622779798460800, 133)] (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 sk_nil))))))))))) 3 1463 2098560 85 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1463 2098560 133 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near97 : Good 2 41723297 60774297600 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 41723297 60774297600 81 1351 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41723297 60774297600 1351 2049 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41723297 60774297600 2049 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near98 : Good 2 260395096577 379353165619200 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 260395096577 379353165619200 81 1551 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 260395096577 379353165619200 1551 NB (by decide +kernel) rfl (by decide)))

private theorem near99 : Good 2 4183420703 6085786225920 91 NB :=
  (chkN_sound [] sk_nil 2 4183420703 6085786225920 91 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 54398729 79006586880 105 NB :=
  (chkN_sound [] sk_nil 2 54398729 79006586880 105 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 577116115961 838259886796800 105 NB :=
  (chkN_sound [] sk_nil 2 577116115961 838259886796800 105 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 6743857967 9786940949760 115 NB :=
  (chkN_sound [] sk_nil 2 6743857967 9786940949760 115 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 67074161 97238876160 129 NB :=
  (chkN_sound [] sk_nil 2 67074161 97238876160 129 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 1081839142769 1568463072460800 129 NB :=
  (chkN_sound [] sk_nil 2 1081839142769 1568463072460800 129 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 9063462023 13137124104960 133 NB :=
  (chkN_sound [] sk_nil 2 9063462023 13137124104960 133 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 82918451 120029237760 159 NB :=
  (chkN_sound [] sk_nil 2 82918451 120029237760 159 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 2043856898699 2958720710784000 159 NB :=
  (chkN_sound [] sk_nil 2 2043856898699 2958720710784000 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near108 : Good 3 528143 759678720 21 NB :=
  (good_split (chkN_sound [(2, 41723297, 60774297600, 81), (2, 260395096577, 379353165619200, 81), (2, 4183420703, 6085786225920, 91), (2, 54398729, 79006586880, 105), (2, 577116115961, 838259886796800, 105), (2, 6743857967, 9786940949760, 115), (2, 67074161, 97238876160, 129), (2, 1081839142769, 1568463072460800, 129), (2, 9063462023, 13137124104960, 133), (2, 82918451, 120029237760, 159), (2, 2043856898699, 2958720710784000, 159)] (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 sk_nil))))))))))) 3 528143 759678720 21 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 528143 759678720 159 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near109 : Good 2 792742643 1154720048640 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 792742643 1154720048640 81 1417 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 792742643 1154720048640 1417 NB (by decide +kernel) rfl (by decide)))

private theorem near110 : Good 2 79484993357 115630778870688 91 NB :=
  (chkN_sound [] sk_nil 2 79484993357 115630778870688 91 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 1033575851 1501136063232 105 NB :=
  (chkN_sound [] sk_nil 2 1033575851 1501136063232 105 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 128133301373 185953229832864 115 NB :=
  (chkN_sound [] sk_nil 2 128133301373 185953229832864 115 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 1274409059 1847552077824 129 NB :=
  (chkN_sound [] sk_nil 2 1274409059 1847552077824 129 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 20554943712611 29801015015301120 129 NB :=
  (chkN_sound [] sk_nil 2 20554943712611 29801015015301120 129 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 172205778437 249607172514144 133 NB :=
  (chkN_sound [] sk_nil 2 172205778437 249607172514144 133 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 1575450569 2280572096064 159 NB :=
  (chkN_sound [] sk_nil 2 1575450569 2280572096064 159 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 1635658871 2367176099712 165 NB :=
  (chkN_sound [] sk_nil 2 1635658871 2367176099712 165 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 279858222413 404974755058656 169 NB :=
  (chkN_sound [] sk_nil 2 279858222413 404974755058656 169 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near119 : Good 3 10034717 14434000608 21 NB :=
  (good_split (chkN_sound [(2, 792742643, 1154720048640, 81), (2, 79484993357, 115630778870688, 91), (2, 1033575851, 1501136063232, 105), (2, 128133301373, 185953229832864, 115), (2, 1274409059, 1847552077824, 129), (2, 20554943712611, 29801015015301120, 129), (2, 172205778437, 249607172514144, 133), (2, 1575450569, 2280572096064, 159), (2, 1635658871, 2367176099712, 165), (2, 279858222413, 404974755058656, 169)] (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 sk_nil)))))))))) 3 10034717 14434000608 21 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10034717 14434000608 169 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near120 : Good 2 286180094123 416854105443840 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 286180094123 416854105443840 81 1465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 286180094123 416854105443840 1465 NB (by decide +kernel) rfl (by decide)))

private theorem near121 : Good 2 590472852431 854550916159872 165 NB :=
  (chkN_sound [] sk_nil 2 590472852431 854550916159872 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near122 : Good 3 3622532837 5210676318048 21 NB :=
  (good_split (chkN_sound [(2, 286180094123, 416854105443840, 81), (2, 590472852431, 854550916159872, 165)] (sk_cons near120 (sk_cons near121 sk_nil)) 3 3622532837 5210676318048 21 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3622532837 5210676318048 199 NB (by decide +kernel) rfl (by decide)))

private theorem near123 : Good 2 11218984196189 16236467424245760 165 NB :=
  (chkN_sound [] sk_nil 2 11218984196189 16236467424245760 165 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 13696796656697 19800570029568000 201 NB :=
  (chkN_sound [] sk_nil 2 13696796656697 19800570029568000 201 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 14522734143533 20988604231342080 213 NB :=
  (chkN_sound [] sk_nil 2 14522734143533 20988604231342080 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near126 : Good 3 68828123903 99002850147840 21 NB :=
  (good_split (chkN_sound [(2, 11218984196189, 16236467424245760, 165), (2, 13696796656697, 19800570029568000, 201), (2, 14522734143533, 20988604231342080, 213)] (sk_cons near123 (sk_cons near124 (sk_cons near125 sk_nil))) 3 68828123903 99002850147840 21 219 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 68828123903 99002850147840 219 NB (by decide +kernel) rfl (by decide)))

private theorem near127 : Good 2 47598995213 69285026252256 49 NB :=
  (chkN_sound [] sk_nil 2 47598995213 69285026252256 49 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 6480768038591 9372664694434560 69 NB :=
  (chkN_sound [] sk_nil 2 6480768038591 9372664694434560 69 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 219808669157 316279851784224 103 NB :=
  (chkN_sound [] sk_nil 2 219808669157 316279851784224 103 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 2219418971 3192575423232 105 NB :=
  (chkN_sound [] sk_nil 2 2219418971 3192575423232 105 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 23545815863339 33873225240491520 105 NB :=
  (chkN_sound [] sk_nil 2 23545815863339 33873225240491520 105 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 275143309133 395480280552864 115 NB :=
  (chkN_sound [] sk_nil 2 275143309133 395480280552864 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near133 : Good 3 21547757 30697840608 25 NB :=
  (good_split (chkN_sound [(2, 47598995213, 69285026252256, 49), (2, 6480768038591, 9372664694434560, 69)] (sk_cons near127 (sk_cons near128 sk_nil)) 3 21547757 30697840608 25 71 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 219808669157, 316279851784224, 103), (2, 2219418971, 3192575423232, 105), (2, 23545815863339, 33873225240491520, 105), (2, 275143309133, 395480280552864, 115)] (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 sk_nil)))) 3 21547757 30697840608 71 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 21547757 30697840608 123 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near134 : Good 3 11398763453 16239160199904 25 NB :=
  (good_split (chkN_sound [] sk_nil 3 11398763453 16239160199904 25 127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11398763453 16239160199904 127 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 2 2007467 2924553216 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 2007467 2924553216 33 1459 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2007467 2924553216 1459 2145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2007467 2924553216 2145 NB (by decide +kernel) rfl (by decide))))

private theorem near136 : Good 2 108856517 157468912224 43 NB :=
  (chkN_sound [] sk_nil 2 108856517 157468912224 43 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 307602500334437 444975967191795936 43 NB :=
  (chkN_sound [] sk_nil 2 307602500334437 444975967191795936 43 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 221391296357 319891377849888 45 NB :=
  (chkN_sound [] sk_nil 2 221391296357 319891377849888 45 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 143048213 206272394016 49 NB :=
  (chkN_sound [] sk_nil 2 143048213 206272394016 49 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 225419117 323620091808 61 NB :=
  (chkN_sound [] sk_nil 2 225419117 323620091808 61 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 3950177 5666321856 63 NB :=
  (chkN_sound [] sk_nil 2 3950177 5666321856 63 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 14698608617 21090049948032 63 NB :=
  (chkN_sound [] sk_nil 2 14698608617 21090049948032 63 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 896615125637 1286493138222240 63 NB :=
  (chkN_sound [] sk_nil 2 896615125637 1286493138222240 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near144 : Good 3 64757 91392288 31 NB :=
  (good_split (chkN_sound [(2, 2007467, 2924553216, 33), (2, 108856517, 157468912224, 43), (2, 307602500334437, 444975967191795936, 43), (2, 221391296357, 319891377849888, 45), (2, 143048213, 206272394016, 49), (2, 225419117, 323620091808, 61), (2, 3950177, 5666321856, 63), (2, 14698608617, 21090049948032, 63), (2, 896615125637, 1286493138222240, 63)] (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 sk_nil))))))))) 3 64757 91392288 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 64757 91392288 63 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 2 1688279747 2459649985536 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 1688279747 2459649985536 33 1561 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1688279747 2459649985536 1561 2525 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1688279747 2459649985536 2525 NB (by decide +kernel) rfl (by decide))))

private theorem near146 : Good 2 120303547133 173482188042336 49 NB :=
  (chkN_sound [] sk_nil 2 120303547133 173482188042336 49 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 3322098857 4765571846976 63 NB :=
  (chkN_sound [] sk_nil 2 3322098857 4765571846976 63 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 12361529846897 17737458414444672 63 NB :=
  (chkN_sound [] sk_nil 2 12361529846897 17737458414444672 63 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 3648862679 5226756219264 69 NB :=
  (chkN_sound [] sk_nil 2 3648862679 5226756219264 69 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 16379744566031 23468135424495360 69 NB :=
  (chkN_sound [] sk_nil 2 16379744566031 23468135424495360 69 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 274536071117 393005949251424 73 NB :=
  (chkN_sound [] sk_nil 2 274536071117 393005949251424 73 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 3975626501 5687940591552 75 NB :=
  (chkN_sound [] sk_nil 2 3975626501 5687940591552 75 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 21186113623829 30316723352972160 75 NB :=
  (chkN_sound [] sk_nil 2 21186113623829 30316723352972160 75 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 4302390323 6149124963840 81 NB :=
  (chkN_sound [] sk_nil 2 4302390323 6149124963840 81 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 26851218005843 38382838024289280 81 NB :=
  (chkN_sound [] sk_nil 2 26851218005843 38382838024289280 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near156 : Good 3 54460637 76864062048 31 NB :=
  (good_split (chkN_sound [(2, 1688279747, 2459649985536, 33), (2, 120303547133, 173482188042336, 49), (2, 3322098857, 4765571846976, 63), (2, 12361529846897, 17737458414444672, 63), (2, 3648862679, 5226756219264, 69), (2, 16379744566031, 23468135424495360, 69), (2, 274536071117, 393005949251424, 73), (2, 3975626501, 5687940591552, 75), (2, 21186113623829, 30316723352972160, 75), (2, 4302390323, 6149124963840, 81), (2, 26851218005843, 38382838024289280, 81)] (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 sk_nil))))))))))) 3 54460637 76864062048 31 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 54460637 76864062048 81 NB (by decide +kernel) rfl (by decide)))

private theorem near157 : Good 2 6745091507 9725247482880 43 NB :=
  (chkN_sound [] sk_nil 2 6745091507 9725247482880 43 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 11338498823267 16348141159744512 43 NB :=
  (chkN_sound [] sk_nil 2 11338498823267 16348141159744512 43 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 8160677987 11752610896896 45 NB :=
  (chkN_sound [] sk_nil 2 8160677987 11752610896896 45 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 12032867 17167899648 73 NB :=
  (chkN_sound [] sk_nil 2 12032867 17167899648 73 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 174251 248469504 75 NB :=
  (chkN_sound [] sk_nil 2 174251 248469504 75 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 928583579 1324342456320 75 NB :=
  (chkN_sound [] sk_nil 2 928583579 1324342456320 75 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 67786601267 96677002669056 75 NB :=
  (chkN_sound [] sk_nil 2 67786601267 96677002669056 75 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 1176884093 1676699074560 81 NB :=
  (chkN_sound [] sk_nil 2 1176884093 1676699074560 81 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 92973843347 132459230247936 81 NB :=
  (chkN_sound [] sk_nil 2 92973843347 132459230247936 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near166 : Good 3 2387 3357696 33 NB :=
  (good_split (chkN_sound [(2, 6745091507, 9725247482880, 43), (2, 11338498823267, 16348141159744512, 43), (2, 8160677987, 11752610896896, 45)] (sk_cons near157 (sk_cons near158 (sk_cons near159 sk_nil))) 3 2387 3357696 33 47 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 12032867, 17167899648, 73), (2, 174251, 248469504, 75), (2, 928583579, 1324342456320, 75), (2, 67786601267, 96677002669056, 75), (2, 1176884093, 1676699074560, 81), (2, 92973843347, 132459230247936, 81)] (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 sk_nil)))))) 3 2387 3357696 47 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2387 3357696 83 NB (by decide +kernel) rfl (by decide))))

private theorem near167 : Good 2 11563585187 16515519461376 73 NB :=
  (chkN_sound [] sk_nil 2 11563585187 16515519461376 73 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 167455211 239027662848 75 NB :=
  (chkN_sound [] sk_nil 2 167455211 239027662848 75 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 65142923817587 93003276567631872 75 NB :=
  (chkN_sound [] sk_nil 2 65142923817587 93003276567631872 75 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 181218653 258408284160 81 NB :=
  (chkN_sound [] sk_nil 2 181218653 258408284160 81 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 1130985613373 1612984509726720 81 NB :=
  (chkN_sound [] sk_nil 2 1130985613373 1612984509726720 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 3 2293907 3230103552 33 NB :=
  (good_split (chkN_sound [(2, 11563585187, 16515519461376, 73), (2, 167455211, 239027662848, 75), (2, 65142923817587, 93003276567631872, 75), (2, 181218653, 258408284160, 81), (2, 1130985613373, 1612984509726720, 81)] (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 sk_nil))))) 3 2293907 3230103552 33 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2293907 3230103552 85 NB (by decide +kernel) rfl (by decide)))

private theorem near173 : Good 2 856873787 1217391444480 69 NB :=
  (chkN_sound [] sk_nil 2 856873787 1217391444480 69 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 57410543729 81565230767424 69 NB :=
  (chkN_sound [] sk_nil 2 57410543729 81565230767424 69 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 14361809 20386880832 73 NB :=
  (chkN_sound [] sk_nil 2 14361809 20386880832 73 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 3 2849 3987264 39 NB :=
  (chkN_sound [(2, 856873787, 1217391444480, 69), (2, 57410543729, 81565230767424, 69), (2, 14361809, 20386880832, 73)] (sk_cons near173 (sk_cons near174 (sk_cons near175 sk_nil))) 3 2849 3987264 39 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 3 3900281 5462551680 39 NB :=
  (chkN_sound [] sk_nil 3 3900281 5462551680 39 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 3 129437 180790944 43 NB :=
  (chkN_sound [] sk_nil 3 129437 180790944 43 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 3 170093 236822496 49 NB :=
  (chkN_sound [] sk_nil 3 170093 236822496 49 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 3 1706655806933 2370386355398304 55 NB :=
  (chkN_sound [] sk_nil 3 1706655806933 2370386355398304 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 4 77 104928 17 NB :=
  (good_split (chkN_sound [(3, 22253, 32212896, 19), (3, 6431117, 9311415648, 19), (3, 1858592813, 2691001010976, 19), (3, 1463, 2098560, 21), (3, 528143, 759678720, 21), (3, 10034717, 14434000608, 21), (3, 3622532837, 5210676318048, 21), (3, 68828123903, 99002850147840, 21), (3, 21547757, 30697840608, 25), (3, 11398763453, 16239160199904, 25)] (sk_cons near36 (sk_cons near63 (sk_cons near74 (sk_cons near96 (sk_cons near108 (sk_cons near119 (sk_cons near122 (sk_cons near126 (sk_cons near133 (sk_cons near134 sk_nil)))))))))) 4 77 104928 17 25 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 64757, 91392288, 31), (3, 54460637, 76864062048, 31), (3, 2387, 3357696, 33), (3, 2293907, 3230103552, 33), (3, 2849, 3987264, 39), (3, 3900281, 5462551680, 39), (3, 129437, 180790944, 43), (3, 170093, 236822496, 49), (3, 1706655806933, 2370386355398304, 55)] (sk_cons near144 (sk_cons near156 (sk_cons near166 (sk_cons near172 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 sk_nil))))))))) 4 77 104928 25 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 77 104928 59 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near182 : Good 2 94724532133 138080066884890 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 94724532133 138080066884890 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94724532133 138080066884890 1879 3599 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 94724532133 138080066884890 3599 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near183 : Good 2 98344577947 143323613728620 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 98344577947 143323613728620 165 1885 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 98344577947 143323613728620 1885 3041 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 98344577947 143323613728620 3041 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near184 : Good 2 116444807017 169541347947270 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 116444807017 169541347947270 195 1399 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 116444807017 169541347947270 1399 NB (by decide +kernel) rfl (by decide)))

private theorem near185 : Good 2 120064852831 174784894791000 201 NB :=
  (chkN_sound [] sk_nil 2 120064852831 174784894791000 201 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 127304944459 185271988478460 213 NB :=
  (chkN_sound [] sk_nil 2 127304944459 185271988478460 213 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 138165081901 201002629009650 231 NB :=
  (chkN_sound [] sk_nil 2 138165081901 201002629009650 231 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 167125448413 242951003759490 279 NB :=
  (chkN_sound [] sk_nil 2 167125448413 242951003759490 279 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 170745494227 248194550603220 285 NB :=
  (chkN_sound [] sk_nil 2 170745494227 248194550603220 285 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 199705860739 290142925353060 333 NB :=
  (chkN_sound [] sk_nil 2 199705860739 290142925353060 333 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 203325906553 295386472196790 339 NB :=
  (chkN_sound [] sk_nil 2 203325906553 295386472196790 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near192 : Good 3 603340969 873924473955 31 NB :=
  (good_split (chkN_sound [(2, 94724532133, 138080066884890, 159), (2, 98344577947, 143323613728620, 165), (2, 116444807017, 169541347947270, 195), (2, 120064852831, 174784894791000, 201), (2, 127304944459, 185271988478460, 213), (2, 138165081901, 201002629009650, 231), (2, 167125448413, 242951003759490, 279), (2, 170745494227, 248194550603220, 285), (2, 199705860739, 290142925353060, 333), (2, 203325906553, 295386472196790, 339)] (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 sk_nil)))))))))) 3 603340969 873924473955 31 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 603340969 873924473955 339 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near193 : Good 2 2290686937 3339174109440 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 2290686937 3339174109440 105 1825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2290686937 3339174109440 1825 3545 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2290686937 3339174109440 3545 5229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2290686937 3339174109440 5229 6165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2290686937 3339174109440 6165 7165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2290686937 3339174109440 7165 8145 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2290686937 3339174109440 8145 9097 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2290686937 3339174109440 9097 10059 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2290686937 3339174109440 10059 NB (by decide +kernel) rfl (by decide))))))))))

set_option maxHeartbeats 3000000 in
private theorem near194 : Good 2 283978461151 413640192806880 115 NB :=
  (good_split (chkN_sound [] sk_nil 2 283978461151 413640192806880 115 1487 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 283978461151 413640192806880 1487 NB (by decide +kernel) rfl (by decide)))

private theorem near195 : Good 2 2824439233 4109752750080 129 NB :=
  (chkN_sound [] sk_nil 2 2824439233 4109752750080 129 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 381655131319 555234018024480 133 NB :=
  (chkN_sound [] sk_nil 2 381655131319 555234018024480 133 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 3491629603 5072976050880 159 NB :=
  (chkN_sound [] sk_nil 2 3491629603 5072976050880 159 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 3625067677 5265620711040 165 NB :=
  (chkN_sound [] sk_nil 2 3625067677 5265620711040 165 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 620242407631 900838538351520 169 NB :=
  (chkN_sound [] sk_nil 2 620242407631 900838538351520 169 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 4292258047 6228844011840 195 NB :=
  (chkN_sound [] sk_nil 2 4292258047 6228844011840 195 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 863099702311 1252415043143520 199 NB :=
  (chkN_sound [] sk_nil 2 863099702311 1252415043143520 199 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 4425696121 6421488672000 201 NB :=
  (chkN_sound [] sk_nil 2 4425696121 6421488672000 201 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 6026953009 8733224593920 273 NB :=
  (chkN_sound [] sk_nil 2 6026953009 8733224593920 273 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 6160391083 8925869254080 279 NB :=
  (chkN_sound [] sk_nil 2 6160391083 8925869254080 279 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 1756067293519 2544290134176480 283 NB :=
  (chkN_sound [] sk_nil 2 1756067293519 2544290134176480 283 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 6293829157 9118513914240 285 NB :=
  (chkN_sound [] sk_nil 2 6293829157 9118513914240 285 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 6427267231 9311158574400 291 NB :=
  (chkN_sound [] sk_nil 2 6427267231 9311158574400 291 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 1909254202471 2765831493360480 295 NB :=
  (chkN_sound [] sk_nil 2 1909254202471 2765831493360480 295 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near209 : Good 3 22239679 32107443360 33 NB :=
  (good_split (chkN_sound [(2, 2290686937, 3339174109440, 105), (2, 283978461151, 413640192806880, 115), (2, 2824439233, 4109752750080, 129), (2, 381655131319, 555234018024480, 133), (2, 3491629603, 5072976050880, 159), (2, 3625067677, 5265620711040, 165), (2, 620242407631, 900838538351520, 169), (2, 4292258047, 6228844011840, 195), (2, 863099702311, 1252415043143520, 199), (2, 4425696121, 6421488672000, 201)] (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 sk_nil)))))))))) 3 22239679 32107443360 33 201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6026953009, 8733224593920, 273), (2, 6160391083, 8925869254080, 279), (2, 1756067293519, 2544290134176480, 283), (2, 6293829157, 9118513914240, 285), (2, 6427267231, 9311158574400, 291), (2, 1909254202471, 2765831493360480, 295)] (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 sk_nil)))))) 3 22239679 32107443360 201 303 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22239679 32107443360 303 NB (by decide +kernel) rfl (by decide))))

private theorem near210 : Good 2 3355456048483 4880202960946560 159 NB :=
  (chkN_sound [] sk_nil 2 3355456048483 4880202960946560 159 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 3483690037597 5065527124020480 165 NB :=
  (chkN_sound [] sk_nil 2 3483690037597 5065527124020480 165 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 4124859983167 5992147939390080 195 NB :=
  (chkN_sound [] sk_nil 2 4124859983167 5992147939390080 195 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 4253093972281 6177472102464000 201 NB :=
  (chkN_sound [] sk_nil 2 4253093972281 6177472102464000 201 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 4509561950509 6548120428611840 213 NB :=
  (chkN_sound [] sk_nil 2 4509561950509 6548120428611840 213 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 4894263917851 7104092917833600 231 NB :=
  (chkN_sound [] sk_nil 2 4894263917851 7104092917833600 231 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 5920135830763 8586686222424960 279 NB :=
  (chkN_sound [] sk_nil 2 5920135830763 8586686222424960 279 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 6048369819877 8772010385498880 285 NB :=
  (chkN_sound [] sk_nil 2 6048369819877 8772010385498880 285 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 6176603808991 8957334548572800 291 NB :=
  (chkN_sound [] sk_nil 2 6176603808991 8957334548572800 291 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near219 : Good 3 21372331519 30887360512320 33 NB :=
  (good_split (chkN_sound [(2, 3355456048483, 4880202960946560, 159), (2, 3483690037597, 5065527124020480, 165), (2, 4124859983167, 5992147939390080, 195), (2, 4253093972281, 6177472102464000, 201), (2, 4509561950509, 6548120428611840, 213), (2, 4894263917851, 7104092917833600, 231), (2, 5920135830763, 8586686222424960, 279), (2, 6048369819877, 8772010385498880, 285), (2, 6176603808991, 8957334548572800, 291)] (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 sk_nil))))))))) 3 21372331519 30887360512320 33 313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 21372331519 30887360512320 313 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near220 : Good 2 1778456911 2592676051320 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 1789 3509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 3509 5229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 5229 6949 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 6949 8475 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 8475 9487 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 9487 10463 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 10463 11469 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 11469 12469 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 12469 13469 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 13469 14469 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 14469 15445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1778456911 2592676051320 15445 16433 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1778456911 2592676051320 16433 NB (by decide +kernel) rfl (by decide)))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near221 : Good 2 133808974453 194946362505870 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 133808974453 194946362505870 73 1589 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 133808974453 194946362505870 1589 2541 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 133808974453 194946362505870 2541 NB (by decide +kernel) rfl (by decide))))

private theorem near222 : Good 2 2096986507 3050207119200 81 NB :=
  (chkN_sound [] sk_nil 2 2096986507 3050207119200 81 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 182862532237 265863678027270 85 NB :=
  (chkN_sound [] sk_nil 2 182862532237 265863678027270 85 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 2734045699 3965269254960 105 NB :=
  (chkN_sound [] sk_nil 2 2734045699 3965269254960 105 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 338942034277 491197728958170 115 NB :=
  (chkN_sound [] sk_nil 2 338942034277 491197728958170 115 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 3371104891 4880331390720 129 NB :=
  (chkN_sound [] sk_nil 2 3371104891 4880331390720 129 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 455523866413 659340396404070 133 NB :=
  (chkN_sound [] sk_nil 2 455523866413 659340396404070 133 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 4008164083 5795393526480 153 NB :=
  (chkN_sound [] sk_nil 2 4008164083 5795393526480 153 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 4167428881 6024159060420 159 NB :=
  (chkN_sound [] sk_nil 2 4167428881 6024159060420 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near230 : Good 3 26544133 38127588990 39 NB :=
  (good_split (chkN_sound [(2, 1778456911, 2592676051320, 69), (2, 133808974453, 194946362505870, 73), (2, 2096986507, 3050207119200, 81), (2, 182862532237, 265863678027270, 85), (2, 2734045699, 3965269254960, 105), (2, 338942034277, 491197728958170, 115), (2, 3371104891, 4880331390720, 129), (2, 455523866413, 659340396404070, 133), (2, 4008164083, 5795393526480, 153), (2, 4167428881, 6024159060420, 159)] (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 sk_nil)))))))))) 3 26544133 38127588990 39 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 26544133 38127588990 159 NB (by decide +kernel) rfl (by decide)))

private theorem near231 : Good 2 5487176629627 7939689131277600 153 NB :=
  (chkN_sound [] sk_nil 2 5487176629627 7939689131277600 153 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 5705210138089 8253097912775400 159 NB :=
  (chkN_sound [] sk_nil 2 5705210138089 8253097912775400 159 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 5923243646551 8566506694273200 165 NB :=
  (chkN_sound [] sk_nil 2 5923243646551 8566506694273200 165 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 7231444697323 10446959383260000 201 NB :=
  (chkN_sound [] sk_nil 2 7231444697323 10446959383260000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near235 : Good 3 36338918077 52234796916300 39 NB :=
  (good_split (chkN_sound [(2, 5487176629627, 7939689131277600, 153), (2, 5705210138089, 8253097912775400, 159), (2, 5923243646551, 8566506694273200, 165), (2, 7231444697323, 10446959383260000, 201)] (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 sk_nil)))) 3 36338918077 52234796916300 39 211 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 36338918077 52234796916300 211 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near236 : Good 2 73563836269 107184679511730 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 73563836269 107184679511730 63 1659 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73563836269 107184679511730 1659 2649 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 73563836269 107184679511730 2649 NB (by decide +kernel) rfl (by decide))))

private theorem near237 : Good 2 80799623443 117557390432220 69 NB :=
  (chkN_sound [] sk_nil 2 80799623443 117557390432220 69 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 95271197791 138302812273200 81 NB :=
  (chkN_sound [] sk_nil 2 95271197791 138302812273200 81 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 9552445034209 13849297864007565 91 NB :=
  (chkN_sound [] sk_nil 2 9552445034209 13849297864007565 91 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 12302044160329 17811673435634745 103 NB :=
  (chkN_sound [] sk_nil 2 12302044160329 17811673435634745 103 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 124214346487 179793655955160 105 NB :=
  (chkN_sound [] sk_nil 2 124214346487 179793655955160 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 3 1205964529 1728785153415 43 NB :=
  (good_split (chkN_sound [(2, 73563836269, 107184679511730, 63), (2, 80799623443, 117557390432220, 69), (2, 95271197791, 138302812273200, 81), (2, 9552445034209, 13849297864007565, 91), (2, 12302044160329, 17811673435634745, 103), (2, 124214346487, 179793655955160, 105)] (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 sk_nil)))))) 3 1205964529 1728785153415 43 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1205964529 1728785153415 105 NB (by decide +kernel) rfl (by decide)))

private theorem near243 : Good 2 115687223113 167578780471890 75 NB :=
  (chkN_sound [] sk_nil 2 115687223113 167578780471890 75 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 125195761999 181166249158800 81 NB :=
  (chkN_sound [] sk_nil 2 125195761999 181166249158800 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near245 : Good 3 1584756481 2264578114485 49 NB :=
  (good_split (chkN_sound [(2, 115687223113, 167578780471890, 75), (2, 125195761999, 181166249158800, 81)] (sk_cons near243 (sk_cons near244 sk_nil)) 3 1584756481 2264578114485 49 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1584756481 2264578114485 85 NB (by decide +kernel) rfl (by decide)))

private theorem near246 : Good 3 2497300729 3552889279305 61 NB :=
  (chkN_sound [] sk_nil 3 2497300729 3552889279305 61 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 446415641749 640930791067530 103 NB :=
  (chkN_sound [] sk_nil 2 446415641749 640930791067530 103 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 4507480747 6469649837040 105 NB :=
  (chkN_sound [] sk_nil 2 4507480747 6469649837040 105 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 47819863244923 68642984770994400 105 NB :=
  (chkN_sound [] sk_nil 2 47819863244923 68642984770994400 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near250 : Good 3 43761949 62208171510 63 NB :=
  (good_split (chkN_sound [(2, 446415641749, 640930791067530, 103), (2, 4507480747, 6469649837040, 105), (2, 47819863244923, 68642984770994400, 105)] (sk_cons near247 (sk_cons near248 (sk_cons near249 sk_nil))) 3 43761949 62208171510 63 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 43761949 62208171510 113 NB (by decide +kernel) rfl (by decide)))

private theorem near251 : Good 3 48066403 68228317140 69 NB :=
  (chkN_sound [] sk_nil 3 48066403 68228317140 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near252 : Good 4 717409 1003357605 17 NB :=
  (good_split (chkN_sound [(3, 603340969, 873924473955, 31), (3, 22239679, 32107443360, 33), (3, 21372331519, 30887360512320, 33), (3, 26544133, 38127588990, 39), (3, 36338918077, 52234796916300, 39), (3, 1205964529, 1728785153415, 43), (3, 1584756481, 2264578114485, 49), (3, 2497300729, 3552889279305, 61), (3, 43761949, 62208171510, 63), (3, 48066403, 68228317140, 69)] (sk_cons near192 (sk_cons near209 (sk_cons near219 (sk_cons near230 (sk_cons near235 (sk_cons near242 (sk_cons near245 (sk_cons near246 (sk_cons near250 (sk_cons near251 sk_nil)))))))))) 4 717409 1003357605 17 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 717409 1003357605 69 NB (by decide +kernel) rfl (by decide)))

private theorem near253 : Good 3 73004257249 105745512518607 31 NB :=
  (chkN_sound [] sk_nil 3 73004257249 105745512518607 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near254 : Good 2 277173119377 404042555294976 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 277173119377 404042555294976 105 1825 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 277173119377 404042555294976 1825 NB (by decide +kernel) rfl (by decide)))

private theorem near255 : Good 2 341757147193 497283144978432 129 NB :=
  (chkN_sound [] sk_nil 2 341757147193 497283144978432 129 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 438633188917 637144029503616 165 NB :=
  (chkN_sound [] sk_nil 2 438633188917 637144029503616 165 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 519363223687 753694766607936 195 NB :=
  (chkN_sound [] sk_nil 2 519363223687 753694766607936 195 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 535509230641 777004914028800 201 NB :=
  (chkN_sound [] sk_nil 2 535509230641 777004914028800 201 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 567801244549 823625208870528 213 NB :=
  (chkN_sound [] sk_nil 2 567801244549 823625208870528 213 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 616239265411 893555651133120 231 NB :=
  (chkN_sound [] sk_nil 2 616239265411 893555651133120 231 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 729261314089 1056726683079168 273 NB :=
  (chkN_sound [] sk_nil 2 729261314089 1056726683079168 273 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 745407321043 1080036830500032 279 NB :=
  (chkN_sound [] sk_nil 2 745407321043 1080036830500032 279 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 761553327997 1103346977920896 285 NB :=
  (chkN_sound [] sk_nil 2 761553327997 1103346977920896 285 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 3 2691001159 3885024570144 33 NB :=
  (good_split (chkN_sound [(2, 277173119377, 404042555294976, 105), (2, 341757147193, 497283144978432, 129), (2, 438633188917, 637144029503616, 165), (2, 519363223687, 753694766607936, 195), (2, 535509230641, 777004914028800, 201), (2, 567801244549, 823625208870528, 213), (2, 616239265411, 893555651133120, 231), (2, 729261314089, 1056726683079168, 273), (2, 745407321043, 1080036830500032, 279), (2, 761553327997, 1103346977920896, 285)] (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 sk_nil)))))))))) 3 2691001159 3885024570144 33 285 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2691001159 3885024570144 285 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near265 : Good 2 215193286231 313715734039128 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 215193286231 313715734039128 69 1789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 215193286231 313715734039128 1789 NB (by decide +kernel) rfl (by decide)))

private theorem near266 : Good 2 253735367347 369077334163680 81 NB :=
  (chkN_sound [] sk_nil 2 253735367347 369077334163680 81 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 504258894601 728927734973268 159 NB :=
  (chkN_sound [] sk_nil 2 504258894601 728927734973268 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near268 : Good 3 3211840093 4613466677046 39 NB :=
  (good_split (chkN_sound [(2, 215193286231, 313715734039128, 69), (2, 253735367347, 369077334163680, 81), (2, 504258894601, 728927734973268, 159)] (sk_cons near265 (sk_cons near266 (sk_cons near267 sk_nil))) 3 3211840093 4613466677046 39 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3211840093 4613466677046 159 NB (by decide +kernel) rfl (by decide)))

private theorem near269 : Good 2 18532056917143 26775589337432448 129 NB :=
  (chkN_sound [] sk_nil 2 18532056917143 26775589337432448 129 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 22034177909359 31796012338201032 153 NB :=
  (chkN_sound [] sk_nil 2 22034177909359 31796012338201032 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near271 : Good 3 145921708009 209184291698691 43 NB :=
  (good_split (chkN_sound [(2, 18532056917143, 26775589337432448, 129), (2, 22034177909359, 31796012338201032, 153)] (sk_cons near269 (sk_cons near270 sk_nil)) 3 145921708009 209184291698691 43 171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 145921708009 209184291698691 171 NB (by decide +kernel) rfl (by decide)))

private theorem near272 : Good 3 191755534201 274015639212969 49 NB :=
  (chkN_sound [] sk_nil 3 191755534201 274015639212969 49 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 3 302173388209 429902250089997 61 NB :=
  (chkN_sound [] sk_nil 3 302173388209 429902250089997 61 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 3 5295195829 7527235104654 63 NB :=
  (chkN_sound [] sk_nil 3 5295195829 7527235104654 63 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 4 86806489 121407017817 17 NB :=
  (chkN_sound [(3, 73004257249, 105745512518607, 31), (3, 2691001159, 3885024570144, 33), (3, 3211840093, 4613466677046, 39), (3, 145921708009, 209184291698691, 43), (3, 191755534201, 274015639212969, 49), (3, 302173388209, 429902250089997, 61), (3, 5295195829, 7527235104654, 63)] (sk_cons near253 (sk_cons near264 (sk_cons near268 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 sk_nil))))))) 4 86806489 121407017817 17 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 4 1270933805449 1777520239067361 17 NB :=
  (chkN_sound [] sk_nil 4 1270933805449 1777520239067361 17 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 381158273573 555630915004800 363 NB :=
  (chkN_sound [] sk_nil 2 381158273573 555630915004800 363 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 400163395247 583258971552000 381 NB :=
  (chkN_sound [] sk_nil 2 400163395247 583258971552000 381 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 419168516921 610887028099200 399 NB :=
  (chkN_sound [] sk_nil 2 419168516921 610887028099200 399 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 431838598037 629305732464000 411 NB :=
  (chkN_sound [] sk_nil 2 431838598037 629305732464000 411 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 444508679153 647724436828800 423 NB :=
  (chkN_sound [] sk_nil 2 444508679153 647724436828800 423 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 482518922501 702980549923200 459 NB :=
  (chkN_sound [] sk_nil 2 482518922501 702980549923200 459 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 488853963059 712189902105600 465 NB :=
  (chkN_sound [] sk_nil 2 488853963059 712189902105600 465 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 514194125291 749027310835200 489 NB :=
  (chkN_sound [] sk_nil 2 514194125291 749027310835200 489 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 520529165849 758236663017600 495 NB :=
  (chkN_sound [] sk_nil 2 520529165849 758236663017600 495 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 526864206407 767446015200000 501 NB :=
  (chkN_sound [] sk_nil 2 526864206407 767446015200000 501 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 552204368639 804283423929600 525 NB :=
  (chkN_sound [] sk_nil 2 552204368639 804283423929600 525 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 558539409197 813492776112000 531 NB :=
  (chkN_sound [] sk_nil 2 558539409197 813492776112000 531 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 571209490313 831911480476800 543 NB :=
  (chkN_sound [] sk_nil 2 571209490313 831911480476800 543 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 577544530871 841120832659200 549 NB :=
  (chkN_sound [] sk_nil 2 577544530871 841120832659200 549 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 609219733661 887167593571200 579 NB :=
  (chkN_sound [] sk_nil 2 609219733661 887167593571200 579 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 621889814777 905586297936000 591 NB :=
  (chkN_sound [] sk_nil 2 621889814777 905586297936000 591 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 640894936451 933214354483200 609 NB :=
  (chkN_sound [] sk_nil 2 640894936451 933214354483200 609 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 647229977009 942423706665600 615 NB :=
  (chkN_sound [] sk_nil 2 647229977009 942423706665600 615 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 653565017567 951633058848000 621 NB :=
  (chkN_sound [] sk_nil 2 653565017567 951633058848000 621 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 666235098683 970051763212800 633 NB :=
  (chkN_sound [] sk_nil 2 666235098683 970051763212800 633 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 697910301473 1016098524124800 663 NB :=
  (chkN_sound [] sk_nil 2 697910301473 1016098524124800 663 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 704245342031 1025307876307200 669 NB :=
  (chkN_sound [] sk_nil 2 704245342031 1025307876307200 669 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 710580382589 1034517228489600 675 NB :=
  (chkN_sound [] sk_nil 2 710580382589 1034517228489600 675 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 729585504263 1062145285036800 693 NB :=
  (chkN_sound [] sk_nil 2 729585504263 1062145285036800 693 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 735920544821 1071354637219200 699 NB :=
  (chkN_sound [] sk_nil 2 735920544821 1071354637219200 699 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 748590625937 1089773341584000 711 NB :=
  (chkN_sound [] sk_nil 2 748590625937 1089773341584000 711 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 773930788169 1126610750313600 735 NB :=
  (chkN_sound [] sk_nil 2 773930788169 1126610750313600 735 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 780265828727 1135820102496000 741 NB :=
  (chkN_sound [] sk_nil 2 780265828727 1135820102496000 741 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 792935909843 1154238806860800 753 NB :=
  (chkN_sound [] sk_nil 2 792935909843 1154238806860800 753 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 830946153191 1209494919955200 789 NB :=
  (chkN_sound [] sk_nil 2 830946153191 1209494919955200 789 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 868956396539 1264751033049600 825 NB :=
  (chkN_sound [] sk_nil 2 868956396539 1264751033049600 825 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 875291437097 1273960385232000 831 NB :=
  (chkN_sound [] sk_nil 2 875291437097 1273960385232000 831 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 887961518213 1292379089596800 843 NB :=
  (chkN_sound [] sk_nil 2 887961518213 1292379089596800 843 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 906966639887 1320007146144000 861 NB :=
  (chkN_sound [] sk_nil 2 906966639887 1320007146144000 861 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 925971761561 1347635202691200 879 NB :=
  (chkN_sound [] sk_nil 2 925971761561 1347635202691200 879 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near312 : Good 3 1055840093 1534892030400 25 NB :=
  (good_split (chkN_sound [(2, 381158273573, 555630915004800, 363), (2, 400163395247, 583258971552000, 381), (2, 419168516921, 610887028099200, 399), (2, 431838598037, 629305732464000, 411), (2, 444508679153, 647724436828800, 423), (2, 482518922501, 702980549923200, 459), (2, 488853963059, 712189902105600, 465), (2, 514194125291, 749027310835200, 489), (2, 520529165849, 758236663017600, 495), (2, 526864206407, 767446015200000, 501)] (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 sk_nil)))))))))) 3 1055840093 1534892030400 25 501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 552204368639, 804283423929600, 525), (2, 558539409197, 813492776112000, 531), (2, 571209490313, 831911480476800, 543), (2, 577544530871, 841120832659200, 549), (2, 609219733661, 887167593571200, 579), (2, 621889814777, 905586297936000, 591), (2, 640894936451, 933214354483200, 609), (2, 647229977009, 942423706665600, 615), (2, 653565017567, 951633058848000, 621), (2, 666235098683, 970051763212800, 633)] (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 sk_nil)))))))))) 3 1055840093 1534892030400 501 633 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 697910301473, 1016098524124800, 663), (2, 704245342031, 1025307876307200, 669), (2, 710580382589, 1034517228489600, 675), (2, 729585504263, 1062145285036800, 693), (2, 735920544821, 1071354637219200, 699), (2, 748590625937, 1089773341584000, 711), (2, 773930788169, 1126610750313600, 735), (2, 780265828727, 1135820102496000, 741), (2, 792935909843, 1154238806860800, 753), (2, 830946153191, 1209494919955200, 789)] (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 sk_nil)))))))))) 3 1055840093 1534892030400 633 789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 868956396539, 1264751033049600, 825), (2, 875291437097, 1273960385232000, 831), (2, 887961518213, 1292379089596800, 843), (2, 906966639887, 1320007146144000, 861), (2, 925971761561, 1347635202691200, 879)] (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 sk_nil))))) 3 1055840093 1534892030400 789 899 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1055840093 1534892030400 899 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near313 : Good 2 21859437677 31863921211200 85 NB :=
  (good_split (chkN_sound [] sk_nil 2 21859437677 31863921211200 85 1805 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 21859437677 31863921211200 1805 3525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 21859437677 31863921211200 3525 4935 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 21859437677 31863921211200 4935 5911 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 21859437677 31863921211200 5911 6875 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 21859437677 31863921211200 6875 7839 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 21859437677 31863921211200 7839 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near314 : Good 2 25134069653 36607180958400 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 25134069653 36607180958400 91 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25134069653 36607180958400 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near315 : Good 2 32368721693 47080737163200 103 NB :=
  (chkN_sound [] sk_nil 2 32368721693 47080737163200 103 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 326828579 475239897600 105 NB :=
  (chkN_sound [] sk_nil 2 326828579 475239897600 105 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 402982811 584910643200 129 NB :=
  (chkN_sound [] sk_nil 2 402982811 584910643200 129 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 6499709758619 9434608674816000 129 NB :=
  (chkN_sound [] sk_nil 2 6499709758619 9434608674816000 129 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 54453448973 79022341819200 133 NB :=
  (chkN_sound [] sk_nil 2 54453448973 79022341819200 133 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 479137043 694581388800 153 NB :=
  (chkN_sound [] sk_nil 2 479137043 694581388800 153 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 10924803717443 15837844827417600 153 NB :=
  (chkN_sound [] sk_nil 2 10924803717443 15837844827417600 153 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 498175601 721999075200 159 NB :=
  (chkN_sound [] sk_nil 2 498175601 721999075200 159 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 631445507 913922880000 201 NB :=
  (chkN_sound [] sk_nil 2 631445507 913922880000 201 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 25005873522707 36193173893760000 201 NB :=
  (chkN_sound [] sk_nil 2 25005873522707 36193173893760000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near325 : Good 3 3173093 4569614400 31 NB :=
  (good_split (chkN_sound [(2, 21859437677, 31863921211200, 85), (2, 25134069653, 36607180958400, 91), (2, 32368721693, 47080737163200, 103), (2, 326828579, 475239897600, 105), (2, 402982811, 584910643200, 129), (2, 6499709758619, 9434608674816000, 129), (2, 54453448973, 79022341819200, 133), (2, 479137043, 694581388800, 153), (2, 10924803717443, 15837844827417600, 153), (2, 498175601, 721999075200, 159)] (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 sk_nil)))))))))) 3 3173093 4569614400 31 159 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 631445507, 913922880000, 201), (2, 25005873522707, 36193173893760000, 201)] (sk_cons near323 (sk_cons near324 sk_nil)) 3 3173093 4569614400 159 209 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3173093 4569614400 209 NB (by decide +kernel) rfl (by decide))))

private theorem near326 : Good 2 274862834939 399693122649600 105 NB :=
  (chkN_sound [] sk_nil 2 274862834939 399693122649600 105 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 418965680441 607226090179200 159 NB :=
  (chkN_sound [] sk_nil 2 418965680441 607226090179200 159 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 434977107719 630285308793600 165 NB :=
  (chkN_sound [] sk_nil 2 434977107719 630285308793600 165 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 531045671387 768640620480000 201 NB :=
  (chkN_sound [] sk_nil 2 531045671387 768640620480000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near330 : Good 3 2668571213 3843203102400 31 NB :=
  (good_split (chkN_sound [(2, 274862834939, 399693122649600, 105), (2, 418965680441, 607226090179200, 159), (2, 434977107719, 630285308793600, 165), (2, 531045671387, 768640620480000, 201)] (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 sk_nil)))) 3 2668571213 3843203102400 31 205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2668571213 3843203102400 205 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near331 : Good 2 7836521 11416166400 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 7836521 11416166400 69 1449 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7836521 11416166400 1449 2149 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7836521 11416166400 2149 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near332 : Good 2 35178142769 51258587136000 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 35178142769 51258587136000 69 1717 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35178142769 51258587136000 1717 2705 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35178142769 51258587136000 2705 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near333 : Good 2 589610483 858394982400 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 589610483 858394982400 73 1125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 589610483 858394982400 1125 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near334 : Good 2 8538299 12423475200 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 8538299 12423475200 75 945 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8538299 12423475200 945 NB (by decide +kernel) rfl (by decide)))

private theorem near335 : Good 2 45500595371 66217122816000 75 NB :=
  (chkN_sound [] sk_nil 2 45500595371 66217122816000 75 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 9240077 13430784000 81 NB :=
  (chkN_sound [] sk_nil 2 9240077 13430784000 81 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 57667320557 83834953728000 81 NB :=
  (chkN_sound [] sk_nil 2 57667320557 83834953728000 81 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 4555718324003 6622961512396800 81 NB :=
  (chkN_sound [] sk_nil 2 4555718324003 6622961512396800 81 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 805758107 1170660710400 85 NB :=
  (chkN_sound [] sk_nil 2 805758107 1170660710400 85 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 5550867599123 8064695736268800 85 NB :=
  (chkN_sound [] sk_nil 2 5550867599123 8064695736268800 85 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 12047189 17460019200 105 NB :=
  (chkN_sound [] sk_nil 2 12047189 17460019200 105 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 127808628101 185250803712000 105 NB :=
  (chkN_sound [] sk_nil 2 127808628101 185250803712000 105 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 15331463371763 22213878941644800 109 NB :=
  (chkN_sound [] sk_nil 2 15331463371763 22213878941644800 109 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 34445594259923 49822383876864000 133 NB :=
  (chkN_sound [] sk_nil 2 34445594259923 49822383876864000 133 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 57649238194163 83306905834444800 151 NB :=
  (chkN_sound [] sk_nil 2 57649238194163 83306905834444800 151 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 17661413 25518489600 153 NB :=
  (chkN_sound [] sk_nil 2 17661413 25518489600 153 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 402697877813 581872599859200 153 NB :=
  (chkN_sound [] sk_nil 2 402697877813 581872599859200 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near348 : Good 3 116963 167884800 33 NB :=
  (good_split (chkN_sound [(2, 7836521, 11416166400, 69), (2, 35178142769, 51258587136000, 69), (2, 589610483, 858394982400, 73), (2, 8538299, 12423475200, 75), (2, 45500595371, 66217122816000, 75), (2, 9240077, 13430784000, 81), (2, 57667320557, 83834953728000, 81), (2, 4555718324003, 6622961512396800, 81), (2, 805758107, 1170660710400, 85), (2, 5550867599123, 8064695736268800, 85)] (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 sk_nil)))))))))) 3 116963 167884800 33 85 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 12047189, 17460019200, 105), (2, 127808628101, 185250803712000, 105), (2, 15331463371763, 22213878941644800, 109)] (sk_cons near341 (sk_cons near342 (sk_cons near343 sk_nil))) 3 116963 167884800 85 111 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 34445594259923, 49822383876864000, 133), (2, 57649238194163, 83306905834444800, 151), (2, 17661413, 25518489600, 153), (2, 402697877813, 581872599859200, 153)] (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 sk_nil)))) 3 116963 167884800 111 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 116963 167884800 153 NB (by decide +kernel) rfl (by decide)))))

private theorem near349 : Good 2 566615674163 825775973068800 73 NB :=
  (chkN_sound [] sk_nil 2 566615674163 825775973068800 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near350 : Good 2 8205305339 11951383142400 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 8205305339 11951383142400 75 1447 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8205305339 11951383142400 1447 NB (by decide +kernel) rfl (by decide)))

private theorem near351 : Good 2 8879713997 12920414208000 81 NB :=
  (chkN_sound [] sk_nil 2 8879713997 12920414208000 81 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 774333540827 1126175603404800 85 NB :=
  (chkN_sound [] sk_nil 2 774333540827 1126175603404800 85 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 11577348629 16796538470400 105 NB :=
  (chkN_sound [] sk_nil 2 11577348629 16796538470400 105 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 1435254025667 2080671203020800 115 NB :=
  (chkN_sound [] sk_nil 2 1435254025667 2080671203020800 115 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 14274983261 20672662732800 129 NB :=
  (chkN_sound [] sk_nil 2 14274983261 20672662732800 129 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 1928921163323 2792909036236800 133 NB :=
  (chkN_sound [] sk_nil 2 1928921163323 2792909036236800 133 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 16972617893 24548786995200 153 NB :=
  (chkN_sound [] sk_nil 2 16972617893 24548786995200 153 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 17647026551 25517818060800 159 NB :=
  (chkN_sound [] sk_nil 2 17647026551 25517818060800 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near359 : Good 3 112401443 161505177600 33 NB :=
  (good_split (chkN_sound [(2, 566615674163, 825775973068800, 73), (2, 8205305339, 11951383142400, 75), (2, 8879713997, 12920414208000, 81), (2, 774333540827, 1126175603404800, 85), (2, 11577348629, 16796538470400, 105), (2, 1435254025667, 2080671203020800, 115), (2, 14274983261, 20672662732800, 129), (2, 1928921163323, 2792909036236800, 133), (2, 16972617893, 24548786995200, 153), (2, 17647026551, 25517818060800, 159)] (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 sk_nil)))))))))) 3 112401443 161505177600 33 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 112401443 161505177600 159 NB (by decide +kernel) rfl (by decide)))

private theorem near360 : Good 2 485951081 705945091200 61 NB :=
  (chkN_sound [] sk_nil 2 485951081 705945091200 61 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 1932893249441 2806357017936000 63 NB :=
  (chkN_sound [] sk_nil 2 1932893249441 2806357017936000 63 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 9353267 13556697600 69 NB :=
  (chkN_sound [] sk_nil 2 9353267 13556697600 69 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 41986815563 60869572224000 69 NB :=
  (chkN_sound [] sk_nil 2 41986815563 60869572224000 69 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 2813116642721 4078261538371200 69 NB :=
  (chkN_sound [] sk_nil 2 2813116642721 4078261538371200 69 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 703728641 1019344041600 73 NB :=
  (chkN_sound [] sk_nil 2 703728641 1019344041600 73 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 3964422841841 5740197033475200 75 NB :=
  (chkN_sound [] sk_nil 2 3964422841841 5740197033475200 75 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 11028479 15949056000 81 NB :=
  (chkN_sound [] sk_nil 2 11028479 15949056000 81 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 68828737439 99554007552000 81 NB :=
  (chkN_sound [] sk_nil 2 68828737439 99554007552000 81 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 5437470257681 7864766795971200 81 NB :=
  (chkN_sound [] sk_nil 2 5437470257681 7864766795971200 81 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 14378903 20733772800 105 NB :=
  (chkN_sound [] sk_nil 2 14378903 20733772800 105 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 152545781927 219985329408000 105 NB :=
  (chkN_sound [] sk_nil 2 152545781927 219985329408000 105 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 19705820433761 28402314372739200 111 NB :=
  (chkN_sound [] sk_nil 2 19705820433761 28402314372739200 111 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 1782565169 2568396105600 115 NB :=
  (chkN_sound [] sk_nil 2 1782565169 2568396105600 115 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 17729327 25518489600 129 NB :=
  (chkN_sound [] sk_nil 2 17729327 25518489600 129 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 285956315183 411613237248000 129 NB :=
  (chkN_sound [] sk_nil 2 285956315183 411613237248000 129 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 36316452028241 52274881329859200 129 NB :=
  (chkN_sound [] sk_nil 2 36316452028241 52274881329859200 129 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 2395692761 3447587817600 133 NB :=
  (chkN_sound [] sk_nil 2 2395692761 3447587817600 133 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 41112483471521 59164080853776000 133 NB :=
  (chkN_sound [] sk_nil 2 41112483471521 59164080853776000 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near379 : Good 3 139601 199363200 39 NB :=
  (good_split (chkN_sound [(2, 485951081, 705945091200, 61), (2, 1932893249441, 2806357017936000, 63), (2, 9353267, 13556697600, 69), (2, 41986815563, 60869572224000, 69), (2, 2813116642721, 4078261538371200, 69), (2, 703728641, 1019344041600, 73), (2, 3964422841841, 5740197033475200, 75), (2, 11028479, 15949056000, 81), (2, 68828737439, 99554007552000, 81), (2, 5437470257681, 7864766795971200, 81)] (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 sk_nil)))))))))) 3 139601 199363200 39 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 14378903, 20733772800, 105), (2, 152545781927, 219985329408000, 105), (2, 19705820433761, 28402314372739200, 111), (2, 1782565169, 2568396105600, 115), (2, 17729327, 25518489600, 129), (2, 285956315183, 411613237248000, 129), (2, 36316452028241, 52274881329859200, 129), (2, 2395692761, 3447587817600, 133), (2, 41112483471521, 59164080853776000, 133)] (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 sk_nil))))))))) 3 139601 199363200 81 NB (by decide +kernel) rfl (by decide)))

private theorem near380 : Good 2 665267029889 967144774944000 61 NB :=
  (chkN_sound [] sk_nil 2 665267029889 967144774944000 61 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 963404509529 1396501336992000 73 NB :=
  (chkN_sound [] sk_nil 2 963404509529 1396501336992000 73 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 15097987751 21850206720000 81 NB :=
  (chkN_sound [] sk_nil 2 15097987751 21850206720000 81 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 1316582754641 1904518643232000 85 NB :=
  (chkN_sound [] sk_nil 2 1316582754641 1904518643232000 85 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 1513812164249 2188025075424000 91 NB :=
  (chkN_sound [] sk_nil 2 1513812164249 2188025075424000 91 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 1949551557569 2814033497952000 103 NB :=
  (chkN_sound [] sk_nil 2 1949551557569 2814033497952000 103 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 19684718207 28405268736000 105 NB :=
  (chkN_sound [] sk_nil 2 19684718207 28405268736000 105 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 2440331716361 3518702664672000 115 NB :=
  (chkN_sound [] sk_nil 2 2440331716361 3518702664672000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near388 : Good 3 191113769 273127584000 39 NB :=
  (good_split (chkN_sound [(2, 665267029889, 967144774944000, 61), (2, 963404509529, 1396501336992000, 73), (2, 15097987751, 21850206720000, 81), (2, 1316582754641, 1904518643232000, 85), (2, 1513812164249, 2188025075424000, 91), (2, 1949551557569, 2814033497952000, 103), (2, 19684718207, 28405268736000, 105), (2, 2440331716361, 3518702664672000, 115)] (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 sk_nil)))))))) 3 191113769 273127584000 39 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 191113769 273127584000 125 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near389 : Good 2 14010390317 20402258030400 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 14010390317 20402258030400 49 1337 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14010390317 20402258030400 1337 NB (by decide +kernel) rfl (by decide)))

private theorem near390 : Good 2 424941671 614689209600 69 NB :=
  (chkN_sound [] sk_nil 2 424941671 614689209600 69 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 1907563161119 2759954551104000 69 NB :=
  (chkN_sound [] sk_nil 2 1907563161119 2759954551104000 69 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 31972103933 46219204833600 73 NB :=
  (chkN_sound [] sk_nil 2 31972103933 46219204833600 73 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 462996149 668926492800 75 NB :=
  (chkN_sound [] sk_nil 2 462996149 668926492800 75 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 501050627 723163776000 81 NB :=
  (chkN_sound [] sk_nil 2 501050627 723163776000 81 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 3127056963107 4513988289792000 81 NB :=
  (chkN_sound [] sk_nil 2 3127056963107 4513988289792000 81 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 43692883157 63032762625600 85 NB :=
  (chkN_sound [] sk_nil 2 43692883157 63032762625600 85 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 50238253373 72415812619200 91 NB :=
  (chkN_sound [] sk_nil 2 50238253373 72415812619200 91 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 64698955013 93134454801600 103 NB :=
  (chkN_sound [] sk_nil 2 64698955013 93134454801600 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near399 : Good 3 6342413 9039547200 43 NB :=
  (good_split (chkN_sound [(2, 14010390317, 20402258030400, 49), (2, 424941671, 614689209600, 69), (2, 1907563161119, 2759954551104000, 69), (2, 31972103933, 46219204833600, 73), (2, 462996149, 668926492800, 75), (2, 501050627, 723163776000, 81), (2, 3127056963107, 4513988289792000, 81), (2, 43692883157, 63032762625600, 85), (2, 50238253373, 72415812619200, 91), (2, 64698955013, 93134454801600, 103)] (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 sk_nil)))))))))) 3 6342413 9039547200 43 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6342413 9039547200 103 NB (by decide +kernel) rfl (by decide)))

private theorem near400 : Good 2 1098144414059 1580352715968000 105 NB :=
  (chkN_sound [] sk_nil 2 1098144414059 1580352715968000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near401 : Good 3 10661596253 15195699192000 43 NB :=
  (good_split (chkN_sound [(2, 1098144414059, 1580352715968000, 105)] (sk_cons near400 sk_nil) 3 10661596253 15195699192000 43 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10661596253 15195699192000 105 NB (by decide +kernel) rfl (by decide)))

private theorem near402 : Good 3 12899136173 18363454526400 45 NB :=
  (chkN_sound [] sk_nil 3 12899136173 18363454526400 45 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 4109261648723 5912984080128000 81 NB :=
  (chkN_sound [] sk_nil 2 4109261648723 5912984080128000 81 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 57416763173 82568163230400 85 NB :=
  (chkN_sound [] sk_nil 2 57416763173 82568163230400 85 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 66018025997 94859250772800 91 NB :=
  (chkN_sound [] sk_nil 2 66018025997 94859250772800 91 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 85020815957 121999108814400 103 NB :=
  (chkN_sound [] sk_nil 2 85020815957 121999108814400 103 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 9107395466939 13065970749312000 105 NB :=
  (chkN_sound [] sk_nil 2 9107395466939 13065970749312000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near408 : Good 3 8334557 11841124800 49 NB :=
  (good_split (chkN_sound [(2, 4109261648723, 5912984080128000, 81), (2, 57416763173, 82568163230400, 85), (2, 66018025997, 94859250772800, 91), (2, 85020815957, 121999108814400, 103), (2, 9107395466939, 13065970749312000, 105)] (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 sk_nil))))) 3 8334557 11841124800 49 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8334557 11841124800 113 NB (by decide +kernel) rfl (by decide)))

private theorem near409 : Good 3 13133813 18577502400 61 NB :=
  (chkN_sound [] sk_nil 3 13133813 18577502400 61 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 3 230153 325276800 63 NB :=
  (chkN_sound [] sk_nil 3 230153 325276800 63 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 3 1134778799 1601830848000 69 NB :=
  (chkN_sound [] sk_nil 3 1134778799 1601830848000 69 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 3 19019693 26824843200 73 NB :=
  (chkN_sound [] sk_nil 3 19019693 26824843200 73 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 3 275429 388233600 75 NB :=
  (chkN_sound [] sk_nil 3 275429 388233600 75 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 3 146958655613 206967547262400 81 NB :=
  (chkN_sound [] sk_nil 3 146958655613 206967547262400 81 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 3 179060245133 252021741758400 85 NB :=
  (chkN_sound [] sk_nil 3 179060245133 252021741758400 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near416 : Good 4 3773 5246400 17 NB :=
  (good_split (chkN_sound [(3, 1055840093, 1534892030400, 25), (3, 3173093, 4569614400, 31), (3, 2668571213, 3843203102400, 31), (3, 116963, 167884800, 33), (3, 112401443, 161505177600, 33), (3, 139601, 199363200, 39), (3, 191113769, 273127584000, 39), (3, 6342413, 9039547200, 43), (3, 10661596253, 15195699192000, 43), (3, 12899136173, 18363454526400, 45)] (sk_cons near312 (sk_cons near325 (sk_cons near330 (sk_cons near348 (sk_cons near359 (sk_cons near379 (sk_cons near388 (sk_cons near399 (sk_cons near401 (sk_cons near402 sk_nil)))))))))) 4 3773 5246400 17 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 8334557, 11841124800, 49), (3, 13133813, 18577502400, 61), (3, 230153, 325276800, 63), (3, 1134778799, 1601830848000, 69), (3, 19019693, 26824843200, 73), (3, 275429, 388233600, 75), (3, 146958655613, 206967547262400, 81), (3, 179060245133, 252021741758400, 85)] (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 sk_nil)))))))) 4 3773 5246400 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near417 : Good 2 104048892563 151638084249600 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 104048892563 151638084249600 273 1993 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 104048892563 151638084249600 1993 3113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 104048892563 151638084249600 3113 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near418 : Good 2 106352558081 154983041990400 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 106352558081 154983041990400 279 1995 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 106352558081 154983041990400 1995 2973 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 106352558081 154983041990400 2973 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near419 : Good 2 108656223599 158327999731200 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 108656223599 158327999731200 285 1861 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 108656223599 158327999731200 1861 2841 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 108656223599 158327999731200 2841 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near420 : Good 2 120174551189 175052788435200 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 120174551189 175052788435200 315 1603 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 120174551189 175052788435200 1603 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near421 : Good 2 127085547743 185087661657600 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 127085547743 185087661657600 333 1549 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 127085547743 185087661657600 1549 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near422 : Good 2 129389213261 188432619398400 339 NB :=
  (good_split (chkN_sound [] sk_nil 2 129389213261 188432619398400 339 1533 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 129389213261 188432619398400 1533 NB (by decide +kernel) rfl (by decide)))

private theorem near423 : Good 2 138603875333 201812450361600 363 NB :=
  (chkN_sound [] sk_nil 2 138603875333 201812450361600 363 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 140907540851 205157408102400 369 NB :=
  (chkN_sound [] sk_nil 2 140907540851 205157408102400 369 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 145514871887 211847323584000 381 NB :=
  (chkN_sound [] sk_nil 2 145514871887 211847323584000 381 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 152425868441 221882196806400 399 NB :=
  (chkN_sound [] sk_nil 2 152425868441 221882196806400 399 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 157033199477 228572112288000 411 NB :=
  (chkN_sound [] sk_nil 2 157033199477 228572112288000 411 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 161640530513 235262027769600 423 NB :=
  (chkN_sound [] sk_nil 2 161640530513 235262027769600 423 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 175462523621 255331774214400 459 NB :=
  (chkN_sound [] sk_nil 2 175462523621 255331774214400 459 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 186980851211 272056562918400 489 NB :=
  (chkN_sound [] sk_nil 2 186980851211 272056562918400 489 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 191588182247 278746478400000 501 NB :=
  (chkN_sound [] sk_nil 2 191588182247 278746478400000 501 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 203106509837 295471267104000 531 NB :=
  (chkN_sound [] sk_nil 2 203106509837 295471267104000 531 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 207713840873 302161182585600 543 NB :=
  (chkN_sound [] sk_nil 2 207713840873 302161182585600 543 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 210017506391 305506140326400 549 NB :=
  (chkN_sound [] sk_nil 2 210017506391 305506140326400 549 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 237661492607 345645633216000 621 NB :=
  (chkN_sound [] sk_nil 2 237661492607 345645633216000 621 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 242268823643 352335548697600 633 NB :=
  (chkN_sound [] sk_nil 2 242268823643 352335548697600 633 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near437 : Good 3 383944253 557492956800 31 NB :=
  (good_split (chkN_sound [(2, 104048892563, 151638084249600, 273), (2, 106352558081, 154983041990400, 279), (2, 108656223599, 158327999731200, 285), (2, 120174551189, 175052788435200, 315), (2, 127085547743, 185087661657600, 333), (2, 129389213261, 188432619398400, 339), (2, 138603875333, 201812450361600, 363), (2, 140907540851, 205157408102400, 369), (2, 145514871887, 211847323584000, 381), (2, 152425868441, 221882196806400, 399)] (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 sk_nil)))))))))) 3 383944253 557492956800 31 399 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 157033199477, 228572112288000, 411), (2, 161640530513, 235262027769600, 423), (2, 175462523621, 255331774214400, 459), (2, 186980851211, 272056562918400, 489), (2, 191588182247, 278746478400000, 501), (2, 203106509837, 295471267104000, 531), (2, 207713840873, 302161182585600, 543), (2, 210017506391, 305506140326400, 549)] (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 sk_nil)))))))) 3 383944253 557492956800 399 575 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 237661492607, 345645633216000, 621), (2, 242268823643, 352335548697600, 633)] (sk_cons near435 (sk_cons near436 sk_nil)) 3 383944253 557492956800 575 643 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 383944253 557492956800 643 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near438 : Good 2 2137030973 3113255731200 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 2137030973 3113255731200 153 1597 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2137030973 3113255731200 1597 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near439 : Good 2 2221946111 3236147404800 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 2221946111 3236147404800 159 1461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2221946111 3236147404800 1461 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near440 : Good 2 2306861249 3359039078400 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 2306861249 3359039078400 165 1383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2306861249 3359039078400 1383 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near441 : Good 2 394699713947 574661947699200 169 NB :=
  (good_split (chkN_sound [] sk_nil 2 394699713947 574661947699200 169 1373 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 394699713947 574661947699200 1373 NB (by decide +kernel) rfl (by decide)))

private theorem near442 : Good 2 423570860867 616568008396800 175 NB :=
  (chkN_sound [] sk_nil 2 423570860867 616568008396800 175 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 2731436939 3973497446400 195 NB :=
  (chkN_sound [] sk_nil 2 2731436939 3973497446400 195 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 549245265107 798939252019200 199 NB :=
  (chkN_sound [] sk_nil 2 549245265107 798939252019200 199 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 2816352077 4096389120000 201 NB :=
  (chkN_sound [] sk_nil 2 2816352077 4096389120000 201 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 2986182353 4342172467200 213 NB :=
  (chkN_sound [] sk_nil 2 2986182353 4342172467200 213 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 3240927767 4710847488000 231 NB :=
  (chkN_sound [] sk_nil 2 3240927767 4710847488000 231 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 934759991627 1358096366899200 259 NB :=
  (chkN_sound [] sk_nil 2 934759991627 1358096366899200 259 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 1024090716803 1487624190873600 271 NB :=
  (chkN_sound [] sk_nil 2 1024090716803 1487624190873600 271 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 3835333733 5571089203200 273 NB :=
  (chkN_sound [] sk_nil 2 3835333733 5571089203200 273 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 3920248871 5693980876800 279 NB :=
  (chkN_sound [] sk_nil 2 3920248871 5693980876800 279 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 4005164009 5816872550400 285 NB :=
  (chkN_sound [] sk_nil 2 4005164009 5816872550400 285 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 4090079147 5939764224000 291 NB :=
  (chkN_sound [] sk_nil 2 4090079147 5939764224000 291 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 1214979947027 1764376239820800 295 NB :=
  (chkN_sound [] sk_nil 2 1214979947027 1764376239820800 295 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 1368846177083 1987424627404800 313 NB :=
  (chkN_sound [] sk_nil 2 1368846177083 1987424627404800 313 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 4429739699 6431330918400 315 NB :=
  (chkN_sound [] sk_nil 2 4429739699 6431330918400 315 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 1476518572067 2143497052876800 325 NB :=
  (chkN_sound [] sk_nil 2 1476518572067 2143497052876800 325 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near458 : Good 3 14152523 20481945600 33 NB :=
  (good_split (chkN_sound [(2, 2137030973, 3113255731200, 153), (2, 2221946111, 3236147404800, 159), (2, 2306861249, 3359039078400, 165), (2, 394699713947, 574661947699200, 169), (2, 423570860867, 616568008396800, 175), (2, 2731436939, 3973497446400, 195), (2, 549245265107, 798939252019200, 199), (2, 2816352077, 4096389120000, 201), (2, 2986182353, 4342172467200, 213), (2, 3240927767, 4710847488000, 231)] (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 sk_nil)))))))))) 3 14152523 20481945600 33 231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 934759991627, 1358096366899200, 259), (2, 1024090716803, 1487624190873600, 271), (2, 3835333733, 5571089203200, 273), (2, 3920248871, 5693980876800, 279), (2, 4005164009, 5816872550400, 285), (2, 4090079147, 5939764224000, 291), (2, 1214979947027, 1764376239820800, 295), (2, 1368846177083, 1987424627404800, 313), (2, 4429739699, 6431330918400, 315), (2, 1476518572067, 2143497052876800, 325)] (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 sk_nil)))))))))) 3 14152523 20481945600 231 325 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14152523 20481945600 325 NB (by decide +kernel) rfl (by decide))))

private theorem near459 : Good 2 2624910898379 3822504543436800 195 NB :=
  (chkN_sound [] sk_nil 2 2624910898379 3822504543436800 195 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 2706514345997 3940726333440000 201 NB :=
  (chkN_sound [] sk_nil 2 2706514345997 3940726333440000 201 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 2869721241233 4177169913446400 213 NB :=
  (chkN_sound [] sk_nil 2 2869721241233 4177169913446400 213 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 3114531584087 4531835283456000 231 NB :=
  (chkN_sound [] sk_nil 2 3114531584087 4531835283456000 231 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 3685755717413 5359387813478400 273 NB :=
  (chkN_sound [] sk_nil 2 3685755717413 5359387813478400 273 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 3767359165031 5477609603481600 279 NB :=
  (chkN_sound [] sk_nil 2 3767359165031 5477609603481600 279 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 3848962612649 5595831393484800 285 NB :=
  (chkN_sound [] sk_nil 2 3848962612649 5595831393484800 285 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 3930566060267 5714053183488000 291 NB :=
  (chkN_sound [] sk_nil 2 3930566060267 5714053183488000 291 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 4256979850739 6186940343500800 315 NB :=
  (chkN_sound [] sk_nil 2 4256979850739 6186940343500800 315 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 4501790193593 6541605713510400 333 NB :=
  (chkN_sound [] sk_nil 2 4501790193593 6541605713510400 333 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near469 : Good 3 13600574603 19703631667200 33 NB :=
  (good_split (chkN_sound [(2, 2624910898379, 3822504543436800, 195), (2, 2706514345997, 3940726333440000, 201), (2, 2869721241233, 4177169913446400, 213), (2, 3114531584087, 4531835283456000, 231), (2, 3685755717413, 5359387813478400, 273), (2, 3767359165031, 5477609603481600, 279), (2, 3848962612649, 5595831393484800, 285), (2, 3930566060267, 5714053183488000, 291), (2, 4256979850739, 6186940343500800, 315), (2, 4501790193593, 6541605713510400, 333)] (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 sk_nil)))))))))) 3 13600574603 19703631667200 33 333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 13600574603 19703631667200 333 441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13600574603 19703631667200 441 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near470 : Good 2 116367065969 169599470419200 85 NB :=
  (good_split (chkN_sound [] sk_nil 2 116367065969 169599470419200 85 1805 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 116367065969 169599470419200 1805 3129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 116367065969 169599470419200 3129 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near471 : Good 2 133799322041 194846028614400 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 133799322041 194846028614400 91 1391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 133799322041 194846028614400 1391 NB (by decide +kernel) rfl (by decide)))

private theorem near472 : Good 2 172312445921 250592764051200 103 NB :=
  (chkN_sound [] sk_nil 2 172312445921 250592764051200 103 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 1739847263 2529520281600 105 NB :=
  (chkN_sound [] sk_nil 2 1739847263 2529520281600 105 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 289878824081 420605713747200 133 NB :=
  (chkN_sound [] sk_nil 2 289878824081 420605713747200 133 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 2550649871 3696991180800 153 NB :=
  (chkN_sound [] sk_nil 2 2550649871 3696991180800 153 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 2652000197 3842925043200 159 NB :=
  (chkN_sound [] sk_nil 2 2652000197 3842925043200 159 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 2753350523 3988858905600 165 NB :=
  (chkN_sound [] sk_nil 2 2753350523 3988858905600 165 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 471093206969 682411062892800 169 NB :=
  (chkN_sound [] sk_nil 2 471093206969 682411062892800 169 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 505552317809 732174509971200 175 NB :=
  (chkN_sound [] sk_nil 2 505552317809 732174509971200 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near480 : Good 3 16891721 24322310400 39 NB :=
  (good_split (chkN_sound [(2, 116367065969, 169599470419200, 85), (2, 133799322041, 194846028614400, 91), (2, 172312445921, 250592764051200, 103), (2, 1739847263, 2529520281600, 105), (2, 289878824081, 420605713747200, 133), (2, 2550649871, 3696991180800, 153), (2, 2652000197, 3842925043200, 159), (2, 2753350523, 3988858905600, 165), (2, 471093206969, 682411062892800, 169), (2, 505552317809, 732174509971200, 175)] (sk_cons near470 (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 (sk_cons near475 (sk_cons near476 (sk_cons near477 (sk_cons near478 (sk_cons near479 sk_nil)))))))))) 3 16891721 24322310400 39 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 16891721 24322310400 175 NB (by decide +kernel) rfl (by decide)))

private theorem near481 : Good 2 2381850903047 3465442785792000 105 NB :=
  (chkN_sound [] sk_nil 2 2381850903047 3465442785792000 105 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 3769336865987 5464736700672000 165 NB :=
  (chkN_sound [] sk_nil 2 3769336865987 5464736700672000 165 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 4601828443751 6664313049600000 201 NB :=
  (chkN_sound [] sk_nil 2 4601828443751 6664313049600000 201 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 4879325636339 7064171832576000 213 NB :=
  (chkN_sound [] sk_nil 2 4879325636339 7064171832576000 213 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 5295571425221 7663960007040000 231 NB :=
  (chkN_sound [] sk_nil 2 5295571425221 7663960007040000 231 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near486 : Good 3 23124766049 33321565248000 39 NB :=
  (good_split (chkN_sound [(2, 2381850903047, 3465442785792000, 105), (2, 3769336865987, 5464736700672000, 165), (2, 4601828443751, 6664313049600000, 201), (2, 4879325636339, 7064171832576000, 213), (2, 5295571425221, 7663960007040000, 231)] (sk_cons near481 (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 sk_nil))))) 3 23124766049 33321565248000 39 255 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 23124766049 33321565248000 255 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near487 : Good 2 56022534029 81609032121600 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 56022534029 81609032121600 75 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 56022534029 81609032121600 1515 NB (by decide +kernel) rfl (by decide)))

private theorem near488 : Good 2 60627125867 88225980672000 81 NB :=
  (chkN_sound [] sk_nil 2 60627125867 88225980672000 81 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 7828573556573 11362403485795200 103 NB :=
  (chkN_sound [] sk_nil 2 7828573556573 11362403485795200 103 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 79045493219 114693774873600 105 NB :=
  (chkN_sound [] sk_nil 2 79045493219 114693774873600 105 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 9799338863237 14207691362467200 115 NB :=
  (chkN_sound [] sk_nil 2 9799338863237 14207691362467200 115 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 97463860571 141161569075200 129 NB :=
  (chkN_sound [] sk_nil 2 97463860571 141161569075200 129 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 13169900088653 19071148547011200 133 NB :=
  (chkN_sound [] sk_nil 2 13169900088653 19071148547011200 133 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 115882227923 167629363276800 153 NB :=
  (chkN_sound [] sk_nil 2 115882227923 167629363276800 153 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 120486819761 174246311827200 159 NB :=
  (chkN_sound [] sk_nil 2 120486819761 174246311827200 159 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 21402910294997 30941954246428800 169 NB :=
  (chkN_sound [] sk_nil 2 21402910294997 30941954246428800 169 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near497 : Good 3 767431973 1102824758400 43 NB :=
  (good_split (chkN_sound [(2, 56022534029, 81609032121600, 75), (2, 60627125867, 88225980672000, 81), (2, 7828573556573, 11362403485795200, 103), (2, 79045493219, 114693774873600, 105), (2, 9799338863237, 14207691362467200, 115), (2, 97463860571, 141161569075200, 129), (2, 13169900088653, 19071148547011200, 133), (2, 115882227923, 167629363276800, 153), (2, 120486819761, 174246311827200, 159), (2, 21402910294997, 30941954246428800, 169)] (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 (sk_cons near492 (sk_cons near493 (sk_cons near494 (sk_cons near495 (sk_cons near496 sk_nil)))))))))) 3 767431973 1102824758400 43 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 767431973 1102824758400 169 NB (by decide +kernel) rfl (by decide)))

private theorem near498 : Good 2 67568253599 98233971340800 69 NB :=
  (chkN_sound [] sk_nil 2 67568253599 98233971340800 69 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 73619141981 106901674694400 75 NB :=
  (chkN_sound [] sk_nil 2 73619141981 106901674694400 75 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 79670030363 115569378048000 81 NB :=
  (chkN_sound [] sk_nil 2 79670030363 115569378048000 81 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 7988181145637 11572828594281600 91 NB :=
  (chkN_sound [] sk_nil 2 7988181145637 11572828594281600 91 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 10287518730797 14883891275356800 103 NB :=
  (chkN_sound [] sk_nil 2 10287518730797 14883891275356800 103 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 2 103873583891 150240191462400 105 NB :=
  (chkN_sound [] sk_nil 2 103873583891 150240191462400 105 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 12877298958293 18611003717404800 115 NB :=
  (chkN_sound [] sk_nil 2 12877298958293 18611003717404800 115 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 128077137419 184911004876800 129 NB :=
  (chkN_sound [] sk_nil 2 128077137419 184911004876800 129 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 17306549253917 24981765682300800 133 NB :=
  (chkN_sound [] sk_nil 2 17306549253917 24981765682300800 133 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 152280690947 219581818291200 153 NB :=
  (chkN_sound [] sk_nil 2 152280690947 219581818291200 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near508 : Good 3 1008481397 1444617225600 49 NB :=
  (good_split (chkN_sound [(2, 67568253599, 98233971340800, 69), (2, 73619141981, 106901674694400, 75), (2, 79670030363, 115569378048000, 81), (2, 7988181145637, 11572828594281600, 91), (2, 10287518730797, 14883891275356800, 103), (2, 103873583891, 150240191462400, 105), (2, 12877298958293, 18611003717404800, 115), (2, 128077137419, 184911004876800, 129), (2, 17306549253917, 24981765682300800, 133), (2, 152280690947, 219581818291200, 153)] (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 (sk_cons near502 (sk_cons near503 (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 sk_nil)))))))))) 3 1008481397 1444617225600 49 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1008481397 1444617225600 153 NB (by decide +kernel) rfl (by decide)))

private theorem near509 : Good 2 16211341195973 23351288881718400 103 NB :=
  (chkN_sound [] sk_nil 2 16211341195973 23351288881718400 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near510 : Good 3 1589191373 2266455292800 61 NB :=
  (good_split (chkN_sound [(2, 16211341195973, 23351288881718400, 103)] (sk_cons near509 sk_nil) 3 1589191373 2266455292800 61 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1589191373 2266455292800 105 NB (by decide +kernel) rfl (by decide)))

private theorem near511 : Good 3 30587711 43524134400 69 NB :=
  (chkN_sound [] sk_nil 3 30587711 43524134400 69 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 3 33326909 47364499200 75 NB :=
  (chkN_sound [] sk_nil 3 33326909 47364499200 75 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 3 177599098061 252452780736000 75 NB :=
  (chkN_sound [] sk_nil 3 177599098061 252452780736000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near514 : Good 4 456533 640060800 17 NB :=
  (good_split (chkN_sound [(3, 383944253, 557492956800, 31), (3, 14152523, 20481945600, 33), (3, 13600574603, 19703631667200, 33), (3, 16891721, 24322310400, 39), (3, 23124766049, 33321565248000, 39), (3, 767431973, 1102824758400, 43), (3, 1008481397, 1444617225600, 49), (3, 1589191373, 2266455292800, 61), (3, 30587711, 43524134400, 69), (3, 33326909, 47364499200, 75), (3, 177599098061, 252452780736000, 75)] (sk_cons near437 (sk_cons near458 (sk_cons near469 (sk_cons near480 (sk_cons near486 (sk_cons near497 (sk_cons near508 (sk_cons near510 (sk_cons near511 (sk_cons near512 (sk_cons near513 sk_nil))))))))))) 4 456533 640060800 17 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 456533 640060800 75 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near515 : Good 2 28107367211 40979236920000 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 28107367211 40979236920000 195 1915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28107367211 40979236920000 1915 3635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28107367211 40979236920000 3635 5355 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28107367211 40979236920000 5355 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near516 : Good 2 28981171373 42246636000000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 28981171373 42246636000000 201 1921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28981171373 42246636000000 1921 3641 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28981171373 42246636000000 3641 5355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28981171373 42246636000000 5355 6279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28981171373 42246636000000 6279 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near517 : Good 2 30728779697 44781434160000 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 30728779697 44781434160000 213 1933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30728779697 44781434160000 1933 2973 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30728779697 44781434160000 2973 3903 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30728779697 44781434160000 3903 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near518 : Good 2 33350192183 48583631400000 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 33350192183 48583631400000 231 1603 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33350192183 48583631400000 1603 NB (by decide +kernel) rfl (by decide)))

private theorem near519 : Good 2 39466821317 57455424960000 273 NB :=
  (chkN_sound [] sk_nil 2 39466821317 57455424960000 273 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 40340625479 58722824040000 279 NB :=
  (chkN_sound [] sk_nil 2 40340625479 58722824040000 279 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 41214429641 59990223120000 285 NB :=
  (chkN_sound [] sk_nil 2 41214429641 59990223120000 285 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 2 45583450451 66327218520000 315 NB :=
  (chkN_sound [] sk_nil 2 45583450451 66327218520000 315 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 2 48204862937 70129415760000 333 NB :=
  (chkN_sound [] sk_nil 2 48204862937 70129415760000 333 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 49078667099 71396814840000 339 NB :=
  (chkN_sound [] sk_nil 2 49078667099 71396814840000 339 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 55195296233 80268608400000 381 NB :=
  (chkN_sound [] sk_nil 2 55195296233 80268608400000 381 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 57816708719 84070805640000 399 NB :=
  (chkN_sound [] sk_nil 2 57816708719 84070805640000 399 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 59564317043 86605603800000 411 NB :=
  (chkN_sound [] sk_nil 2 59564317043 86605603800000 411 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 2 61311925367 89140401960000 423 NB :=
  (chkN_sound [] sk_nil 2 61311925367 89140401960000 423 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 2 66554750339 96744796440000 459 NB :=
  (chkN_sound [] sk_nil 2 66554750339 96744796440000 459 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 70923771149 103081791840000 489 NB :=
  (chkN_sound [] sk_nil 2 70923771149 103081791840000 489 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 2 71797575311 104349190920000 495 NB :=
  (chkN_sound [] sk_nil 2 71797575311 104349190920000 495 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 2 72671379473 105616590000000 501 NB :=
  (chkN_sound [] sk_nil 2 72671379473 105616590000000 501 NB (by decide +kernel) rfl (by decide))

private theorem near533 : Good 2 76166596121 110686186320000 525 NB :=
  (chkN_sound [] sk_nil 2 76166596121 110686186320000 525 NB (by decide +kernel) rfl (by decide))

private theorem near534 : Good 2 77040400283 111953585400000 531 NB :=
  (chkN_sound [] sk_nil 2 77040400283 111953585400000 531 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near535 : Good 3 145634027 211233180000 31 NB :=
  (good_split (chkN_sound [(2, 28107367211, 40979236920000, 195), (2, 28981171373, 42246636000000, 201), (2, 30728779697, 44781434160000, 213), (2, 33350192183, 48583631400000, 231), (2, 39466821317, 57455424960000, 273), (2, 40340625479, 58722824040000, 279), (2, 41214429641, 59990223120000, 285), (2, 45583450451, 66327218520000, 315), (2, 48204862937, 70129415760000, 333), (2, 49078667099, 71396814840000, 339)] (sk_cons near515 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 (sk_cons near522 (sk_cons near523 (sk_cons near524 sk_nil)))))))))) 3 145634027 211233180000 31 339 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 55195296233, 80268608400000, 381), (2, 57816708719, 84070805640000, 399), (2, 59564317043, 86605603800000, 411), (2, 61311925367, 89140401960000, 423), (2, 66554750339, 96744796440000, 459), (2, 70923771149, 103081791840000, 489), (2, 71797575311, 104349190920000, 495), (2, 72671379473, 105616590000000, 501), (2, 76166596121, 110686186320000, 525), (2, 77040400283, 111953585400000, 531)] (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 (sk_cons near532 (sk_cons near533 (sk_cons near534 sk_nil)))))))))) 3 145634027 211233180000 339 531 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 145634027 211233180000 531 NB (by decide +kernel) rfl (by decide))))

private theorem near536 : Good 2 1085410403231 1582263258108000 259 NB :=
  (chkN_sound [] sk_nil 2 1085410403231 1582263258108000 259 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 1169878138891 1704919324628000 279 NB :=
  (chkN_sound [] sk_nil 2 1169878138891 1704919324628000 279 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 1186771686023 1729450537932000 283 NB :=
  (chkN_sound [] sk_nil 2 1186771686023 1729450537932000 283 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 2 1195218459589 1741716144584000 285 NB :=
  (chkN_sound [] sk_nil 2 1195218459589 1741716144584000 285 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 2 1313473289513 1913434637712000 313 NB :=
  (chkN_sound [] sk_nil 2 1313473289513 1913434637712000 313 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 2 1321920063079 1925700244364000 315 NB :=
  (chkN_sound [] sk_nil 2 1321920063079 1925700244364000 315 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 2 1338813610211 1950231457668000 319 NB :=
  (chkN_sound [] sk_nil 2 1338813610211 1950231457668000 319 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 1397941025173 2036090704232000 333 NB :=
  (chkN_sound [] sk_nil 2 1397941025173 2036090704232000 333 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 1423281345871 2072887524188000 339 NB :=
  (chkN_sound [] sk_nil 2 1423281345871 2072887524188000 339 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 1490855534399 2171012377404000 355 NB :=
  (chkN_sound [] sk_nil 2 1490855534399 2171012377404000 355 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 2 1600663590757 2330465263880000 381 NB :=
  (chkN_sound [] sk_nil 2 1600663590757 2330465263880000 381 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 2 1617557137889 2354996477184000 385 NB :=
  (chkN_sound [] sk_nil 2 1617557137889 2354996477184000 385 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 2 1642897458587 2391793297140000 391 NB :=
  (chkN_sound [] sk_nil 2 1642897458587 2391793297140000 391 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 2 1676684552851 2440855723748000 399 NB :=
  (chkN_sound [] sk_nil 2 1676684552851 2440855723748000 399 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 2 1693578099983 2465386937052000 403 NB :=
  (chkN_sound [] sk_nil 2 1693578099983 2465386937052000 403 NB (by decide +kernel) rfl (by decide))

private theorem near551 : Good 2 1727365194247 2514449363660000 411 NB :=
  (chkN_sound [] sk_nil 2 1727365194247 2514449363660000 411 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 1778045835643 2588043003572000 423 NB :=
  (chkN_sound [] sk_nil 2 1778045835643 2588043003572000 423 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 1845620024171 2686167856788000 439 NB :=
  (chkN_sound [] sk_nil 2 1845620024171 2686167856788000 439 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 2 1870960344869 2722964676744000 445 NB :=
  (chkN_sound [] sk_nil 2 1870960344869 2722964676744000 445 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 2056789363321 2992808023088000 489 NB :=
  (chkN_sound [] sk_nil 2 2056789363321 2992808023088000 489 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 2 2073682910453 3017339236392000 493 NB :=
  (chkN_sound [] sk_nil 2 2073682910453 3017339236392000 493 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 2 2082129684019 3029604843044000 495 NB :=
  (chkN_sound [] sk_nil 2 2082129684019 3029604843044000 495 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 2 2107470004717 3066401663000000 501 NB :=
  (chkN_sound [] sk_nil 2 2107470004717 3066401663000000 501 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 2 2149703872547 3127729696260000 511 NB :=
  (chkN_sound [] sk_nil 2 2149703872547 3127729696260000 511 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 2 2208831287509 3213588942824000 525 NB :=
  (chkN_sound [] sk_nil 2 2208831287509 3213588942824000 525 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 2 2234171608207 3250385762780000 531 NB :=
  (chkN_sound [] sk_nil 2 2234171608207 3250385762780000 531 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 2 2284852249603 3323979402692000 543 NB :=
  (chkN_sound [] sk_nil 2 2284852249603 3323979402692000 543 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 2 2310192570301 3360776222648000 549 NB :=
  (chkN_sound [] sk_nil 2 2310192570301 3360776222648000 549 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 2 2327086117433 3385307435952000 553 NB :=
  (chkN_sound [] sk_nil 2 2327086117433 3385307435952000 553 NB (by decide +kernel) rfl (by decide))

private theorem near565 : Good 2 2529808683017 3679681995600000 601 NB :=
  (chkN_sound [] sk_nil 2 2529808683017 3679681995600000 601 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 2 2563595777281 3728744422208000 609 NB :=
  (chkN_sound [] sk_nil 2 2563595777281 3728744422208000 609 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 2588936097979 3765541242164000 615 NB :=
  (chkN_sound [] sk_nil 2 2588936097979 3765541242164000 615 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 2605829645111 3790072455468000 619 NB :=
  (chkN_sound [] sk_nil 2 2605829645111 3790072455468000 619 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 2614276418677 3802338062120000 621 NB :=
  (chkN_sound [] sk_nil 2 2614276418677 3802338062120000 621 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 2664957060073 3875931702032000 633 NB :=
  (chkN_sound [] sk_nil 2 2664957060073 3875931702032000 633 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 2757871569299 4010853375204000 655 NB :=
  (chkN_sound [] sk_nil 2 2757871569299 4010853375204000 655 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near572 : Good 3 4223386783 6132803326000 31 NB :=
  (good_split (chkN_sound [(2, 1085410403231, 1582263258108000, 259), (2, 1169878138891, 1704919324628000, 279), (2, 1186771686023, 1729450537932000, 283), (2, 1195218459589, 1741716144584000, 285), (2, 1313473289513, 1913434637712000, 313), (2, 1321920063079, 1925700244364000, 315), (2, 1338813610211, 1950231457668000, 319), (2, 1397941025173, 2036090704232000, 333), (2, 1423281345871, 2072887524188000, 339), (2, 1490855534399, 2171012377404000, 355)] (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 (sk_cons near540 (sk_cons near541 (sk_cons near542 (sk_cons near543 (sk_cons near544 (sk_cons near545 sk_nil)))))))))) 3 4223386783 6132803326000 31 355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1600663590757, 2330465263880000, 381), (2, 1617557137889, 2354996477184000, 385), (2, 1642897458587, 2391793297140000, 391), (2, 1676684552851, 2440855723748000, 399), (2, 1693578099983, 2465386937052000, 403), (2, 1727365194247, 2514449363660000, 411), (2, 1778045835643, 2588043003572000, 423), (2, 1845620024171, 2686167856788000, 439), (2, 1870960344869, 2722964676744000, 445)] (sk_cons near546 (sk_cons near547 (sk_cons near548 (sk_cons near549 (sk_cons near550 (sk_cons near551 (sk_cons near552 (sk_cons near553 (sk_cons near554 sk_nil))))))))) 3 4223386783 6132803326000 355 449 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2056789363321, 2992808023088000, 489), (2, 2073682910453, 3017339236392000, 493), (2, 2082129684019, 3029604843044000, 495), (2, 2107470004717, 3066401663000000, 501), (2, 2149703872547, 3127729696260000, 511), (2, 2208831287509, 3213588942824000, 525), (2, 2234171608207, 3250385762780000, 531), (2, 2284852249603, 3323979402692000, 543), (2, 2310192570301, 3360776222648000, 549), (2, 2327086117433, 3385307435952000, 553)] (sk_cons near555 (sk_cons near556 (sk_cons near557 (sk_cons near558 (sk_cons near559 (sk_cons near560 (sk_cons near561 (sk_cons near562 (sk_cons near563 (sk_cons near564 sk_nil)))))))))) 3 4223386783 6132803326000 449 553 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2529808683017, 3679681995600000, 601), (2, 2563595777281, 3728744422208000, 609), (2, 2588936097979, 3765541242164000, 615), (2, 2605829645111, 3790072455468000, 619), (2, 2614276418677, 3802338062120000, 621), (2, 2664957060073, 3875931702032000, 633), (2, 2757871569299, 4010853375204000, 655)] (sk_cons near565 (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 sk_nil))))))) 3 4223386783 6132803326000 553 657 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4223386783 6132803326000 657 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near573 : Good 2 21327852161 31093524096000 139 NB :=
  (good_split (chkN_sound [] sk_nil 2 21327852161 31093524096000 139 1859 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 21327852161 31093524096000 1859 3579 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 21327852161 31093524096000 3579 5299 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 21327852161 31093524096000 5299 7019 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 21327852161 31093524096000 7019 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near574 : Good 2 23195985197 33797308800000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 23195985197 33797308800000 151 1703 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23195985197 33797308800000 1703 2667 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23195985197 33797308800000 2667 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near575 : Good 2 23507340703 34247939584000 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 23507340703 34247939584000 153 1581 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23507340703 34247939584000 1581 2329 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23507340703 34247939584000 2329 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near576 : Good 2 24441407221 35599831936000 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 24441407221 35599831936000 159 1363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24441407221 35599831936000 1363 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near577 : Good 2 25375473739 36951724288000 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 25375473739 36951724288000 165 1273 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25375473739 36951724288000 1273 NB (by decide +kernel) rfl (by decide)))

private theorem near578 : Good 2 26932251269 39204878208000 175 NB :=
  (chkN_sound [] sk_nil 2 26932251269 39204878208000 175 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 2 4659279469537 6782669245376000 175 NB :=
  (chkN_sound [] sk_nil 2 4659279469537 6782669245376000 175 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 2 5100158866033 7422564958656000 183 NB :=
  (chkN_sound [] sk_nil 2 5100158866033 7422564958656000 183 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 2 29734450823 43260555264000 193 NB :=
  (chkN_sound [] sk_nil 2 29734450823 43260555264000 193 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 2 30045806329 43711186048000 195 NB :=
  (chkN_sound [] sk_nil 2 30045806329 43711186048000 195 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 2 30979872847 45063078400000 201 NB :=
  (chkN_sound [] sk_nil 2 30979872847 45063078400000 201 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 2 32848005883 47766863104000 213 NB :=
  (chkN_sound [] sk_nil 2 32848005883 47766863104000 213 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 2 8021918934337 11661648743744000 229 NB :=
  (chkN_sound [] sk_nil 2 8021918934337 11661648743744000 229 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 2 35650205437 51822540160000 231 NB :=
  (chkN_sound [] sk_nil 2 35650205437 51822540160000 231 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 8163897045073 11867587012032000 231 NB :=
  (chkN_sound [] sk_nil 2 8163897045073 11867587012032000 231 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 37206982967 54075694080000 241 NB :=
  (chkN_sound [] sk_nil 2 37206982967 54075694080000 241 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 8892468929113 12924316200512000 241 NB :=
  (chkN_sound [] sk_nil 2 8892468929113 12924316200512000 241 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 9041919571993 13141069607616000 243 NB :=
  (chkN_sound [] sk_nil 2 9041919571993 13141069607616000 243 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 9807854116753 14251874490176000 253 NB :=
  (chkN_sound [] sk_nil 2 9807854116753 14251874490176000 253 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 40009182521 58131371136000 259 NB :=
  (chkN_sound [] sk_nil 2 40009182521 58131371136000 259 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 10282359907897 14939987697344000 259 NB :=
  (chkN_sound [] sk_nil 2 10282359907897 14939987697344000 259 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 2 43122737581 62637678976000 279 NB :=
  (chkN_sound [] sk_nil 2 43122737581 62637678976000 279 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 2 44056804099 63989571328000 285 NB :=
  (chkN_sound [] sk_nil 2 44056804099 63989571328000 285 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 2 12468075560017 18109274001216000 285 NB :=
  (chkN_sound [] sk_nil 2 12468075560017 18109274001216000 285 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 44990870617 65341463680000 291 NB :=
  (chkN_sound [] sk_nil 2 44990870617 65341463680000 291 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 2 13364779417297 19409343813056000 295 NB :=
  (chkN_sound [] sk_nil 2 13364779417297 19409343813056000 295 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 2 48415781183 70298402304000 313 NB :=
  (chkN_sound [] sk_nil 2 48415781183 70298402304000 313 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 2 48727136689 70749033088000 315 NB :=
  (chkN_sound [] sk_nil 2 48727136689 70749033088000 315 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 2 49349847701 71650294656000 319 NB :=
  (chkN_sound [] sk_nil 2 49349847701 71650294656000 319 NB (by decide +kernel) rfl (by decide))

private theorem near602 : Good 2 51529336243 74804710144000 333 NB :=
  (chkN_sound [] sk_nil 2 51529336243 74804710144000 333 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near603 : Good 3 155677753 225315392000 33 NB :=
  (good_split (chkN_sound [(2, 21327852161, 31093524096000, 139), (2, 23195985197, 33797308800000, 151), (2, 23507340703, 34247939584000, 153), (2, 24441407221, 35599831936000, 159), (2, 25375473739, 36951724288000, 165), (2, 26932251269, 39204878208000, 175), (2, 4659279469537, 6782669245376000, 175), (2, 5100158866033, 7422564958656000, 183), (2, 29734450823, 43260555264000, 193), (2, 30045806329, 43711186048000, 195)] (sk_cons near573 (sk_cons near574 (sk_cons near575 (sk_cons near576 (sk_cons near577 (sk_cons near578 (sk_cons near579 (sk_cons near580 (sk_cons near581 (sk_cons near582 sk_nil)))))))))) 3 155677753 225315392000 33 195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 30979872847, 45063078400000, 201), (2, 32848005883, 47766863104000, 213), (2, 8021918934337, 11661648743744000, 229), (2, 35650205437, 51822540160000, 231), (2, 8163897045073, 11867587012032000, 231), (2, 37206982967, 54075694080000, 241), (2, 8892468929113, 12924316200512000, 241), (2, 9041919571993, 13141069607616000, 243), (2, 9807854116753, 14251874490176000, 253), (2, 40009182521, 58131371136000, 259), (2, 10282359907897, 14939987697344000, 259)] (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 (sk_cons near591 (sk_cons near592 (sk_cons near593 sk_nil))))))))))) 3 155677753 225315392000 195 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 43122737581, 62637678976000, 279), (2, 44056804099, 63989571328000, 285), (2, 12468075560017, 18109274001216000, 285), (2, 44990870617, 65341463680000, 291), (2, 13364779417297, 19409343813056000, 295), (2, 48415781183, 70298402304000, 313), (2, 48727136689, 70749033088000, 315), (2, 49349847701, 71650294656000, 319), (2, 51529336243, 74804710144000, 333)] (sk_cons near594 (sk_cons near595 (sk_cons near596 (sk_cons near597 (sk_cons near598 (sk_cons near599 (sk_cons near600 (sk_cons near601 (sk_cons near602 sk_nil))))))))) 3 155677753 225315392000 259 333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 155677753 225315392000 333 NB (by decide +kernel) rfl (by decide)))))

private theorem near604 : Good 2 786639685909 1146658194312000 165 NB :=
  (chkN_sound [] sk_nil 2 786639685909 1146658194312000 165 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 2 931419996199 1356412742052000 195 NB :=
  (chkN_sound [] sk_nil 2 931419996199 1356412742052000 195 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 2 960376058257 1398363651600000 201 NB :=
  (chkN_sound [] sk_nil 2 960376058257 1398363651600000 201 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 2 1018288182373 1482265470696000 213 NB :=
  (chkN_sound [] sk_nil 2 1018288182373 1482265470696000 213 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 2 1105156368547 1608118199340000 231 NB :=
  (chkN_sound [] sk_nil 2 1105156368547 1608118199340000 231 NB (by decide +kernel) rfl (by decide))

private theorem near609 : Good 2 1336804865011 1943725475724000 279 NB :=
  (chkN_sound [] sk_nil 2 1336804865011 1943725475724000 279 NB (by decide +kernel) rfl (by decide))

private theorem near610 : Good 2 1365760927069 1985676385272000 285 NB :=
  (chkN_sound [] sk_nil 2 1365760927069 1985676385272000 285 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 2 1510541237359 2195430933012000 315 NB :=
  (chkN_sound [] sk_nil 2 1510541237359 2195430933012000 315 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 2 1973838230287 2866645485780000 411 NB :=
  (chkN_sound [] sk_nil 2 1973838230287 2866645485780000 411 NB (by decide +kernel) rfl (by decide))

private theorem near613 : Good 2 2031750354403 2950547304876000 423 NB :=
  (chkN_sound [] sk_nil 2 2031750354403 2950547304876000 423 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near614 : Good 3 4826010343 6991818258000 33 NB :=
  (good_split (chkN_sound [(2, 786639685909, 1146658194312000, 165), (2, 931419996199, 1356412742052000, 195), (2, 960376058257, 1398363651600000, 201), (2, 1018288182373, 1482265470696000, 213), (2, 1105156368547, 1608118199340000, 231), (2, 1336804865011, 1943725475724000, 279), (2, 1365760927069, 1985676385272000, 285), (2, 1510541237359, 2195430933012000, 315)] (sk_cons near604 (sk_cons near605 (sk_cons near606 (sk_cons near607 (sk_cons near608 (sk_cons near609 (sk_cons near610 (sk_cons near611 sk_nil)))))))) 3 4826010343 6991818258000 33 331 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1973838230287, 2866645485780000, 411), (2, 2031750354403, 2950547304876000, 423)] (sk_cons near612 (sk_cons near613 sk_nil)) 3 4826010343 6991818258000 331 435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4826010343 6991818258000 435 NB (by decide +kernel) rfl (by decide))))

private theorem near615 : Good 2 1280037725659 1865710021244000 85 NB :=
  (chkN_sound [] sk_nil 2 1280037725659 1865710021244000 85 NB (by decide +kernel) rfl (by decide))

private theorem near616 : Good 2 1471792542451 2143439406308000 91 NB :=
  (chkN_sound [] sk_nil 2 1471792542451 2143439406308000 91 NB (by decide +kernel) rfl (by decide))

private theorem near617 : Good 2 1748276231779 2543712200196000 99 NB :=
  (chkN_sound [] sk_nil 2 1748276231779 2543712200196000 99 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 2 18766702031 27291326856000 103 NB :=
  (chkN_sound [] sk_nil 2 18766702031 27291326856000 103 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 2 1895436905131 2756691574484000 103 NB :=
  (chkN_sound [] sk_nil 2 1895436905131 2756691574484000 103 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 2 19138319893 27826450912000 105 NB :=
  (chkN_sound [] sk_nil 2 19138319893 27826450912000 105 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 2 1971246948979 2866392005964000 105 NB :=
  (chkN_sound [] sk_nil 2 1971246948979 2866392005964000 105 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 2 23597734237 34247939584000 129 NB :=
  (chkN_sound [] sk_nil 2 23597734237 34247939584000 129 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 2 2996912248099 4349755889196000 129 NB :=
  (chkN_sound [] sk_nil 2 2996912248099 4349755889196000 129 NB (by decide +kernel) rfl (by decide))

private theorem near624 : Good 2 3188667064891 4626950150204000 133 NB :=
  (chkN_sound [] sk_nil 2 3188667064891 4626950150204000 133 NB (by decide +kernel) rfl (by decide))

private theorem near625 : Good 2 28057148581 40669428256000 153 NB :=
  (chkN_sound [] sk_nil 2 28057148581 40669428256000 153 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 2 29172002167 42274800424000 159 NB :=
  (chkN_sound [] sk_nil 2 29172002167 42274800424000 159 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 2 30286855753 43880172592000 165 NB :=
  (chkN_sound [] sk_nil 2 30286855753 43880172592000 165 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 2 5182025276659 7506987819596000 169 NB :=
  (chkN_sound [] sk_nil 2 5182025276659 7506987819596000 169 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 2 32144945063 46555792872000 175 NB :=
  (chkN_sound [] sk_nil 2 32144945063 46555792872000 175 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 2 5561075495899 8054419728884000 175 NB :=
  (chkN_sound [] sk_nil 2 5561075495899 8054419728884000 175 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 2 6087286388491 8814295888404000 183 NB :=
  (chkN_sound [] sk_nil 2 6087286388491 8814295888404000 183 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 2 35489505821 51371909376000 193 NB :=
  (chkN_sound [] sk_nil 2 35489505821 51371909376000 193 NB (by decide +kernel) rfl (by decide))

private theorem near633 : Good 2 35861123683 51907033432000 195 NB :=
  (chkN_sound [] sk_nil 2 35861123683 51907033432000 195 NB (by decide +kernel) rfl (by decide))

private theorem near634 : Good 2 7211058803179 10436792026196000 199 NB :=
  (chkN_sound [] sk_nil 2 7211058803179 10436792026196000 199 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near635 : Good 3 185808931 267562028000 39 NB :=
  (good_split (chkN_sound [(2, 1280037725659, 1865710021244000, 85), (2, 1471792542451, 2143439406308000, 91), (2, 1748276231779, 2543712200196000, 99), (2, 18766702031, 27291326856000, 103), (2, 1895436905131, 2756691574484000, 103), (2, 19138319893, 27826450912000, 105), (2, 1971246948979, 2866392005964000, 105), (2, 23597734237, 34247939584000, 129), (2, 2996912248099, 4349755889196000, 129), (2, 3188667064891, 4626950150204000, 133)] (sk_cons near615 (sk_cons near616 (sk_cons near617 (sk_cons near618 (sk_cons near619 (sk_cons near620 (sk_cons near621 (sk_cons near622 (sk_cons near623 (sk_cons near624 sk_nil)))))))))) 3 185808931 267562028000 39 133 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 28057148581, 40669428256000, 153), (2, 29172002167, 42274800424000, 159), (2, 30286855753, 43880172592000, 165), (2, 5182025276659, 7506987819596000, 169), (2, 32144945063, 46555792872000, 175), (2, 5561075495899, 8054419728884000, 175), (2, 6087286388491, 8814295888404000, 183), (2, 35489505821, 51371909376000, 193), (2, 35861123683, 51907033432000, 195), (2, 7211058803179, 10436792026196000, 199)] (sk_cons near625 (sk_cons near626 (sk_cons near627 (sk_cons near628 (sk_cons near629 (sk_cons near630 (sk_cons near631 (sk_cons near632 (sk_cons near633 (sk_cons near634 sk_nil)))))))))) 3 185808931 267562028000 133 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 185808931 267562028000 199 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near636 : Good 2 616247874319 897755097212000 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 616247874319 897755097212000 75 1489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 616247874319 897755097212000 1489 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near637 : Good 2 666898384537 970546051040000 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 666898384537 970546051040000 81 1075 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 666898384537 970546051040000 1075 NB (by decide +kernel) rfl (by decide)))

private theorem near638 : Good 2 953917942439 1383028122732000 115 NB :=
  (chkN_sound [] sk_nil 2 953917942439 1383028122732000 115 NB (by decide +kernel) rfl (by decide))

private theorem near639 : Good 2 1072102466281 1552873681664000 129 NB :=
  (chkN_sound [] sk_nil 2 1072102466281 1552873681664000 129 NB (by decide +kernel) rfl (by decide))

private theorem near640 : Good 2 1156519983311 1674191938044000 139 NB :=
  (chkN_sound [] sk_nil 2 1156519983311 1674191938044000 139 NB (by decide +kernel) rfl (by decide))

private theorem near641 : Good 2 1257821003747 1819773845700000 151 NB :=
  (chkN_sound [] sk_nil 2 1257821003747 1819773845700000 151 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 2 1274704507153 1844037496976000 153 NB :=
  (chkN_sound [] sk_nil 2 1274704507153 1844037496976000 153 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 2 1325355017371 1916828450804000 159 NB :=
  (chkN_sound [] sk_nil 2 1325355017371 1916828450804000 159 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 2 1460423044619 2110937661012000 175 NB :=
  (chkN_sound [] sk_nil 2 1460423044619 2110937661012000 175 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 2 1629258078679 2353574173772000 195 NB :=
  (chkN_sound [] sk_nil 2 1629258078679 2353574173772000 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near646 : Good 3 8441751703 12131825638000 43 NB :=
  (good_split (chkN_sound [(2, 616247874319, 897755097212000, 75), (2, 666898384537, 970546051040000, 81), (2, 953917942439, 1383028122732000, 115), (2, 1072102466281, 1552873681664000, 129), (2, 1156519983311, 1674191938044000, 139), (2, 1257821003747, 1819773845700000, 151), (2, 1274704507153, 1844037496976000, 153), (2, 1325355017371, 1916828450804000, 159), (2, 1460423044619, 2110937661012000, 175), (2, 1629258078679, 2353574173772000, 195)] (sk_cons near636 (sk_cons near637 (sk_cons near638 (sk_cons near639 (sk_cons near640 (sk_cons near641 (sk_cons near642 (sk_cons near643 (sk_cons near644 (sk_cons near645 sk_nil)))))))))) 3 8441751703 12131825638000 43 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8441751703 12131825638000 195 NB (by decide +kernel) rfl (by decide)))

private theorem near647 : Good 2 622123454029 906359328744000 69 NB :=
  (chkN_sound [] sk_nil 2 622123454029 906359328744000 69 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 2 677836002151 986332210692000 75 NB :=
  (chkN_sound [] sk_nil 2 677836002151 986332210692000 75 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 2 1179248935249 1706088148224000 129 NB :=
  (chkN_sound [] sk_nil 2 1179248935249 1706088148224000 129 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 2 1457811675859 2105952557964000 159 NB :=
  (chkN_sound [] sk_nil 2 1457811675859 2105952557964000 159 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 2 1513524223981 2185925439912000 165 NB :=
  (chkN_sound [] sk_nil 2 1513524223981 2185925439912000 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near652 : Good 3 9285424687 13328813658000 45 NB :=
  (good_split (chkN_sound [(2, 622123454029, 906359328744000, 69), (2, 677836002151, 986332210692000, 75), (2, 1179248935249, 1706088148224000, 129), (2, 1457811675859, 2105952557964000, 159), (2, 1513524223981, 2185925439912000, 165)] (sk_cons near647 (sk_cons near648 (sk_cons near649 (sk_cons near650 (sk_cons near651 sk_nil))))) 3 9285424687 13328813658000 45 191 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9285424687 13328813658000 191 NB (by decide +kernel) rfl (by decide)))

private theorem near653 : Good 2 821611939841 1196762704608000 61 NB :=
  (chkN_sound [] sk_nil 2 821611939841 1196762704608000 61 NB (by decide +kernel) rfl (by decide))

private theorem near654 : Good 2 14397681221 20954331456000 63 NB :=
  (chkN_sound [] sk_nil 2 14397681221 20954331456000 63 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 2 15813846587 22982169984000 69 NB :=
  (chkN_sound [] sk_nil 2 15813846587 22982169984000 69 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 2 18646177319 27037847040000 81 NB :=
  (chkN_sound [] sk_nil 2 18646177319 27037847040000 81 NB (by decide +kernel) rfl (by decide))

private theorem near657 : Good 2 1625993867729 2356686342624000 85 NB :=
  (chkN_sound [] sk_nil 2 1625993867729 2356686342624000 85 NB (by decide +kernel) rfl (by decide))

private theorem near658 : Good 2 1869574310681 2707502407968000 91 NB :=
  (chkN_sound [] sk_nil 2 1869574310681 2707502407968000 91 NB (by decide +kernel) rfl (by decide))

private theorem near659 : Good 2 2407717149761 3482136725664000 103 NB :=
  (chkN_sound [] sk_nil 2 2407717149761 3482136725664000 103 NB (by decide +kernel) rfl (by decide))

private theorem near660 : Good 2 24310838783 35149201152000 105 NB :=
  (chkN_sound [] sk_nil 2 24310838783 35149201152000 105 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 2 3013835926409 4354107292704000 115 NB :=
  (chkN_sound [] sk_nil 2 3013835926409 4354107292704000 115 NB (by decide +kernel) rfl (by decide))

private theorem near662 : Good 2 29975500247 43260555264000 129 NB :=
  (chkN_sound [] sk_nil 2 29975500247 43260555264000 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near663 : Good 3 236027561 337973088000 49 NB :=
  (good_split (chkN_sound [(2, 821611939841, 1196762704608000, 61), (2, 14397681221, 20954331456000, 63), (2, 15813846587, 22982169984000, 69), (2, 18646177319, 27037847040000, 81), (2, 1625993867729, 2356686342624000, 85), (2, 1869574310681, 2707502407968000, 91), (2, 2407717149761, 3482136725664000, 103), (2, 24310838783, 35149201152000, 105), (2, 3013835926409, 4354107292704000, 115), (2, 29975500247, 43260555264000, 129)] (sk_cons near653 (sk_cons near654 (sk_cons near655 (sk_cons near656 (sk_cons near657 (sk_cons near658 (sk_cons near659 (sk_cons near660 (sk_cons near661 (sk_cons near662 sk_nil)))))))))) 3 236027561 337973088000 49 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 236027561 337973088000 129 NB (by decide +kernel) rfl (by decide)))

private theorem near664 : Good 2 654504426653 953506574520000 61 NB :=
  (chkN_sound [] sk_nil 2 654504426653 953506574520000 61 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 2 743250789589 1080640784456000 69 NB :=
  (chkN_sound [] sk_nil 2 743250789589 1080640784456000 69 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 2 76421711783263 110813355735466000 85 NB :=
  (chkN_sound [] sk_nil 2 76421711783263 110813355735466000 85 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 2 87869992602007 127309019474662000 91 NB :=
  (chkN_sound [] sk_nil 2 87869992602007 127309019474662000 91 NB (by decide +kernel) rfl (by decide))

private theorem near668 : Good 2 104376816108103 151083116732694000 99 NB :=
  (chkN_sound [] sk_nil 2 104376816108103 151083116732694000 99 NB (by decide +kernel) rfl (by decide))

private theorem near669 : Good 2 1120422832067 1620961176684000 103 NB :=
  (chkN_sound [] sk_nil 2 1120422832067 1620961176684000 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near670 : Good 3 11093295367 15891776242000 49 NB :=
  (good_split (chkN_sound [(2, 654504426653, 953506574520000, 61), (2, 743250789589, 1080640784456000, 69), (2, 76421711783263, 110813355735466000, 85), (2, 87869992602007, 127309019474662000, 91), (2, 104376816108103, 151083116732694000, 99), (2, 1120422832067, 1620961176684000, 103)] (sk_cons near664 (sk_cons near665 (sk_cons near666 (sk_cons near667 (sk_cons near668 (sk_cons near669 sk_nil)))))) 3 11093295367 15891776242000 49 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11093295367 15891776242000 103 NB (by decide +kernel) rfl (by decide)))

private theorem near671 : Good 3 521384882249 746920524480000 49 NB :=
  (chkN_sound [] sk_nil 3 521384882249 746920524480000 49 NB (by decide +kernel) rfl (by decide))

private theorem near672 : Good 2 23406903443 33797308800000 81 NB :=
  (chkN_sound [] sk_nil 2 23406903443 33797308800000 81 NB (by decide +kernel) rfl (by decide))

private theorem near673 : Good 2 2041141238213 2945857928280000 85 NB :=
  (chkN_sound [] sk_nil 2 2041141238213 2945857928280000 85 NB (by decide +kernel) rfl (by decide))

private theorem near674 : Good 2 2346912432557 3384378009960000 91 NB :=
  (chkN_sound [] sk_nil 2 2346912432557 3384378009960000 91 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 2 3022453443317 4352670907080000 103 NB :=
  (chkN_sound [] sk_nil 2 3022453443317 4352670907080000 103 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 2 30517861451 43936501440000 105 NB :=
  (chkN_sound [] sk_nil 2 30517861451 43936501440000 105 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 2 3783325950173 5442634115880000 115 NB :=
  (chkN_sound [] sk_nil 2 3783325950173 5442634115880000 115 NB (by decide +kernel) rfl (by decide))

private theorem near678 : Good 2 37628819459 54075694080000 129 NB :=
  (chkN_sound [] sk_nil 2 37628819459 54075694080000 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near679 : Good 3 296289917 422466360000 61 NB :=
  (good_split (chkN_sound [(2, 23406903443, 33797308800000, 81), (2, 2041141238213, 2945857928280000, 85), (2, 2346912432557, 3384378009960000, 91), (2, 3022453443317, 4352670907080000, 103), (2, 30517861451, 43936501440000, 105), (2, 3783325950173, 5442634115880000, 115), (2, 37628819459, 54075694080000, 129)] (sk_cons near672 (sk_cons near673 (sk_cons near674 (sk_cons near675 (sk_cons near676 (sk_cons near677 (sk_cons near678 sk_nil))))))) 3 296289917 422466360000 61 131 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 296289917 422466360000 131 NB (by decide +kernel) rfl (by decide)))

private theorem near680 : Good 2 120427333054567 173854715400658000 85 NB :=
  (chkN_sound [] sk_nil 2 120427333054567 173854715400658000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near681 : Good 3 17481105103 24932556346000 61 NB :=
  (good_split (chkN_sound [(2, 120427333054567, 173854715400658000, 85)] (sk_cons near680 sk_nil) 3 17481105103 24932556346000 61 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17481105103 24932556346000 99 NB (by decide +kernel) rfl (by decide)))

private theorem near682 : Good 2 24200357797 34923885760000 81 NB :=
  (chkN_sound [] sk_nil 2 24200357797 34923885760000 81 NB (by decide +kernel) rfl (by decide))

private theorem near683 : Good 2 2110332466627 3044053192556000 85 NB :=
  (chkN_sound [] sk_nil 2 2110332466627 3044053192556000 85 NB (by decide +kernel) rfl (by decide))

private theorem near684 : Good 2 2426468786203 3497190610292000 91 NB :=
  (chkN_sound [] sk_nil 2 2426468786203 3497190610292000 91 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 2 2882293246987 4150267274004000 99 NB :=
  (chkN_sound [] sk_nil 2 2882293246987 4150267274004000 99 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 2 30939697943 44527954344000 103 NB :=
  (chkN_sound [] sk_nil 2 30939697943 44527954344000 103 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 2 3124909492243 4497759937316000 103 NB :=
  (chkN_sound [] sk_nil 2 3124909492243 4497759937316000 103 NB (by decide +kernel) rfl (by decide))

private theorem near688 : Good 2 31552365229 45401051488000 105 NB :=
  (chkN_sound [] sk_nil 2 31552365229 45401051488000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near689 : Good 3 306333643 436548572000 63 NB :=
  (good_split (chkN_sound [(2, 24200357797, 34923885760000, 81), (2, 2110332466627, 3044053192556000, 85), (2, 2426468786203, 3497190610292000, 91), (2, 2882293246987, 4150267274004000, 99), (2, 30939697943, 44527954344000, 103), (2, 3124909492243, 4497759937316000, 103), (2, 31552365229, 45401051488000, 105)] (sk_cons near682 (sk_cons near683 (sk_cons near684 (sk_cons near685 (sk_cons near686 (sk_cons near687 (sk_cons near688 sk_nil))))))) 3 306333643 436548572000 63 107 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 306333643 436548572000 107 NB (by decide +kernel) rfl (by decide)))

private theorem near690 : Good 3 18686352223 26636503998000 63 NB :=
  (chkN_sound [] sk_nil 3 18686352223 26636503998000 63 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 2 3432277639021 4933027028024000 103 NB :=
  (chkN_sound [] sk_nil 2 3432277639021 4933027028024000 103 NB (by decide +kernel) rfl (by decide))

private theorem near692 : Good 2 34655876563 49794701632000 105 NB :=
  (chkN_sound [] sk_nil 2 34655876563 49794701632000 105 NB (by decide +kernel) rfl (by decide))

private theorem near693 : Good 2 3569555285989 5129333063304000 105 NB :=
  (chkN_sound [] sk_nil 2 3569555285989 5129333063304000 105 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 2 38020524773 54582653712000 115 NB :=
  (chkN_sound [] sk_nil 2 38020524773 54582653712000 115 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 2 4296319299349 6168318664664000 115 NB :=
  (chkN_sound [] sk_nil 2 4296319299349 6168318664664000 115 NB (by decide +kernel) rfl (by decide))

private theorem near696 : Good 3 336464821 478795208000 69 NB :=
  (chkN_sound [(2, 3432277639021, 4933027028024000, 103), (2, 34655876563, 49794701632000, 105), (2, 3569555285989, 5129333063304000, 105), (2, 38020524773, 54582653712000, 115), (2, 4296319299349, 6168318664664000, 115)] (sk_cons near691 (sk_cons near692 (sk_cons near693 (sk_cons near694 (sk_cons near695 sk_nil))))) 3 336464821 478795208000 69 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 3 366595999 521041844000 75 NB :=
  (chkN_sound [] sk_nil 3 366595999 521041844000 75 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 3 396727177 563288480000 81 NB :=
  (chkN_sound [] sk_nil 3 396727177 563288480000 81 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 3 34595614207 49097632138000 85 NB :=
  (chkN_sound [] sk_nil 3 34595614207 49097632138000 85 NB (by decide +kernel) rfl (by decide))

private theorem near700 : Good 3 39778176823 56406300166000 91 NB :=
  (chkN_sound [] sk_nil 3 39778176823 56406300166000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near701 : Good 4 5021863 7041106000 17 NB :=
  (good_split (chkN_sound [(3, 145634027, 211233180000, 31), (3, 4223386783, 6132803326000, 31), (3, 155677753, 225315392000, 33), (3, 4826010343, 6991818258000, 33), (3, 185808931, 267562028000, 39), (3, 8441751703, 12131825638000, 43), (3, 9285424687, 13328813658000, 45), (3, 236027561, 337973088000, 49), (3, 11093295367, 15891776242000, 49), (3, 521384882249, 746920524480000, 49)] (sk_cons near535 (sk_cons near572 (sk_cons near603 (sk_cons near614 (sk_cons near635 (sk_cons near646 (sk_cons near652 (sk_cons near663 (sk_cons near670 (sk_cons near671 sk_nil)))))))))) 4 5021863 7041106000 17 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 296289917, 422466360000, 61), (3, 17481105103, 24932556346000, 61), (3, 306333643, 436548572000, 63), (3, 18686352223, 26636503998000, 63), (3, 336464821, 478795208000, 69), (3, 366595999, 521041844000, 75), (3, 396727177, 563288480000, 81), (3, 34595614207, 49097632138000, 85), (3, 39778176823, 56406300166000, 91)] (sk_cons near679 (sk_cons near681 (sk_cons near689 (sk_cons near690 (sk_cons near696 (sk_cons near697 (sk_cons near698 (sk_cons near699 (sk_cons near700 sk_nil))))))))) 4 5021863 7041106000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near702 : Good 2 4035373254143 5878655599560000 231 NB :=
  (chkN_sound [] sk_nil 2 4035373254143 5878655599560000 231 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 2 4775485379357 6952149230784000 273 NB :=
  (chkN_sound [] sk_nil 2 4775485379357 6952149230784000 273 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 2 4881215682959 7105505463816000 279 NB :=
  (chkN_sound [] sk_nil 2 4881215682959 7105505463816000 279 NB (by decide +kernel) rfl (by decide))

private theorem near705 : Good 2 4986945986561 7258861696848000 285 NB :=
  (chkN_sound [] sk_nil 2 4986945986561 7258861696848000 285 NB (by decide +kernel) rfl (by decide))

private theorem near706 : Good 2 5515597504571 8025642862008000 315 NB :=
  (chkN_sound [] sk_nil 2 5515597504571 8025642862008000 315 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near707 : Good 3 17621717267 25559372172000 31 NB :=
  (good_split (chkN_sound [(2, 4035373254143, 5878655599560000, 231), (2, 4775485379357, 6952149230784000, 273), (2, 4881215682959, 7105505463816000, 279), (2, 4986945986561, 7258861696848000, 285), (2, 5515597504571, 8025642862008000, 315)] (sk_cons near702 (sk_cons near703 (sk_cons near704 (sk_cons near705 (sk_cons near706 sk_nil))))) 3 17621717267 25559372172000 31 335 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17621717267 25559372172000 335 NB (by decide +kernel) rfl (by decide)))

private theorem near708 : Good 2 2844388225063 4144026208153600 153 NB :=
  (chkN_sound [] sk_nil 2 2844388225063 4144026208153600 153 NB (by decide +kernel) rfl (by decide))

private theorem near709 : Good 2 2957410273741 4307606190054400 159 NB :=
  (chkN_sound [] sk_nil 2 2957410273741 4307606190054400 159 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 2 3070432322419 4471186171955200 165 NB :=
  (chkN_sound [] sk_nil 2 3070432322419 4471186171955200 165 NB (by decide +kernel) rfl (by decide))

private theorem near711 : Good 2 3258802403549 4743819475123200 175 NB :=
  (chkN_sound [] sk_nil 2 3258802403549 4743819475123200 175 NB (by decide +kernel) rfl (by decide))

private theorem near712 : Good 2 3597868549583 5234559420825600 193 NB :=
  (chkN_sound [] sk_nil 2 3597868549583 5234559420825600 193 NB (by decide +kernel) rfl (by decide))

private theorem near713 : Good 2 3635542565809 5289086081459200 195 NB :=
  (chkN_sound [] sk_nil 2 3635542565809 5289086081459200 195 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 2 3748564614487 5452666063360000 201 NB :=
  (chkN_sound [] sk_nil 2 3748564614487 5452666063360000 201 NB (by decide +kernel) rfl (by decide))

private theorem near715 : Good 2 3974608711843 5779826027161600 213 NB :=
  (chkN_sound [] sk_nil 2 3974608711843 5779826027161600 213 NB (by decide +kernel) rfl (by decide))

private theorem near716 : Good 2 4276000841651 6216039312230400 229 NB :=
  (chkN_sound [] sk_nil 2 4276000841651 6216039312230400 229 NB (by decide +kernel) rfl (by decide))

private theorem near717 : Good 2 4313674857877 6270565972864000 231 NB :=
  (chkN_sound [] sk_nil 2 4313674857877 6270565972864000 231 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 2 5217851247301 7579205828070400 279 NB :=
  (chkN_sound [] sk_nil 2 5217851247301 7579205828070400 279 NB (by decide +kernel) rfl (by decide))

private theorem near719 : Good 2 5293199279753 7688259149337600 283 NB :=
  (chkN_sound [] sk_nil 2 5293199279753 7688259149337600 283 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 2 5330873295979 7742785809971200 285 NB :=
  (chkN_sound [] sk_nil 2 5330873295979 7742785809971200 285 NB (by decide +kernel) rfl (by decide))

private theorem near721 : Good 2 5443895344657 7906365791872000 291 NB :=
  (chkN_sound [] sk_nil 2 5443895344657 7906365791872000 291 NB (by decide +kernel) rfl (by decide))

private theorem near722 : Good 2 5858309523143 8506159058841600 313 NB :=
  (chkN_sound [] sk_nil 2 5858309523143 8506159058841600 313 NB (by decide +kernel) rfl (by decide))

private theorem near723 : Good 2 5895983539369 8560685719475200 315 NB :=
  (chkN_sound [] sk_nil 2 5895983539369 8560685719475200 315 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 2 5971331571821 8669739040742400 319 NB :=
  (chkN_sound [] sk_nil 2 5971331571821 8669739040742400 319 NB (by decide +kernel) rfl (by decide))

private theorem near725 : Good 2 6235049685403 9051425665177600 333 NB :=
  (chkN_sound [] sk_nil 2 6235049685403 9051425665177600 333 NB (by decide +kernel) rfl (by decide))

private theorem near726 : Good 2 6348071734081 9215005647078400 339 NB :=
  (chkN_sound [] sk_nil 2 6348071734081 9215005647078400 339 NB (by decide +kernel) rfl (by decide))

private theorem near727 : Good 2 6536441815211 9487638950246400 349 NB :=
  (chkN_sound [] sk_nil 2 6536441815211 9487638950246400 349 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near728 : Good 3 18837008113 27263330316800 33 NB :=
  (good_split (chkN_sound [(2, 2844388225063, 4144026208153600, 153), (2, 2957410273741, 4307606190054400, 159), (2, 3070432322419, 4471186171955200, 165), (2, 3258802403549, 4743819475123200, 175), (2, 3597868549583, 5234559420825600, 193), (2, 3635542565809, 5289086081459200, 195), (2, 3748564614487, 5452666063360000, 201), (2, 3974608711843, 5779826027161600, 213), (2, 4276000841651, 6216039312230400, 229), (2, 4313674857877, 6270565972864000, 231)] (sk_cons near708 (sk_cons near709 (sk_cons near710 (sk_cons near711 (sk_cons near712 (sk_cons near713 (sk_cons near714 (sk_cons near715 (sk_cons near716 (sk_cons near717 sk_nil)))))))))) 3 18837008113 27263330316800 33 231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5217851247301, 7579205828070400, 279), (2, 5293199279753, 7688259149337600, 283), (2, 5330873295979, 7742785809971200, 285), (2, 5443895344657, 7906365791872000, 291), (2, 5858309523143, 8506159058841600, 313), (2, 5895983539369, 8560685719475200, 315), (2, 5971331571821, 8669739040742400, 319), (2, 6235049685403, 9051425665177600, 333), (2, 6348071734081, 9215005647078400, 339), (2, 6536441815211, 9487638950246400, 349)] (sk_cons near718 (sk_cons near719 (sk_cons near720 (sk_cons near721 (sk_cons near722 (sk_cons near723 (sk_cons near724 (sk_cons near725 (sk_cons near726 (sk_cons near727 sk_nil)))))))))) 3 18837008113 27263330316800 231 349 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 18837008113 27263330316800 349 NB (by decide +kernel) rfl (by decide))))

private theorem near729 : Good 2 2270770945751 3302270884622400 103 NB :=
  (chkN_sound [] sk_nil 2 2270770945751 3302270884622400 103 NB (by decide +kernel) rfl (by decide))

private theorem near730 : Good 2 2315736707053 3367021294124800 105 NB :=
  (chkN_sound [] sk_nil 2 2315736707053 3367021294124800 105 NB (by decide +kernel) rfl (by decide))

private theorem near731 : Good 2 3080154649187 4467778255665600 139 NB :=
  (chkN_sound [] sk_nil 2 3080154649187 4467778255665600 139 NB (by decide +kernel) rfl (by decide))

private theorem near732 : Good 2 3349949216999 4856280712680000 151 NB :=
  (chkN_sound [] sk_nil 2 3349949216999 4856280712680000 151 NB (by decide +kernel) rfl (by decide))

private theorem near733 : Good 2 3394914978301 4921031122182400 153 NB :=
  (chkN_sound [] sk_nil 2 3394914978301 4921031122182400 153 NB (by decide +kernel) rfl (by decide))

private theorem near734 : Good 2 3529812262207 5115282350689600 159 NB :=
  (chkN_sound [] sk_nil 2 3529812262207 5115282350689600 159 NB (by decide +kernel) rfl (by decide))

private theorem near735 : Good 2 3664709546113 5309533579196800 165 NB :=
  (chkN_sound [] sk_nil 2 3664709546113 5309533579196800 165 NB (by decide +kernel) rfl (by decide))

private theorem near736 : Good 2 4294230204341 6216039312230400 193 NB :=
  (chkN_sound [] sk_nil 2 4294230204341 6216039312230400 193 NB (by decide +kernel) rfl (by decide))

private theorem near737 : Good 2 4339195965643 6280789721732800 195 NB :=
  (chkN_sound [] sk_nil 2 4339195965643 6280789721732800 195 NB (by decide +kernel) rfl (by decide))

private theorem near738 : Good 2 4474093249549 6475040950240000 201 NB :=
  (chkN_sound [] sk_nil 2 4474093249549 6475040950240000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near739 : Good 3 22482880651 32375204751200 39 NB :=
  (good_split (chkN_sound [(2, 2270770945751, 3302270884622400, 103), (2, 2315736707053, 3367021294124800, 105), (2, 3080154649187, 4467778255665600, 139), (2, 3349949216999, 4856280712680000, 151), (2, 3394914978301, 4921031122182400, 153), (2, 3529812262207, 5115282350689600, 159), (2, 3664709546113, 5309533579196800, 165), (2, 4294230204341, 6216039312230400, 193), (2, 4339195965643, 6280789721732800, 195), (2, 4474093249549, 6475040950240000, 201)] (sk_cons near729 (sk_cons near730 (sk_cons near731 (sk_cons near732 (sk_cons near733 (sk_cons near734 (sk_cons near735 (sk_cons near736 (sk_cons near737 (sk_cons near738 sk_nil)))))))))) 3 22482880651 32375204751200 39 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22482880651 32375204751200 201 NB (by decide +kernel) rfl (by decide)))

private theorem near740 : Good 2 1742119427741 2535489719462400 63 NB :=
  (chkN_sound [] sk_nil 2 1742119427741 2535489719462400 63 NB (by decide +kernel) rfl (by decide))

private theorem near741 : Good 2 2256187455599 3271599638016000 81 NB :=
  (chkN_sound [] sk_nil 2 2256187455599 3271599638016000 81 NB (by decide +kernel) rfl (by decide))

private theorem near742 : Good 2 2941611492743 4253079529420800 105 NB :=
  (chkN_sound [] sk_nil 2 2941611492743 4253079529420800 105 NB (by decide +kernel) rfl (by decide))

private theorem near743 : Good 2 4483815576317 6461409285081600 159 NB :=
  (chkN_sound [] sk_nil 2 4483815576317 6461409285081600 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near744 : Good 3 28559334881 40894995475200 49 NB :=
  (good_split (chkN_sound [(2, 1742119427741, 2535489719462400, 63), (2, 2256187455599, 3271599638016000, 81), (2, 2941611492743, 4253079529420800, 105), (2, 4483815576317, 6461409285081600, 159)] (sk_cons near740 (sk_cons near741 (sk_cons near742 (sk_cons near743 sk_nil)))) 3 28559334881 40894995475200 49 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 28559334881 40894995475200 159 NB (by decide +kernel) rfl (by decide)))

private theorem near745 : Good 3 35851079957 51118744344000 61 NB :=
  (chkN_sound [] sk_nil 3 35851079957 51118744344000 61 NB (by decide +kernel) rfl (by decide))

private theorem near746 : Good 3 37066370803 52822702488800 63 NB :=
  (chkN_sound [] sk_nil 3 37066370803 52822702488800 63 NB (by decide +kernel) rfl (by decide))

private theorem near747 : Good 3 44358115879 63046451357600 75 NB :=
  (chkN_sound [] sk_nil 3 44358115879 63046451357600 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near748 : Good 4 607645423 851979072400 17 NB :=
  (good_split (chkN_sound [(3, 17621717267, 25559372172000, 31), (3, 18837008113, 27263330316800, 33), (3, 22482880651, 32375204751200, 39), (3, 28559334881, 40894995475200, 49), (3, 35851079957, 51118744344000, 61), (3, 37066370803, 52822702488800, 63), (3, 44358115879, 63046451357600, 75)] (sk_cons near707 (sk_cons near728 (sk_cons near739 (sk_cons near744 (sk_cons near745 (sk_cons near746 (sk_cons near747 sk_nil))))))) 4 607645423 851979072400 17 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 607645423 851979072400 81 NB (by decide +kernel) rfl (by decide)))

private theorem near749 : Good 4 6684099653 9371770233600 17 NB :=
  (chkN_sound [] sk_nil 4 6684099653 9371770233600 17 NB (by decide +kernel) rfl (by decide))

private theorem near750 : Good 4 808776058013 1133984203512000 17 NB :=
  (chkN_sound [] sk_nil 4 808776058013 1133984203512000 17 NB (by decide +kernel) rfl (by decide))

private theorem near751 : Good 4 8896536638143 12473826239069200 17 NB :=
  (chkN_sound [] sk_nil 4 8896536638143 12473826239069200 17 NB (by decide +kernel) rfl (by decide))

private theorem near752 : Good 2 3599358877037 5245063744123488 489 NB :=
  (chkN_sound [] sk_nil 2 3599358877037 5245063744123488 489 NB (by decide +kernel) rfl (by decide))

private theorem near753 : Good 2 3643704160943 5309552232780744 495 NB :=
  (chkN_sound [] sk_nil 2 3643704160943 5309552232780744 495 NB (by decide +kernel) rfl (by decide))

private theorem near754 : Good 2 3688049444849 5374040721438000 501 NB :=
  (chkN_sound [] sk_nil 2 3688049444849 5374040721438000 501 NB (by decide +kernel) rfl (by decide))

private theorem near755 : Good 2 3909775864379 5696483164724280 531 NB :=
  (chkN_sound [] sk_nil 2 3909775864379 5696483164724280 531 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near756 : Good 3 7390880651 10748081442876 25 NB :=
  (good_split (chkN_sound [(2, 3599358877037, 5245063744123488, 489), (2, 3643704160943, 5309552232780744, 495), (2, 3688049444849, 5374040721438000, 501), (2, 3909775864379, 5696483164724280, 531)] (sk_cons near752 (sk_cons near753 (sk_cons near754 (sk_cons near755 sk_nil)))) 3 7390880651 10748081442876 25 531 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7390880651 10748081442876 531 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near757 : Good 2 175938487571 256341784661196 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 175938487571 256341784661196 91 1635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 175938487571 256341784661196 1635 2599 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 175938487571 256341784661196 2599 NB (by decide +kernel) rfl (by decide))))

private theorem near758 : Good 2 226581051851 329682861985308 103 NB :=
  (chkN_sound [] sk_nil 2 226581051851 329682861985308 103 NB (by decide +kernel) rfl (by decide))

private theorem near759 : Good 2 2287800053 3327867382944 105 NB :=
  (chkN_sound [] sk_nil 2 2287800053 3327867382944 105 NB (by decide +kernel) rfl (by decide))

private theorem near760 : Good 2 45497968310333 66065847245399040 129 NB :=
  (chkN_sound [] sk_nil 2 45497968310333 66065847245399040 129 NB (by decide +kernel) rfl (by decide))

private theorem near761 : Good 2 3620499113 5247790873104 165 NB :=
  (chkN_sound [] sk_nil 2 3620499113 5247790873104 165 NB (by decide +kernel) rfl (by decide))

private theorem near762 : Good 2 664772502779 963257613738108 175 NB :=
  (chkN_sound [] sk_nil 2 664772502779 963257613738108 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near763 : Good 3 22211651 31998724836 31 NB :=
  (good_split (chkN_sound [(2, 175938487571, 256341784661196, 91), (2, 226581051851, 329682861985308, 103), (2, 2287800053, 3327867382944, 105), (2, 45497968310333, 66065847245399040, 129)] (sk_cons near757 (sk_cons near758 (sk_cons near759 (sk_cons near760 sk_nil)))) 3 22211651 31998724836 31 129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3620499113, 5247790873104, 165), (2, 664772502779, 963257613738108, 175)] (sk_cons near761 (sk_cons near762 sk_nil)) 3 22211651 31998724836 129 189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22211651 31998724836 189 NB (by decide +kernel) rfl (by decide))))

private theorem near764 : Good 2 1924039844573 2798851091353824 105 NB :=
  (chkN_sound [] sk_nil 2 1924039844573 2798851091353824 105 NB (by decide +kernel) rfl (by decide))

private theorem near765 : Good 2 3605239708763 5220933766563864 195 NB :=
  (chkN_sound [] sk_nil 2 3605239708763 5220933766563864 195 NB (by decide +kernel) rfl (by decide))

private theorem near766 : Good 2 3717319699709 5382405944911200 201 NB :=
  (chkN_sound [] sk_nil 2 3717319699709 5382405944911200 201 NB (by decide +kernel) rfl (by decide))

private theorem near767 : Good 2 3941479681601 5705350301605872 213 NB :=
  (chkN_sound [] sk_nil 2 3941479681601 5705350301605872 213 NB (by decide +kernel) rfl (by decide))

private theorem near768 : Good 2 4277719654439 6189766836647880 231 NB :=
  (chkN_sound [] sk_nil 2 4277719654439 6189766836647880 231 NB (by decide +kernel) rfl (by decide))

private theorem near769 : Good 3 18679998491 26912029724556 31 NB :=
  (chkN_sound [(2, 1924039844573, 2798851091353824, 105), (2, 3605239708763, 5220933766563864, 195), (2, 3717319699709, 5382405944911200, 201), (2, 3941479681601, 5705350301605872, 213), (2, 4277719654439, 6189766836647880, 231)] (sk_cons near764 (sk_cons near765 (sk_cons near766 (sk_cons near767 (sk_cons near768 sk_nil))))) 3 18679998491 26912029724556 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near770 : Good 2 54855647 79941705216 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 54855647 79941705216 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 79941705216 1789 2695 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 54855647 79941705216 2695 3563 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 54855647 79941705216 3563 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near771 : Good 2 246246999383 358938256419840 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 246246999383 358938256419840 69 1789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 246246999383 358938256419840 1789 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near772 : Good 2 4127273381 6010910864256 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 4127273381 6010910864256 73 1397 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4127273381 6010910864256 1397 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near773 : Good 2 59768093 86995385088 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 59768093 86995385088 75 1083 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 59768093 86995385088 1083 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near774 : Good 2 318504167597 463685402519040 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 318504167597 463685402519040 75 1303 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 318504167597 463685402519040 1303 NB (by decide +kernel) rfl (by decide)))

private theorem near775 : Good 2 64680539 94049064960 81 NB :=
  (chkN_sound [] sk_nil 2 64680539 94049064960 81 NB (by decide +kernel) rfl (by decide))

private theorem near776 : Good 2 403671243899 587054263480320 81 NB :=
  (chkN_sound [] sk_nil 2 403671243899 587054263480320 81 NB (by decide +kernel) rfl (by decide))

private theorem near777 : Good 2 5640306749 8197551624576 85 NB :=
  (chkN_sound [] sk_nil 2 5640306749 8197551624576 85 NB (by decide +kernel) rfl (by decide))

private theorem near778 : Good 2 8351976941 12112343953536 103 NB :=
  (chkN_sound [] sk_nil 2 8351976941 12112343953536 103 NB (by decide +kernel) rfl (by decide))

private theorem near779 : Good 2 84330323 122263784448 105 NB :=
  (chkN_sound [] sk_nil 2 84330323 122263784448 105 NB (by decide +kernel) rfl (by decide))

private theorem near780 : Good 2 894660396707 1297218752993280 105 NB :=
  (chkN_sound [] sk_nil 2 894660396707 1297218752993280 105 NB (by decide +kernel) rfl (by decide))

private theorem near781 : Good 2 123629891 178693223424 153 NB :=
  (chkN_sound [] sk_nil 2 123629891 178693223424 153 NB (by decide +kernel) rfl (by decide))

private theorem near782 : Good 2 128542337 185746903296 159 NB :=
  (chkN_sound [] sk_nil 2 128542337 185746903296 159 NB (by decide +kernel) rfl (by decide))

private theorem near783 : Good 2 3168440064713 4578661166246400 159 NB :=
  (chkN_sound [] sk_nil 2 3168440064713 4578661166246400 159 NB (by decide +kernel) rfl (by decide))

private theorem near784 : Good 2 133454783 192800583168 165 NB :=
  (chkN_sound [] sk_nil 2 133454783 192800583168 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near785 : Good 3 818741 1175613312 33 NB :=
  (good_split (chkN_sound [(2, 54855647, 79941705216, 69), (2, 246246999383, 358938256419840, 69), (2, 4127273381, 6010910864256, 73), (2, 59768093, 86995385088, 75), (2, 318504167597, 463685402519040, 75), (2, 64680539, 94049064960, 81), (2, 403671243899, 587054263480320, 81), (2, 5640306749, 8197551624576, 85), (2, 8351976941, 12112343953536, 103), (2, 84330323, 122263784448, 105), (2, 894660396707, 1297218752993280, 105)] (sk_cons near770 (sk_cons near771 (sk_cons near772 (sk_cons near773 (sk_cons near774 (sk_cons near775 (sk_cons near776 (sk_cons near777 (sk_cons near778 (sk_cons near779 (sk_cons near780 sk_nil))))))))))) 3 818741 1175613312 33 105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 123629891, 178693223424, 153), (2, 128542337, 185746903296, 159), (2, 3168440064713, 4578661166246400, 159), (2, 133454783, 192800583168, 165)] (sk_cons near781 (sk_cons near782 (sk_cons near783 (sk_cons near784 sk_nil)))) 3 818741 1175613312 105 167 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 818741 1175613312 167 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near786 : Good 2 57437137373 83689560454656 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 57437137373 83689560454656 75 1699 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 57437137373 83689560454656 1699 2651 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 57437137373 83689560454656 2651 NB (by decide +kernel) rfl (by decide))))

private theorem near787 : Good 2 62157997979 90475200491520 81 NB :=
  (chkN_sound [] sk_nil 2 62157997979 90475200491520 81 NB (by decide +kernel) rfl (by decide))

private theorem near788 : Good 2 8026249840301 11652074883301632 103 NB :=
  (chkN_sound [] sk_nil 2 8026249840301 11652074883301632 103 NB (by decide +kernel) rfl (by decide))

private theorem near789 : Good 2 81041440403 117617760638976 105 NB :=
  (chkN_sound [] sk_nil 2 81041440403 117617760638976 105 NB (by decide +kernel) rfl (by decide))

private theorem near790 : Good 2 10046778179669 14569900099153152 115 NB :=
  (chkN_sound [] sk_nil 2 10046778179669 14569900099153152 115 NB (by decide +kernel) rfl (by decide))

private theorem near791 : Good 2 99924882827 144760320786432 129 NB :=
  (chkN_sound [] sk_nil 2 99924882827 144760320786432 129 NB (by decide +kernel) rfl (by decide))

private theorem near792 : Good 2 13502448143261 19557345526248192 133 NB :=
  (chkN_sound [] sk_nil 2 13502448143261 19557345526248192 133 NB (by decide +kernel) rfl (by decide))

private theorem near793 : Good 2 118808325251 171902880933888 153 NB :=
  (chkN_sound [] sk_nil 2 118808325251 171902880933888 153 NB (by decide +kernel) rfl (by decide))

private theorem near794 : Good 2 123529185857 178688520970752 159 NB :=
  (chkN_sound [] sk_nil 2 123529185857 178688520970752 159 NB (by decide +kernel) rfl (by decide))

private theorem near795 : Good 2 128250046463 185474161007616 165 NB :=
  (chkN_sound [] sk_nil 2 128250046463 185474161007616 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near796 : Good 3 786810101 1130940006144 33 NB :=
  (good_split (chkN_sound [(2, 57437137373, 83689560454656, 75), (2, 62157997979, 90475200491520, 81), (2, 8026249840301, 11652074883301632, 103), (2, 81041440403, 117617760638976, 105), (2, 10046778179669, 14569900099153152, 115), (2, 99924882827, 144760320786432, 129), (2, 13502448143261, 19557345526248192, 133), (2, 118808325251, 171902880933888, 153), (2, 123529185857, 178688520970752, 159), (2, 128250046463, 185474161007616, 165)] (sk_cons near786 (sk_cons near787 (sk_cons near788 (sk_cons near789 (sk_cons near790 (sk_cons near791 (sk_cons near792 (sk_cons near793 (sk_cons near794 (sk_cons near795 sk_nil)))))))))) 3 786810101 1130940006144 33 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 786810101 1130940006144 165 NB (by decide +kernel) rfl (by decide)))

private theorem near797 : Good 2 3401657567 4943380501128 61 NB :=
  (chkN_sound [] sk_nil 2 3401657567 4943380501128 61 NB (by decide +kernel) rfl (by decide))

private theorem near798 : Good 2 13530252746087 19651515018096840 63 NB :=
  (chkN_sound [] sk_nil 2 13530252746087 19651515018096840 63 NB (by decide +kernel) rfl (by decide))

private theorem near799 : Good 2 65472869 94930774944 69 NB :=
  (chkN_sound [] sk_nil 2 65472869 94930774944 69 NB (by decide +kernel) rfl (by decide))

private theorem near800 : Good 2 293907708941 426239179498560 69 NB :=
  (chkN_sound [] sk_nil 2 293907708941 426239179498560 69 NB (by decide +kernel) rfl (by decide))

private theorem near801 : Good 2 19691816499047 28558026422444328 69 NB :=
  (chkN_sound [] sk_nil 2 19691816499047 28558026422444328 69 NB (by decide +kernel) rfl (by decide))

private theorem near802 : Good 2 4926100487 7137956651304 73 NB :=
  (chkN_sound [] sk_nil 2 4926100487 7137956651304 73 NB (by decide +kernel) rfl (by decide))

private theorem near803 : Good 2 27750959892887 40195729726910088 75 NB :=
  (chkN_sound [] sk_nil 2 27750959892887 40195729726910088 75 NB (by decide +kernel) rfl (by decide))

private theorem near804 : Good 2 77199353 111683264640 81 NB :=
  (chkN_sound [] sk_nil 2 77199353 111683264640 81 NB (by decide +kernel) rfl (by decide))

private theorem near805 : Good 2 481801162073 697126937882880 81 NB :=
  (chkN_sound [] sk_nil 2 481801162073 697126937882880 81 NB (by decide +kernel) rfl (by decide))

private theorem near806 : Good 2 6731979023 9734592554184 85 NB :=
  (chkN_sound [] sk_nil 2 6731979023 9734592554184 85 NB (by decide +kernel) rfl (by decide))

private theorem near807 : Good 2 46376603489447 67061725373201448 85 NB :=
  (chkN_sound [] sk_nil 2 46376603489447 67061725373201448 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near808 : Good 3 977207 1396040808 39 NB :=
  (good_split (chkN_sound [(2, 3401657567, 4943380501128, 61), (2, 13530252746087, 19651515018096840, 63), (2, 65472869, 94930774944, 69), (2, 293907708941, 426239179498560, 69), (2, 19691816499047, 28558026422444328, 69), (2, 4926100487, 7137956651304, 73), (2, 27750959892887, 40195729726910088, 75), (2, 77199353, 111683264640, 81), (2, 481801162073, 697126937882880, 81), (2, 6731979023, 9734592554184, 85), (2, 46376603489447, 67061725373201448, 85)] (sk_cons near797 (sk_cons near798 (sk_cons near799 (sk_cons near800 (sk_cons near801 (sk_cons near802 (sk_cons near803 (sk_cons near804 (sk_cons near805 (sk_cons near806 (sk_cons near807 sk_nil))))))))))) 3 977207 1396040808 39 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 977207 1396040808 85 NB (by decide +kernel) rfl (by decide)))

private theorem near809 : Good 2 89632357661 130055161673280 69 NB :=
  (chkN_sound [] sk_nil 2 89632357661 130055161673280 69 NB (by decide +kernel) rfl (by decide))

private theorem near810 : Good 2 6743831566703 9779000612286480 73 NB :=
  (chkN_sound [] sk_nil 2 6743831566703 9779000612286480 73 NB (by decide +kernel) rfl (by decide))

private theorem near811 : Good 2 105685914257 153006072556800 81 NB :=
  (chkN_sound [] sk_nil 2 105685914257 153006072556800 81 NB (by decide +kernel) rfl (by decide))

private theorem near812 : Good 2 10596685149743 15321645590656560 91 NB :=
  (chkN_sound [] sk_nil 2 10596685149743 15321645590656560 91 NB (by decide +kernel) rfl (by decide))

private theorem near813 : Good 2 13646860902983 19705269569408880 103 NB :=
  (chkN_sound [] sk_nil 2 13646860902983 19705269569408880 103 NB (by decide +kernel) rfl (by decide))

private theorem near814 : Good 2 137793027449 198907894323840 105 NB :=
  (chkN_sound [] sk_nil 2 137793027449 198907894323840 105 NB (by decide +kernel) rfl (by decide))

private theorem near815 : Good 2 17082322014527 24639715409365680 115 NB :=
  (chkN_sound [] sk_nil 2 17082322014527 24639715409365680 115 NB (by decide +kernel) rfl (by decide))

private theorem near816 : Good 2 169900140641 244809716090880 129 NB :=
  (chkN_sound [] sk_nil 2 169900140641 244809716090880 129 NB (by decide +kernel) rfl (by decide))

private theorem near817 : Good 2 22957923728663 33074175159059280 133 NB :=
  (chkN_sound [] sk_nil 2 22957923728663 33074175159059280 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near818 : Good 3 1337796383 1912575906960 39 NB :=
  (good_split (chkN_sound [(2, 89632357661, 130055161673280, 69), (2, 6743831566703, 9779000612286480, 73), (2, 105685914257, 153006072556800, 81), (2, 10596685149743, 15321645590656560, 91), (2, 13646860902983, 19705269569408880, 103), (2, 137793027449, 198907894323840, 105), (2, 17082322014527, 24639715409365680, 115), (2, 169900140641, 244809716090880, 129), (2, 22957923728663, 33074175159059280, 133)] (sk_cons near809 (sk_cons near810 (sk_cons near811 (sk_cons near812 (sk_cons near813 (sk_cons near814 (sk_cons near815 (sk_cons near816 (sk_cons near817 sk_nil))))))))) 3 1337796383 1912575906960 39 139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1337796383 1912575906960 139 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near819 : Good 2 98072732219 142866811857876 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 98072732219 142866811857876 49 1503 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 98072732219 142866811857876 1503 NB (by decide +kernel) rfl (by decide)))

private theorem near820 : Good 2 2974591697 4304361190224 69 NB :=
  (chkN_sound [] sk_nil 2 2974591697 4304361190224 69 NB (by decide +kernel) rfl (by decide))

private theorem near821 : Good 2 13352942127833 19326581744105760 69 NB :=
  (chkN_sound [] sk_nil 2 13352942127833 19326581744105760 69 NB (by decide +kernel) rfl (by decide))

private theorem near822 : Good 2 223804727531 323649981847284 73 NB :=
  (chkN_sound [] sk_nil 2 223804727531 323649981847284 73 NB (by decide +kernel) rfl (by decide))

private theorem near823 : Good 2 3240973043 4684157765832 75 NB :=
  (chkN_sound [] sk_nil 2 3240973043 4684157765832 75 NB (by decide +kernel) rfl (by decide))

private theorem near824 : Good 2 3507354389 5063954341440 81 NB :=
  (chkN_sound [] sk_nil 2 3507354389 5063954341440 81 NB (by decide +kernel) rfl (by decide))

private theorem near825 : Good 2 305850182099 441386920285764 85 NB :=
  (chkN_sound [] sk_nil 2 305850182099 441386920285764 85 NB (by decide +kernel) rfl (by decide))

private theorem near826 : Good 2 351667773611 507091727865948 91 NB :=
  (chkN_sound [] sk_nil 2 351667773611 507091727865948 91 NB (by decide +kernel) rfl (by decide))

private theorem near827 : Good 2 452892685091 652174019748204 103 NB :=
  (chkN_sound [] sk_nil 2 452892685091 652174019748204 103 NB (by decide +kernel) rfl (by decide))

private theorem near828 : Good 2 4572879773 6583140643872 105 NB :=
  (chkN_sound [] sk_nil 2 4572879773 6583140643872 105 NB (by decide +kernel) rfl (by decide))

private theorem near829 : Good 2 48513681511757 69847122231481920 105 NB :=
  (chkN_sound [] sk_nil 2 48513681511757 69847122231481920 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near830 : Good 3 44396891 63299429268 43 NB :=
  (good_split (chkN_sound [(2, 98072732219, 142866811857876, 49), (2, 2974591697, 4304361190224, 69), (2, 13352942127833, 19326581744105760, 69), (2, 223804727531, 323649981847284, 73), (2, 3240973043, 4684157765832, 75), (2, 3507354389, 5063954341440, 81), (2, 305850182099, 441386920285764, 85), (2, 351667773611, 507091727865948, 91), (2, 452892685091, 652174019748204, 103), (2, 4572879773, 6583140643872, 105), (2, 48513681511757, 69847122231481920, 105)] (sk_cons near819 (sk_cons near820 (sk_cons near821 (sk_cons near822 (sk_cons near823 (sk_cons near824 (sk_cons near825 (sk_cons near826 (sk_cons near827 (sk_cons near828 (sk_cons near829 sk_nil))))))))))) 3 44396891 63299429268 43 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 44396891 63299429268 105 NB (by decide +kernel) rfl (by decide)))

private theorem near831 : Good 3 74631173771 106407883591980 43 NB :=
  (chkN_sound [] sk_nil 3 74631173771 106407883591980 43 NB (by decide +kernel) rfl (by decide))

private theorem near832 : Good 3 90293953211 128590090321116 45 NB :=
  (chkN_sound [] sk_nil 3 90293953211 128590090321116 45 NB (by decide +kernel) rfl (by decide))

private theorem near833 : Good 2 401917342211 578183563020876 85 NB :=
  (chkN_sound [] sk_nil 2 401917342211 578183563020876 85 NB (by decide +kernel) rfl (by decide))

private theorem near834 : Good 2 462126181979 664251903536532 91 NB :=
  (chkN_sound [] sk_nil 2 462126181979 664251903536532 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near835 : Good 3 58341899 82917476412 49 NB :=
  (good_split (chkN_sound [(2, 401917342211, 578183563020876, 85), (2, 462126181979, 664251903536532, 91)] (sk_cons near833 (sk_cons near834 sk_nil)) 3 58341899 82917476412 49 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 58341899 82917476412 91 NB (by decide +kernel) rfl (by decide)))

private theorem near836 : Good 3 91936691 130088960556 61 NB :=
  (chkN_sound [] sk_nil 3 91936691 130088960556 61 NB (by decide +kernel) rfl (by decide))

private theorem near837 : Good 3 1611071 2277750792 63 NB :=
  (chkN_sound [] sk_nil 3 1611071 2277750792 63 NB (by decide +kernel) rfl (by decide))

private theorem near838 : Good 3 7943451593 11216820513120 69 NB :=
  (chkN_sound [] sk_nil 3 7943451593 11216820513120 69 NB (by decide +kernel) rfl (by decide))

private theorem near839 : Good 3 133137851 187840964508 73 NB :=
  (chkN_sound [] sk_nil 3 133137851 187840964508 73 NB (by decide +kernel) rfl (by decide))

private theorem near840 : Good 3 1928003 2718605784 75 NB :=
  (chkN_sound [] sk_nil 3 1928003 2718605784 75 NB (by decide +kernel) rfl (by decide))

private theorem near841 : Good 3 10274327987 14490168828720 75 NB :=
  (chkN_sound [] sk_nil 3 10274327987 14490168828720 75 NB (by decide +kernel) rfl (by decide))

private theorem near842 : Good 3 750025943051 1057782361234476 75 NB :=
  (chkN_sound [] sk_nil 3 750025943051 1057782361234476 75 NB (by decide +kernel) rfl (by decide))

private theorem near843 : Good 3 2086469 2939033280 81 NB :=
  (chkN_sound [] sk_nil 3 2086469 2939033280 81 NB (by decide +kernel) rfl (by decide))

private theorem near844 : Good 3 13021653029 18345445733760 81 NB :=
  (chkN_sound [] sk_nil 3 13021653029 18345445733760 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near845 : Good 4 26411 36737916 17 NB :=
  (good_split (chkN_sound [(3, 7390880651, 10748081442876, 25), (3, 22211651, 31998724836, 31), (3, 18679998491, 26912029724556, 31), (3, 818741, 1175613312, 33), (3, 786810101, 1130940006144, 33), (3, 977207, 1396040808, 39), (3, 1337796383, 1912575906960, 39), (3, 44396891, 63299429268, 43), (3, 74631173771, 106407883591980, 43), (3, 90293953211, 128590090321116, 45)] (sk_cons near756 (sk_cons near763 (sk_cons near769 (sk_cons near785 (sk_cons near796 (sk_cons near808 (sk_cons near818 (sk_cons near830 (sk_cons near831 (sk_cons near832 sk_nil)))))))))) 4 26411 36737916 17 45 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 58341899, 82917476412, 49), (3, 91936691, 130088960556, 61), (3, 1611071, 2277750792, 63), (3, 7943451593, 11216820513120, 69), (3, 133137851, 187840964508, 73), (3, 1928003, 2718605784, 75), (3, 10274327987, 14490168828720, 75), (3, 750025943051, 1057782361234476, 75), (3, 2086469, 2939033280, 81), (3, 13021653029, 18345445733760, 81)] (sk_cons near835 (sk_cons near836 (sk_cons near837 (sk_cons near838 (sk_cons near839 (sk_cons near840 (sk_cons near841 (sk_cons near842 (sk_cons near843 (sk_cons near844 sk_nil)))))))))) 4 26411 36737916 45 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 26411 36737916 81 NB (by decide +kernel) rfl (by decide))))

private theorem near846 : Good 2 728342247941 1061845684957824 273 NB :=
  (chkN_sound [] sk_nil 2 728342247941 1061845684957824 273 NB (by decide +kernel) rfl (by decide))

private theorem near847 : Good 2 744467906567 1085268751537776 279 NB :=
  (chkN_sound [] sk_nil 2 744467906567 1085268751537776 279 NB (by decide +kernel) rfl (by decide))

private theorem near848 : Good 2 760593565193 1108691818117728 285 NB :=
  (chkN_sound [] sk_nil 2 760593565193 1108691818117728 285 NB (by decide +kernel) rfl (by decide))

private theorem near849 : Good 2 841221858323 1225807151017488 315 NB :=
  (chkN_sound [] sk_nil 2 841221858323 1225807151017488 315 NB (by decide +kernel) rfl (by decide))

private theorem near850 : Good 2 889598834201 1296076350757344 333 NB :=
  (chkN_sound [] sk_nil 2 889598834201 1296076350757344 333 NB (by decide +kernel) rfl (by decide))

private theorem near851 : Good 2 905724492827 1319499417337296 339 NB :=
  (chkN_sound [] sk_nil 2 905724492827 1319499417337296 339 NB (by decide +kernel) rfl (by decide))

private theorem near852 : Good 2 970227127331 1413191683657104 363 NB :=
  (chkN_sound [] sk_nil 2 970227127331 1413191683657104 363 NB (by decide +kernel) rfl (by decide))

private theorem near853 : Good 2 986352785957 1436614750237056 369 NB :=
  (chkN_sound [] sk_nil 2 986352785957 1436614750237056 369 NB (by decide +kernel) rfl (by decide))

private theorem near854 : Good 2 1018604103209 1483460883396960 381 NB :=
  (chkN_sound [] sk_nil 2 1018604103209 1483460883396960 381 NB (by decide +kernel) rfl (by decide))

private theorem near855 : Good 2 1066981079087 1553730083136816 399 NB :=
  (chkN_sound [] sk_nil 2 1066981079087 1553730083136816 399 NB (by decide +kernel) rfl (by decide))

private theorem near856 : Good 2 1099232396339 1600576216296720 411 NB :=
  (chkN_sound [] sk_nil 2 1099232396339 1600576216296720 411 NB (by decide +kernel) rfl (by decide))

private theorem near857 : Good 2 1131483713591 1647422349456624 423 NB :=
  (chkN_sound [] sk_nil 2 1131483713591 1647422349456624 423 NB (by decide +kernel) rfl (by decide))

private theorem near858 : Good 2 1228237665347 2187960748936336 459 NB :=
  (chkN_sound [] sk_nil 2 1228237665347 2187960748936336 459 NB (by decide +kernel) rfl (by decide))

private theorem near859 : Good 2 1308865958477 1905076081836096 489 NB :=
  (chkN_sound [] sk_nil 2 1308865958477 1905076081836096 489 NB (by decide +kernel) rfl (by decide))

private theorem near860 : Good 2 1324991617103 1928499148416048 495 NB :=
  (chkN_sound [] sk_nil 2 1324991617103 1928499148416048 495 NB (by decide +kernel) rfl (by decide))

private theorem near861 : Good 2 1341117275729 1951922214996000 501 NB :=
  (chkN_sound [] sk_nil 2 1341117275729 1951922214996000 501 NB (by decide +kernel) rfl (by decide))

private theorem near862 : Good 2 1421745568859 2069037547895760 531 NB :=
  (chkN_sound [] sk_nil 2 1421745568859 2069037547895760 531 NB (by decide +kernel) rfl (by decide))

private theorem near863 : Good 2 1453996886111 2115883681055664 543 NB :=
  (chkN_sound [] sk_nil 2 1453996886111 2115883681055664 543 NB (by decide +kernel) rfl (by decide))

private theorem near864 : Good 2 1470122544737 2139306747635616 549 NB :=
  (chkN_sound [] sk_nil 2 1470122544737 2139306747635616 549 NB (by decide +kernel) rfl (by decide))

private theorem near865 : Good 2 1583002155119 2303268213695280 591 NB :=
  (chkN_sound [] sk_nil 2 1583002155119 2303268213695280 591 NB (by decide +kernel) rfl (by decide))

private theorem near866 : Good 2 1695881765501 2467229679754944 633 NB :=
  (chkN_sound [] sk_nil 2 1695881765501 2467229679754944 633 NB (by decide +kernel) rfl (by decide))

private theorem near867 : Good 2 1873264010387 2724883412134416 699 NB :=
  (chkN_sound [] sk_nil 2 1873264010387 2724883412134416 699 NB (by decide +kernel) rfl (by decide))

private theorem near868 : Good 2 1905515327639 2771729545294320 711 NB :=
  (chkN_sound [] sk_nil 2 1905515327639 2771729545294320 711 NB (by decide +kernel) rfl (by decide))

private theorem near869 : Good 2 1970017962143 2865421811614128 735 NB :=
  (chkN_sound [] sk_nil 2 1970017962143 2865421811614128 735 NB (by decide +kernel) rfl (by decide))

private theorem near870 : Good 2 1986143620769 2888844878194080 741 NB :=
  (chkN_sound [] sk_nil 2 1986143620769 2888844878194080 741 NB (by decide +kernel) rfl (by decide))

private theorem near871 : Good 2 2018394938021 2935691011353984 753 NB :=
  (chkN_sound [] sk_nil 2 2018394938021 2935691011353984 753 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near872 : Good 3 2687609771 3903844429992 31 NB :=
  (good_split (chkN_sound [(2, 728342247941, 1061845684957824, 273), (2, 744467906567, 1085268751537776, 279), (2, 760593565193, 1108691818117728, 285), (2, 841221858323, 1225807151017488, 315), (2, 889598834201, 1296076350757344, 333), (2, 905724492827, 1319499417337296, 339), (2, 970227127331, 1413191683657104, 363), (2, 986352785957, 1436614750237056, 369), (2, 1018604103209, 1483460883396960, 381), (2, 1066981079087, 1553730083136816, 399)] (sk_cons near846 (sk_cons near847 (sk_cons near848 (sk_cons near849 (sk_cons near850 (sk_cons near851 (sk_cons near852 (sk_cons near853 (sk_cons near854 (sk_cons near855 sk_nil)))))))))) 3 2687609771 3903844429992 31 399 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1099232396339, 1600576216296720, 411), (2, 1131483713591, 1647422349456624, 423), (2, 1228237665347, 2187960748936336, 459), (2, 1308865958477, 1905076081836096, 489), (2, 1324991617103, 1928499148416048, 495), (2, 1341117275729, 1951922214996000, 501), (2, 1421745568859, 2069037547895760, 531), (2, 1453996886111, 2115883681055664, 543), (2, 1470122544737, 2139306747635616, 549), (2, 1583002155119, 2303268213695280, 591)] (sk_cons near856 (sk_cons near857 (sk_cons near858 (sk_cons near859 (sk_cons near860 (sk_cons near861 (sk_cons near862 (sk_cons near863 (sk_cons near864 (sk_cons near865 sk_nil)))))))))) 3 2687609771 3903844429992 399 591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1695881765501, 2467229679754944, 633)] (sk_cons near866 sk_nil) 3 2687609771 3903844429992 591 637 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1873264010387, 2724883412134416, 699), (2, 1905515327639, 2771729545294320, 711), (2, 1970017962143, 2865421811614128, 735), (2, 1986143620769, 2888844878194080, 741), (2, 2018394938021, 2935691011353984, 753)] (sk_cons near867 (sk_cons near868 (sk_cons near869 (sk_cons near870 (sk_cons near871 sk_nil))))) 3 2687609771 3903844429992 637 763 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2687609771 3903844429992 763 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near873 : Good 2 14959216811 21800573257728 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 14959216811 21800573257728 153 1873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14959216811 21800573257728 1873 3005 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14959216811 21800573257728 3005 3945 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14959216811 21800573257728 3945 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near874 : Good 2 15553622777 22661122202112 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 15553622777 22661122202112 159 1671 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 15553622777 22661122202112 1671 2643 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 15553622777 22661122202112 2643 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near875 : Good 2 16148028743 23521671146496 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 16148028743 23521671146496 165 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 16148028743 23521671146496 1515 NB (by decide +kernel) rfl (by decide)))

private theorem near876 : Good 2 19120058573 27824415868416 195 NB :=
  (chkN_sound [] sk_nil 2 19120058573 27824415868416 195 NB (by decide +kernel) rfl (by decide))

private theorem near877 : Good 2 19714464539 28684964812800 201 NB :=
  (chkN_sound [] sk_nil 2 19714464539 28684964812800 201 NB (by decide +kernel) rfl (by decide))

private theorem near878 : Good 2 20903276471 30406062701568 213 NB :=
  (chkN_sound [] sk_nil 2 20903276471 30406062701568 213 NB (by decide +kernel) rfl (by decide))

private theorem near879 : Good 2 5104857503669 7423238619080448 229 NB :=
  (chkN_sound [] sk_nil 2 5104857503669 7423238619080448 229 NB (by decide +kernel) rfl (by decide))

private theorem near880 : Good 2 22686494369 32987709534720 231 NB :=
  (chkN_sound [] sk_nil 2 22686494369 32987709534720 231 NB (by decide +kernel) rfl (by decide))

private theorem near881 : Good 2 5658843863981 8226991333135104 241 NB :=
  (chkN_sound [] sk_nil 2 5658843863981 8226991333135104 241 NB (by decide +kernel) rfl (by decide))

private theorem near882 : Good 2 27441742097 39872101089792 279 NB :=
  (chkN_sound [] sk_nil 2 27441742097 39872101089792 279 NB (by decide +kernel) rfl (by decide))

private theorem near883 : Good 2 7822481580221 11365413333303552 283 NB :=
  (chkN_sound [] sk_nil 2 7822481580221 11365413333303552 283 NB (by decide +kernel) rfl (by decide))

private theorem near884 : Good 2 28036148063 40732650034176 285 NB :=
  (chkN_sound [] sk_nil 2 28036148063 40732650034176 285 NB (by decide +kernel) rfl (by decide))

private theorem near885 : Good 2 28630554029 41593198978560 291 NB :=
  (chkN_sound [] sk_nil 2 28630554029 41593198978560 291 NB (by decide +kernel) rfl (by decide))

private theorem near886 : Good 2 39329861417 57083079977472 399 NB :=
  (chkN_sound [] sk_nil 2 39329861417 57083079977472 399 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near887 : Good 3 99067661 143424824064 33 NB :=
  (good_split (chkN_sound [(2, 14959216811, 21800573257728, 153), (2, 15553622777, 22661122202112, 159), (2, 16148028743, 23521671146496, 165), (2, 19120058573, 27824415868416, 195), (2, 19714464539, 28684964812800, 201), (2, 20903276471, 30406062701568, 213), (2, 5104857503669, 7423238619080448, 229), (2, 22686494369, 32987709534720, 231), (2, 5658843863981, 8226991333135104, 241)] (sk_cons near873 (sk_cons near874 (sk_cons near875 (sk_cons near876 (sk_cons near877 (sk_cons near878 (sk_cons near879 (sk_cons near880 (sk_cons near881 sk_nil))))))))) 3 99067661 143424824064 33 251 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 27441742097, 39872101089792, 279), (2, 7822481580221, 11365413333303552, 283), (2, 28036148063, 40732650034176, 285), (2, 28630554029, 41593198978560, 291)] (sk_cons near882 (sk_cons near883 (sk_cons near884 (sk_cons near885 sk_nil)))) 3 99067661 143424824064 251 297 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 39329861417, 57083079977472, 399)] (sk_cons near886 sk_nil) 3 99067661 143424824064 297 415 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 99067661 143424824064 415 NB (by decide +kernel) rfl (by decide)))))

private theorem near888 : Good 2 814569461783 1187620291610448 85 NB :=
  (chkN_sound [] sk_nil 2 814569461783 1187620291610448 85 NB (by decide +kernel) rfl (by decide))

private theorem near889 : Good 2 936595254287 1364409315372336 91 NB :=
  (chkN_sound [] sk_nil 2 936595254287 1364409315372336 91 NB (by decide +kernel) rfl (by decide))

private theorem near890 : Good 2 1206187121447 1754775830268528 103 NB :=
  (chkN_sound [] sk_nil 2 1206187121447 1754775830268528 103 NB (by decide +kernel) rfl (by decide))

private theorem near891 : Good 2 12178930841 17712965771904 105 NB :=
  (chkN_sound [] sk_nil 2 12178930841 17712965771904 105 NB (by decide +kernel) rfl (by decide))

private theorem near892 : Good 2 2029151768567 2945291510514768 133 NB :=
  (chkN_sound [] sk_nil 2 2029151768567 2945291510514768 133 NB (by decide +kernel) rfl (by decide))

private theorem near893 : Good 2 17854549097 25888180743552 153 NB :=
  (chkN_sound [] sk_nil 2 17854549097 25888180743552 153 NB (by decide +kernel) rfl (by decide))

private theorem near894 : Good 2 18564001379 26910082615008 159 NB :=
  (chkN_sound [] sk_nil 2 18564001379 26910082615008 159 NB (by decide +kernel) rfl (by decide))

private theorem near895 : Good 2 19273453661 27931984486464 165 NB :=
  (chkN_sound [] sk_nil 2 19273453661 27931984486464 165 NB (by decide +kernel) rfl (by decide))

private theorem near896 : Good 2 3297652448783 4778583467906832 169 NB :=
  (chkN_sound [] sk_nil 2 3297652448783 4778583467906832 169 NB (by decide +kernel) rfl (by decide))

private theorem near897 : Good 2 3538866224663 5127052006073328 175 NB :=
  (chkN_sound [] sk_nil 2 3538866224663 5127052006073328 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near898 : Good 3 118242047 170316978576 39 NB :=
  (good_split (chkN_sound [(2, 814569461783, 1187620291610448, 85), (2, 936595254287, 1364409315372336, 91), (2, 1206187121447, 1754775830268528, 103), (2, 12178930841, 17712965771904, 105), (2, 2029151768567, 2945291510514768, 133), (2, 17854549097, 25888180743552, 153), (2, 18564001379, 26910082615008, 159), (2, 19273453661, 27931984486464, 165), (2, 3297652448783, 4778583467906832, 169), (2, 3538866224663, 5127052006073328, 175)] (sk_cons near888 (sk_cons near889 (sk_cons near890 (sk_cons near891 (sk_cons near892 (sk_cons near893 (sk_cons near894 (sk_cons near895 (sk_cons near896 (sk_cons near897 sk_nil)))))))))) 3 118242047 170316978576 39 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 118242047 170316978576 175 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near899 : Good 2 392157738203 571467247431504 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 392157738203 571467247431504 75 1795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 392157738203 571467247431504 1795 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near900 : Good 2 424389881069 617802429655680 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 424389881069 617802429655680 81 1281 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 424389881069 617802429655680 1281 NB (by decide +kernel) rfl (by decide)))

private theorem near901 : Good 3 5372023811 7722530370696 43 NB :=
  (chkN_sound [(2, 392157738203, 571467247431504, 75), (2, 424389881069, 617802429655680, 81)] (sk_cons near899 (sk_cons near900 sk_nil)) 3 5372023811 7722530370696 43 NB (by decide +kernel) rfl (by decide))

private theorem near902 : Good 2 472977775193 687883384313952 69 NB :=
  (chkN_sound [] sk_nil 2 472977775193 687883384313952 69 NB (by decide +kernel) rfl (by decide))

private theorem near903 : Good 2 55917268019459 81038732231456904 91 NB :=
  (chkN_sound [] sk_nil 2 55917268019459 81038732231456904 91 NB (by decide +kernel) rfl (by decide))

private theorem near904 : Good 2 727115087237 1052056940715456 105 NB :=
  (chkN_sound [] sk_nil 2 727115087237 1052056940715456 105 NB (by decide +kernel) rfl (by decide))

private theorem near905 : Good 2 90141092708051 130323553531127112 115 NB :=
  (chkN_sound [] sk_nil 2 90141092708051 130323553531127112 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near906 : Good 3 7059369779 10115932122264 49 NB :=
  (good_split (chkN_sound [(2, 472977775193, 687883384313952, 69), (2, 55917268019459, 81038732231456904, 91), (2, 727115087237, 1052056940715456, 105), (2, 90141092708051, 130323553531127112, 115)] (sk_cons near902 (sk_cons near903 (sk_cons near904 (sk_cons near905 sk_nil)))) 3 7059369779 10115932122264 49 119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7059369779 10115932122264 119 NB (by decide +kernel) rfl (by decide)))

private theorem near907 : Good 3 11124339611 15870853187832 61 NB :=
  (chkN_sound [] sk_nil 3 11124339611 15870853187832 61 NB (by decide +kernel) rfl (by decide))

private theorem near908 : Good 3 214113977 304777751136 69 NB :=
  (chkN_sound [] sk_nil 3 214113977 304777751136 69 NB (by decide +kernel) rfl (by decide))

private theorem near909 : Good 3 16109679971 22916597669976 73 NB :=
  (chkN_sound [] sk_nil 3 16109679971 22916597669976 73 NB (by decide +kernel) rfl (by decide))

private theorem near910 : Good 3 233288363 331669905648 75 NB :=
  (chkN_sound [] sk_nil 3 233288363 331669905648 75 NB (by decide +kernel) rfl (by decide))

private theorem near911 : Good 3 252462749 358562060160 81 NB :=
  (chkN_sound [] sk_nil 3 252462749 358562060160 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near912 : Good 4 3195731 4482025752 17 NB :=
  (good_split (chkN_sound [(3, 2687609771, 3903844429992, 31), (3, 99067661, 143424824064, 33), (3, 118242047, 170316978576, 39), (3, 5372023811, 7722530370696, 43), (3, 7059369779, 10115932122264, 49), (3, 11124339611, 15870853187832, 61), (3, 214113977, 304777751136, 69), (3, 16109679971, 22916597669976, 73), (3, 233288363, 331669905648, 75), (3, 252462749, 358562060160, 81)] (sk_cons near872 (sk_cons near887 (sk_cons near898 (sk_cons near901 (sk_cons near906 (sk_cons near907 (sk_cons near908 (sk_cons near909 (sk_cons near910 (sk_cons near911 sk_nil)))))))))) 4 3195731 4482025752 17 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3195731 4482025752 81 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near913 : Good 2 215101457879 313581992705400 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 215101457879 313581992705400 213 1933 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 215101457879 313581992705400 1933 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near914 : Good 2 233451345281 340206878878500 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 233451345281 340206878878500 231 1951 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 233451345281 340206878878500 1951 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near915 : Good 2 276267749219 402331613282400 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 276267749219 402331613282400 273 1525 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 276267749219 402331613282400 1525 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near916 : Good 2 282384378353 411206575340100 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 282384378353 411206575340100 279 1471 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 282384378353 411206575340100 1471 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near917 : Good 2 288501007487 420081537397800 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 288501007487 420081537397800 285 1465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 288501007487 420081537397800 1465 NB (by decide +kernel) rfl (by decide)))

private theorem near918 : Good 2 319084153157 464456347686300 315 NB :=
  (chkN_sound [] sk_nil 2 319084153157 464456347686300 315 NB (by decide +kernel) rfl (by decide))

private theorem near919 : Good 2 337434040559 491081233859400 333 NB :=
  (chkN_sound [] sk_nil 2 337434040559 491081233859400 333 NB (by decide +kernel) rfl (by decide))

private theorem near920 : Good 2 343550669693 499956195917100 339 NB :=
  (chkN_sound [] sk_nil 2 343550669693 499956195917100 339 NB (by decide +kernel) rfl (by decide))

private theorem near921 : Good 2 368017186229 535456044147900 363 NB :=
  (chkN_sound [] sk_nil 2 368017186229 535456044147900 363 NB (by decide +kernel) rfl (by decide))

private theorem near922 : Good 2 374133815363 544331006205600 369 NB :=
  (chkN_sound [] sk_nil 2 374133815363 544331006205600 369 NB (by decide +kernel) rfl (by decide))

private theorem near923 : Good 2 386367073631 562080930321000 381 NB :=
  (chkN_sound [] sk_nil 2 386367073631 562080930321000 381 NB (by decide +kernel) rfl (by decide))

private theorem near924 : Good 2 429183477569 624205664724900 423 NB :=
  (chkN_sound [] sk_nil 2 429183477569 624205664724900 423 NB (by decide +kernel) rfl (by decide))

private theorem near925 : Good 2 465883252373 677455437071100 459 NB :=
  (chkN_sound [] sk_nil 2 465883252373 677455437071100 459 NB (by decide +kernel) rfl (by decide))

private theorem near926 : Good 2 496466398043 721830247359600 489 NB :=
  (chkN_sound [] sk_nil 2 496466398043 721830247359600 489 NB (by decide +kernel) rfl (by decide))

private theorem near927 : Good 2 502583027177 730705209417300 495 NB :=
  (chkN_sound [] sk_nil 2 502583027177 730705209417300 495 NB (by decide +kernel) rfl (by decide))

private theorem near928 : Good 2 618798980723 899329488513600 609 NB :=
  (chkN_sound [] sk_nil 2 618798980723 899329488513600 609 NB (by decide +kernel) rfl (by decide))

private theorem near929 : Good 2 624915609857 908204450571300 615 NB :=
  (chkN_sound [] sk_nil 2 624915609857 908204450571300 615 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near930 : Good 3 1019438189 1479160342950 31 NB :=
  (good_split (chkN_sound [(2, 215101457879, 313581992705400, 213), (2, 233451345281, 340206878878500, 231), (2, 276267749219, 402331613282400, 273), (2, 282384378353, 411206575340100, 279), (2, 288501007487, 420081537397800, 285), (2, 319084153157, 464456347686300, 315), (2, 337434040559, 491081233859400, 333), (2, 343550669693, 499956195917100, 339), (2, 368017186229, 535456044147900, 363), (2, 374133815363, 544331006205600, 369)] (sk_cons near913 (sk_cons near914 (sk_cons near915 (sk_cons near916 (sk_cons near917 (sk_cons near918 (sk_cons near919 (sk_cons near920 (sk_cons near921 (sk_cons near922 sk_nil)))))))))) 3 1019438189 1479160342950 31 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 386367073631, 562080930321000, 381), (2, 429183477569, 624205664724900, 423), (2, 465883252373, 677455437071100, 459), (2, 496466398043, 721830247359600, 489), (2, 502583027177, 730705209417300, 495)] (sk_cons near923 (sk_cons near924 (sk_cons near925 (sk_cons near926 (sk_cons near927 sk_nil))))) 3 1019438189 1479160342950 369 495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 618798980723, 899329488513600, 609), (2, 624915609857, 908204450571300, 615)] (sk_cons near928 (sk_cons near929 sk_nil)) 3 1019438189 1479160342950 495 619 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1019438189 1479160342950 619 NB (by decide +kernel) rfl (by decide)))))

private theorem near931 : Good 3 29563707481 42944955290315 31 NB :=
  (chkN_sound [] sk_nil 3 29563707481 42944955290315 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near932 : Good 2 162371896379 236665654872000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 162371896379 236665654872000 151 1871 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 162371896379 236665654872000 1871 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near933 : Good 2 164551384921 239821196936960 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 164551384921 239821196936960 153 1873 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 164551384921 239821196936960 1873 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near934 : Good 2 171089850547 249287823131840 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 171089850547 249287823131840 159 1687 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 171089850547 249287823131840 1687 2401 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 171089850547 249287823131840 2401 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near935 : Good 2 177628316173 258754449326720 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 177628316173 258754449326720 165 1465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 177628316173 258754449326720 1465 2201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 177628316173 258754449326720 2201 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near936 : Good 2 188525758883 274532159651520 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 188525758883 274532159651520 175 1415 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 188525758883 274532159651520 1415 NB (by decide +kernel) rfl (by decide)))

private theorem near937 : Good 2 208141155761 302932038236160 193 NB :=
  (chkN_sound [] sk_nil 2 208141155761 302932038236160 193 NB (by decide +kernel) rfl (by decide))

private theorem near938 : Good 2 210320644303 306087580301120 195 NB :=
  (chkN_sound [] sk_nil 2 210320644303 306087580301120 195 NB (by decide +kernel) rfl (by decide))

private theorem near939 : Good 2 216859109929 315554206496000 201 NB :=
  (chkN_sound [] sk_nil 2 216859109929 315554206496000 201 NB (by decide +kernel) rfl (by decide))

private theorem near940 : Good 2 229936041181 334487458885760 213 NB :=
  (chkN_sound [] sk_nil 2 229936041181 334487458885760 213 NB (by decide +kernel) rfl (by decide))

private theorem near941 : Good 2 249551438059 362887337470400 231 NB :=
  (chkN_sound [] sk_nil 2 249551438059 362887337470400 231 NB (by decide +kernel) rfl (by decide))

private theorem near942 : Good 2 295320697441 429153720834560 273 NB :=
  (chkN_sound [] sk_nil 2 295320697441 429153720834560 273 NB (by decide +kernel) rfl (by decide))

private theorem near943 : Good 2 301859163067 438620347029440 279 NB :=
  (chkN_sound [] sk_nil 2 301859163067 438620347029440 279 NB (by decide +kernel) rfl (by decide))

private theorem near944 : Good 2 306218140151 444931431159360 283 NB :=
  (chkN_sound [] sk_nil 2 306218140151 444931431159360 283 NB (by decide +kernel) rfl (by decide))

private theorem near945 : Good 2 308397628693 448086973224320 285 NB :=
  (chkN_sound [] sk_nil 2 308397628693 448086973224320 285 NB (by decide +kernel) rfl (by decide))

private theorem near946 : Good 2 314936094319 457553599419200 291 NB :=
  (chkN_sound [] sk_nil 2 314936094319 457553599419200 291 NB (by decide +kernel) rfl (by decide))

private theorem near947 : Good 2 338910468281 492264562133760 313 NB :=
  (chkN_sound [] sk_nil 2 338910468281 492264562133760 313 NB (by decide +kernel) rfl (by decide))

private theorem near948 : Good 2 341089956823 495420104198720 315 NB :=
  (chkN_sound [] sk_nil 2 341089956823 495420104198720 315 NB (by decide +kernel) rfl (by decide))

private theorem near949 : Good 2 345448933907 501731188328640 319 NB :=
  (chkN_sound [] sk_nil 2 345448933907 501731188328640 319 NB (by decide +kernel) rfl (by decide))

private theorem near950 : Good 2 360705353701 523819982783360 333 NB :=
  (chkN_sound [] sk_nil 2 360705353701 523819982783360 333 NB (by decide +kernel) rfl (by decide))

private theorem near951 : Good 2 367243819327 533286608978240 339 NB :=
  (chkN_sound [] sk_nil 2 367243819327 533286608978240 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near952 : Good 3 1089744271 1577771032480 33 NB :=
  (good_split (chkN_sound [(2, 162371896379, 236665654872000, 151), (2, 164551384921, 239821196936960, 153), (2, 171089850547, 249287823131840, 159), (2, 177628316173, 258754449326720, 165), (2, 188525758883, 274532159651520, 175), (2, 208141155761, 302932038236160, 193), (2, 210320644303, 306087580301120, 195), (2, 216859109929, 315554206496000, 201), (2, 229936041181, 334487458885760, 213), (2, 249551438059, 362887337470400, 231)] (sk_cons near932 (sk_cons near933 (sk_cons near934 (sk_cons near935 (sk_cons near936 (sk_cons near937 (sk_cons near938 (sk_cons near939 (sk_cons near940 (sk_cons near941 sk_nil)))))))))) 3 1089744271 1577771032480 33 231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 295320697441, 429153720834560, 273), (2, 301859163067, 438620347029440, 279), (2, 306218140151, 444931431159360, 283), (2, 308397628693, 448086973224320, 285), (2, 314936094319, 457553599419200, 291), (2, 338910468281, 492264562133760, 313), (2, 341089956823, 495420104198720, 315), (2, 345448933907, 501731188328640, 319), (2, 360705353701, 523819982783360, 333), (2, 367243819327, 533286608978240, 339)] (sk_cons near942 (sk_cons near943 (sk_cons near944 (sk_cons near945 (sk_cons near946 (sk_cons near947 (sk_cons near948 (sk_cons near949 (sk_cons near950 (sk_cons near951 sk_nil)))))))))) 3 1089744271 1577771032480 231 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1089744271 1577771032480 339 NB (by decide +kernel) rfl (by decide))))

private theorem near953 : Good 3 33782072401 48960207351645 33 NB :=
  (chkN_sound [] sk_nil 3 33782072401 48960207351645 33 NB (by decide +kernel) rfl (by decide))

private theorem near954 : Good 2 131366914217 191107516309140 103 NB :=
  (chkN_sound [] sk_nil 2 131366914217 191107516309140 103 NB (by decide +kernel) rfl (by decide))

private theorem near955 : Good 2 133968239251 194854722511280 105 NB :=
  (chkN_sound [] sk_nil 2 133968239251 194854722511280 105 NB (by decide +kernel) rfl (by decide))

private theorem near956 : Good 2 146974864421 213590753521980 115 NB :=
  (chkN_sound [] sk_nil 2 146974864421 213590753521980 115 NB (by decide +kernel) rfl (by decide))

private theorem near957 : Good 2 165184139659 239821196936960 129 NB :=
  (chkN_sound [] sk_nil 2 165184139659 239821196936960 129 NB (by decide +kernel) rfl (by decide))

private theorem near958 : Good 2 178190764829 258557227947660 139 NB :=
  (chkN_sound [] sk_nil 2 178190764829 258557227947660 139 NB (by decide +kernel) rfl (by decide))

private theorem near959 : Good 2 193798715033 281040465160500 151 NB :=
  (chkN_sound [] sk_nil 2 193798715033 281040465160500 151 NB (by decide +kernel) rfl (by decide))

private theorem near960 : Good 2 196400040067 284787671362640 153 NB :=
  (chkN_sound [] sk_nil 2 196400040067 284787671362640 153 NB (by decide +kernel) rfl (by decide))

private theorem near961 : Good 2 204204015169 296029289969060 159 NB :=
  (chkN_sound [] sk_nil 2 204204015169 296029289969060 159 NB (by decide +kernel) rfl (by decide))

private theorem near962 : Good 2 212007990271 307270908575480 165 NB :=
  (chkN_sound [] sk_nil 2 212007990271 307270908575480 165 NB (by decide +kernel) rfl (by decide))

private theorem near963 : Good 2 36274176936613 52567682206720990 169 NB :=
  (chkN_sound [] sk_nil 2 36274176936613 52567682206720990 169 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near964 : Good 3 1300662517 1873603101070 39 NB :=
  (good_split (chkN_sound [(2, 131366914217, 191107516309140, 103), (2, 133968239251, 194854722511280, 105), (2, 146974864421, 213590753521980, 115), (2, 165184139659, 239821196936960, 129), (2, 178190764829, 258557227947660, 139), (2, 193798715033, 281040465160500, 151), (2, 196400040067, 284787671362640, 153), (2, 204204015169, 296029289969060, 159), (2, 212007990271, 307270908575480, 165), (2, 36274176936613, 52567682206720990, 169)] (sk_cons near954 (sk_cons near955 (sk_cons near956 (sk_cons near957 (sk_cons near958 (sk_cons near959 (sk_cons near960 (sk_cons near961 (sk_cons near962 (sk_cons near963 sk_nil)))))))))) 3 1300662517 1873603101070 39 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1300662517 1873603101070 169 NB (by decide +kernel) rfl (by decide)))

private theorem near965 : Good 2 6086502977863 8835123339129880 105 NB :=
  (chkN_sound [] sk_nil 2 6086502977863 8835123339129880 105 NB (by decide +kernel) rfl (by decide))

private theorem near966 : Good 2 6677425597073 9684654429430830 115 NB :=
  (chkN_sound [] sk_nil 2 6677425597073 9684654429430830 115 NB (by decide +kernel) rfl (by decide))

private theorem near967 : Good 2 7504717263967 10873997955852160 129 NB :=
  (chkN_sound [] sk_nil 2 7504717263967 10873997955852160 129 NB (by decide +kernel) rfl (by decide))

private theorem near968 : Good 2 8095639883177 11723529046153110 139 NB :=
  (chkN_sound [] sk_nil 2 8095639883177 11723529046153110 139 NB (by decide +kernel) rfl (by decide))

private theorem near969 : Good 2 8804747026229 12742966354514250 151 NB :=
  (chkN_sound [] sk_nil 2 8804747026229 12742966354514250 151 NB (by decide +kernel) rfl (by decide))

private theorem near970 : Good 2 8922931550071 12912872572574440 153 NB :=
  (chkN_sound [] sk_nil 2 8922931550071 12912872572574440 153 NB (by decide +kernel) rfl (by decide))

private theorem near971 : Good 2 9277485121597 13422591226755010 159 NB :=
  (chkN_sound [] sk_nil 2 9277485121597 13422591226755010 159 NB (by decide +kernel) rfl (by decide))

private theorem near972 : Good 2 10222961312333 14781840971236530 175 NB :=
  (chkN_sound [] sk_nil 2 10222961312333 14781840971236530 175 NB (by decide +kernel) rfl (by decide))

private theorem near973 : Good 2 11404806550753 16480903151838430 195 NB :=
  (chkN_sound [] sk_nil 2 11404806550753 16480903151838430 195 NB (by decide +kernel) rfl (by decide))

private theorem near974 : Good 2 11759360122279 16990621806019000 201 NB :=
  (chkN_sound [] sk_nil 2 11759360122279 16990621806019000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near975 : Good 3 59092261921 84953109030095 43 NB :=
  (good_split (chkN_sound [(2, 6086502977863, 8835123339129880, 105), (2, 6677425597073, 9684654429430830, 115), (2, 7504717263967, 10873997955852160, 129), (2, 8095639883177, 11723529046153110, 139), (2, 8804747026229, 12742966354514250, 151), (2, 8922931550071, 12912872572574440, 153), (2, 9277485121597, 13422591226755010, 159), (2, 10222961312333, 14781840971236530, 175), (2, 11404806550753, 16480903151838430, 195), (2, 11759360122279, 16990621806019000, 201)] (sk_cons near965 (sk_cons near966 (sk_cons near967 (sk_cons near968 (sk_cons near969 (sk_cons near970 (sk_cons near971 (sk_cons near972 (sk_cons near973 (sk_cons near974 sk_nil)))))))))) 3 59092261921 84953109030095 43 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 59092261921 84953109030095 201 NB (by decide +kernel) rfl (by decide)))

private theorem near976 : Good 2 6694791199327 9706841834575080 105 NB :=
  (chkN_sound [] sk_nil 2 6694791199327 9706841834575080 105 NB (by decide +kernel) rfl (by decide))

private theorem near977 : Good 2 8254742546743 11946882257938560 129 NB :=
  (chkN_sound [] sk_nil 2 8254742546743 11946882257938560 129 NB (by decide +kernel) rfl (by decide))

private theorem near978 : Good 2 9814693894159 14186922681302040 153 NB :=
  (chkN_sound [] sk_nil 2 9814693894159 14186922681302040 153 NB (by decide +kernel) rfl (by decide))

private theorem near979 : Good 2 10204681731013 14746932787142910 159 NB :=
  (chkN_sound [] sk_nil 2 10204681731013 14746932787142910 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near980 : Good 3 64997972809 93335017640145 45 NB :=
  (good_split (chkN_sound [(2, 6694791199327, 9706841834575080, 105), (2, 8254742546743, 11946882257938560, 129), (2, 9814693894159, 14186922681302040, 153), (2, 10204681731013, 14746932787142910, 159)] (sk_cons near976 (sk_cons near977 (sk_cons near978 (sk_cons near979 sk_nil)))) 3 64997972809 93335017640145 45 171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 64997972809 93335017640145 171 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near981 : Good 2 100783768547 146732706020640 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 100783768547 146732706020640 63 1315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 100783768547 146732706020640 1315 NB (by decide +kernel) rfl (by decide)))

private theorem near982 : Good 2 110696926109 160932645312960 69 NB :=
  (chkN_sound [] sk_nil 2 110696926109 160932645312960 69 NB (by decide +kernel) rfl (by decide))

private theorem near983 : Good 2 130523241233 189332523897600 81 NB :=
  (chkN_sound [] sk_nil 2 130523241233 189332523897600 81 NB (by decide +kernel) rfl (by decide))

private theorem near984 : Good 2 11381957074103 16502696114224560 85 NB :=
  (chkN_sound [] sk_nil 2 11381957074103 16502696114224560 85 NB (by decide +kernel) rfl (by decide))

private theorem near985 : Good 2 13087020174767 18959285611795920 91 NB :=
  (chkN_sound [] sk_nil 2 13087020174767 18959285611795920 91 NB (by decide +kernel) rfl (by decide))

private theorem near986 : Good 2 16854020048327 24383662421462160 103 NB :=
  (chkN_sound [] sk_nil 2 16854020048327 24383662421462160 103 NB (by decide +kernel) rfl (by decide))

private theorem near987 : Good 2 170175871481 246132281066880 105 NB :=
  (chkN_sound [] sk_nil 2 170175871481 246132281066880 105 NB (by decide +kernel) rfl (by decide))

private theorem near988 : Good 2 21096851484863 30489636317159760 115 NB :=
  (chkN_sound [] sk_nil 2 21096851484863 30489636317159760 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near989 : Good 3 1652192927 2366656548720 49 NB :=
  (good_split (chkN_sound [(2, 100783768547, 146732706020640, 63), (2, 110696926109, 160932645312960, 69), (2, 130523241233, 189332523897600, 81), (2, 11381957074103, 16502696114224560, 85), (2, 13087020174767, 18959285611795920, 91), (2, 16854020048327, 24383662421462160, 103), (2, 170175871481, 246132281066880, 105), (2, 21096851484863, 30489636317159760, 115)] (sk_cons near981 (sk_cons near982 (sk_cons near983 (sk_cons near984 (sk_cons near985 (sk_cons near986 (sk_cons near987 (sk_cons near988 sk_nil)))))))) 3 1652192927 2366656548720 49 131 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1652192927 2366656548720 131 NB (by decide +kernel) rfl (by decide)))

private theorem near990 : Good 2 5668673932537 8234880071960770 75 NB :=
  (chkN_sound [] sk_nil 2 5668673932537 8234880071960770 75 NB (by decide +kernel) rfl (by decide))

private theorem near991 : Good 2 6134592337951 8902573050768400 81 NB :=
  (chkN_sound [] sk_nil 2 6134592337951 8902573050768400 81 NB (by decide +kernel) rfl (by decide))

private theorem near992 : Good 2 8774796635297 12686166597344970 115 NB :=
  (chkN_sound [] sk_nil 2 8774796635297 12686166597344970 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near993 : Good 3 77653067569 111282163134605 49 NB :=
  (good_split (chkN_sound [(2, 5668673932537, 8234880071960770, 75), (2, 6134592337951, 8902573050768400, 81), (2, 8774796635297, 12686166597344970, 115)] (sk_cons near990 (sk_cons near991 (sk_cons near992 sk_nil))) 3 77653067569 111282163134605 49 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 77653067569 111282163134605 123 NB (by decide +kernel) rfl (by decide)))

private theorem near994 : Good 2 14287988667491 20628370142780700 85 NB :=
  (chkN_sound [] sk_nil 2 14287988667491 20628370142780700 85 NB (by decide +kernel) rfl (by decide))

private theorem near995 : Good 2 16428387027899 23699107014744900 91 NB :=
  (chkN_sound [] sk_nil 2 16428387027899 23699107014744900 91 NB (by decide +kernel) rfl (by decide))

private theorem near996 : Good 2 21157174103219 30479578026827700 103 NB :=
  (chkN_sound [] sk_nil 2 21157174103219 30479578026827700 103 NB (by decide +kernel) rfl (by decide))

private theorem near997 : Good 2 213625030157 307665351333600 105 NB :=
  (chkN_sound [] sk_nil 2 213625030157 307665351333600 105 NB (by decide +kernel) rfl (by decide))

private theorem near998 : Good 2 26483281651211 38112045396449700 115 NB :=
  (chkN_sound [] sk_nil 2 26483281651211 38112045396449700 115 NB (by decide +kernel) rfl (by decide))

private theorem near999 : Good 2 263401736213 378665047795200 129 NB :=
  (chkN_sound [] sk_nil 2 263401736213 378665047795200 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1000 : Good 3 2074029419 2958320685900 61 NB :=
  (good_split (chkN_sound [(2, 14287988667491, 20628370142780700, 85), (2, 16428387027899, 23699107014744900, 91), (2, 21157174103219, 30479578026827700, 103), (2, 213625030157, 307665351333600, 105), (2, 26483281651211, 38112045396449700, 115), (2, 263401736213, 378665047795200, 129)] (sk_cons near994 (sk_cons near995 (sk_cons near996 (sk_cons near997 (sk_cons near998 (sk_cons near999 sk_nil)))))) 3 2074029419 2958320685900 61 135 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2074029419 2958320685900 135 NB (by decide +kernel) rfl (by decide)))

private theorem near1001 : Good 2 12359141307821 17808203032912230 103 NB :=
  (chkN_sound [] sk_nil 2 12359141307821 17808203032912230 103 NB (by decide +kernel) rfl (by decide))

private theorem near1002 : Good 2 12603876779263 18157383484537960 105 NB :=
  (chkN_sound [] sk_nil 2 12603876779263 18157383484537960 105 NB (by decide +kernel) rfl (by decide))

private theorem near1003 : Good 2 13827554136473 19903285742666610 115 NB :=
  (chkN_sound [] sk_nil 2 13827554136473 19903285742666610 115 NB (by decide +kernel) rfl (by decide))

private theorem near1004 : Good 3 122367735721 174590225812865 61 NB :=
  (chkN_sound [(2, 12359141307821, 17808203032912230, 103), (2, 12603876779263, 18157383484537960, 105), (2, 13827554136473, 19903285742666610, 115)] (sk_cons near1001 (sk_cons near1002 (sk_cons near1003 sk_nil))) 3 122367735721 174590225812865 61 NB (by decide +kernel) rfl (by decide))

private theorem near1005 : Good 2 169402504579 244554510034400 81 NB :=
  (chkN_sound [] sk_nil 2 169402504579 244554510034400 81 NB (by decide +kernel) rfl (by decide))

private theorem near1006 : Good 2 14772327266389 21315982480873390 85 NB :=
  (chkN_sound [] sk_nil 2 14772327266389 21315982480873390 85 NB (by decide +kernel) rfl (by decide))

private theorem near1007 : Good 2 20176052728909 29062246586213010 99 NB :=
  (chkN_sound [] sk_nil 2 20176052728909 29062246586213010 99 NB (by decide +kernel) rfl (by decide))

private theorem near1008 : Good 2 216577885601 311807000293860 103 NB :=
  (chkN_sound [] sk_nil 2 216577885601 311807000293860 103 NB (by decide +kernel) rfl (by decide))

private theorem near1009 : Good 2 21874366445701 31495563961055290 103 NB :=
  (chkN_sound [] sk_nil 2 21874366445701 31495563961055290 103 NB (by decide +kernel) rfl (by decide))

private theorem near1010 : Good 2 220866556603 317920863044720 105 NB :=
  (chkN_sound [] sk_nil 2 220866556603 317920863044720 105 NB (by decide +kernel) rfl (by decide))

private theorem near1011 : Good 2 22749255330109 32748905824981590 105 NB :=
  (chkN_sound [] sk_nil 2 22749255330109 32748905824981590 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1012 : Good 3 2144335501 3056931375430 63 NB :=
  (good_split (chkN_sound [(2, 169402504579, 244554510034400, 81), (2, 14772327266389, 21315982480873390, 85), (2, 20176052728909, 29062246586213010, 99), (2, 216577885601, 311807000293860, 103), (2, 21874366445701, 31495563961055290, 103), (2, 220866556603, 317920863044720, 105), (2, 22749255330109, 32748905824981590, 105)] (sk_cons near1005 (sk_cons near1006 (sk_cons near1007 (sk_cons near1008 (sk_cons near1009 (sk_cons near1010 (sk_cons near1011 sk_nil))))))) 3 2144335501 3056931375430 63 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2144335501 3056931375430 109 NB (by decide +kernel) rfl (by decide)))

private theorem near1013 : Good 3 130804465561 186522119245995 63 NB :=
  (chkN_sound [] sk_nil 3 130804465561 186522119245995 63 NB (by decide +kernel) rfl (by decide))

private theorem near1014 : Good 2 237880628447 341981871290040 103 NB :=
  (chkN_sound [] sk_nil 2 237880628447 341981871290040 103 NB (by decide +kernel) rfl (by decide))

private theorem near1015 : Good 2 24025943473147 34543521763738060 103 NB :=
  (chkN_sound [] sk_nil 2 24025943473147 34543521763738060 103 NB (by decide +kernel) rfl (by decide))

private theorem near1016 : Good 2 242591135941 348687398178080 105 NB :=
  (chkN_sound [] sk_nil 2 242591135941 348687398178080 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1017 : Good 3 2355253747 3352763444020 69 NB :=
  (good_split (chkN_sound [(2, 237880628447, 341981871290040, 103), (2, 24025943473147, 34543521763738060, 103), (2, 242591135941, 348687398178080, 105)] (sk_cons near1014 (sk_cons near1015 (sk_cons near1016 sk_nil))) 3 2355253747 3352763444020 69 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2355253747 3352763444020 113 NB (by decide +kernel) rfl (by decide)))

private theorem near1018 : Good 3 2566171993 3648595512610 75 NB :=
  (chkN_sound [] sk_nil 3 2566171993 3648595512610 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1019 : Good 4 35153041 49305344765 17 NB :=
  (good_split (chkN_sound [(3, 1019438189, 1479160342950, 31), (3, 29563707481, 42944955290315, 31), (3, 1089744271, 1577771032480, 33), (3, 33782072401, 48960207351645, 33), (3, 1300662517, 1873603101070, 39), (3, 59092261921, 84953109030095, 43), (3, 64997972809, 93335017640145, 45), (3, 1652192927, 2366656548720, 49), (3, 77653067569, 111282163134605, 49), (3, 2074029419, 2958320685900, 61), (3, 122367735721, 174590225812865, 61)] (sk_cons near930 (sk_cons near931 (sk_cons near952 (sk_cons near953 (sk_cons near964 (sk_cons near975 (sk_cons near980 (sk_cons near989 (sk_cons near993 (sk_cons near1000 (sk_cons near1004 sk_nil))))))))))) 4 35153041 49305344765 17 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 2144335501, 3056931375430, 63), (3, 130804465561, 186522119245995, 63), (3, 2355253747, 3352763444020, 69), (3, 2566171993, 3648595512610, 75)] (sk_cons near1012 (sk_cons near1013 (sk_cons near1017 (sk_cons near1018 sk_nil)))) 4 35153041 49305344765 61 NB (by decide +kernel) rfl (by decide)))

private theorem near1020 : Good 2 30059611430387 43527815283893376 193 NB :=
  (chkN_sound [] sk_nil 2 30059611430387 43527815283893376 193 NB (by decide +kernel) rfl (by decide))

private theorem near1021 : Good 2 30374371759501 43981230026433932 195 NB :=
  (chkN_sound [] sk_nil 2 30374371759501 43981230026433932 195 NB (by decide +kernel) rfl (by decide))

private theorem near1022 : Good 3 157380164557 226707371270278 39 NB :=
  (chkN_sound [(2, 30059611430387, 43527815283893376, 193), (2, 30374371759501, 43981230026433932, 195)] (sk_cons near1020 (sk_cons near1021 sk_nil)) 3 157380164557 226707371270278 39 NB (by decide +kernel) rfl (by decide))

private theorem near1023 : Good 3 199915344167 286367205815088 49 NB :=
  (chkN_sound [] sk_nil 3 199915344167 286367205815088 49 NB (by decide +kernel) rfl (by decide))

private theorem near1024 : Good 3 250957559699 357959007268860 61 NB :=
  (chkN_sound [] sk_nil 3 250957559699 357959007268860 61 NB (by decide +kernel) rfl (by decide))

private theorem near1025 : Good 3 259464595621 369890974177822 63 NB :=
  (chkN_sound [] sk_nil 3 259464595621 369890974177822 63 NB (by decide +kernel) rfl (by decide))

private theorem near1026 : Good 3 284985703387 405686874904708 69 NB :=
  (chkN_sound [] sk_nil 3 284985703387 405686874904708 69 NB (by decide +kernel) rfl (by decide))

private theorem near1027 : Good 4 4253517961 5965983454481 17 NB :=
  (chkN_sound [(3, 157380164557, 226707371270278, 39), (3, 199915344167, 286367205815088, 49), (3, 250957559699, 357959007268860, 61), (3, 259464595621, 369890974177822, 63), (3, 284985703387, 405686874904708, 69)] (sk_cons near1022 (sk_cons near1023 (sk_cons near1024 (sk_cons near1025 (sk_cons near1026 sk_nil))))) 4 4253517961 5965983454481 17 NB (by decide +kernel) rfl (by decide))

private theorem near1028 : Good 4 46788697571 65625821060784 17 NB :=
  (chkN_sound [] sk_nil 4 46788697571 65625821060784 17 NB (by decide +kernel) rfl (by decide))

private theorem near1029 : Good 4 5661432406091 7940724385092780 17 NB :=
  (chkN_sound [] sk_nil 4 5661432406091 7940724385092780 17 NB (by decide +kernel) rfl (by decide))

private theorem near1030 : Good 2 1151859694447 1678833998407680 153 NB :=
  (chkN_sound [] sk_nil 2 1151859694447 1678833998407680 153 NB (by decide +kernel) rfl (by decide))

private theorem near1031 : Good 2 1197628953829 1745103761502720 159 NB :=
  (chkN_sound [] sk_nil 2 1197628953829 1745103761502720 159 NB (by decide +kernel) rfl (by decide))

private theorem near1032 : Good 2 1243398213211 1811373524597760 165 NB :=
  (chkN_sound [] sk_nil 2 1243398213211 1811373524597760 165 NB (by decide +kernel) rfl (by decide))

private theorem near1033 : Good 2 1472244510121 2142722340072960 195 NB :=
  (chkN_sound [] sk_nil 2 1472244510121 2142722340072960 195 NB (by decide +kernel) rfl (by decide))

private theorem near1034 : Good 2 1518013769503 2208992103168000 201 NB :=
  (chkN_sound [] sk_nil 2 1518013769503 2208992103168000 201 NB (by decide +kernel) rfl (by decide))

private theorem near1035 : Good 2 1609552288267 2341531629358080 213 NB :=
  (chkN_sound [] sk_nil 2 1609552288267 2341531629358080 213 NB (by decide +kernel) rfl (by decide))

private theorem near1036 : Good 2 2113014141469 3070499023403520 279 NB :=
  (chkN_sound [] sk_nil 2 2113014141469 3070499023403520 279 NB (by decide +kernel) rfl (by decide))

private theorem near1037 : Good 2 2158783400851 3136768786498560 285 NB :=
  (chkN_sound [] sk_nil 2 2158783400851 3136768786498560 285 NB (by decide +kernel) rfl (by decide))

private theorem near1038 : Good 2 2204552660233 3203038549593600 291 NB :=
  (chkN_sound [] sk_nil 2 2204552660233 3203038549593600 291 NB (by decide +kernel) rfl (by decide))

private theorem near1039 : Good 2 2387629697761 3468117601973760 315 NB :=
  (chkN_sound [] sk_nil 2 2387629697761 3468117601973760 315 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1040 : Good 3 7628209897 11044960515840 33 NB :=
  (good_split (chkN_sound [(2, 1151859694447, 1678833998407680, 153), (2, 1197628953829, 1745103761502720, 159), (2, 1243398213211, 1811373524597760, 165), (2, 1472244510121, 2142722340072960, 195), (2, 1518013769503, 2208992103168000, 201), (2, 1609552288267, 2341531629358080, 213), (2, 2113014141469, 3070499023403520, 279), (2, 2158783400851, 3136768786498560, 285), (2, 2204552660233, 3203038549593600, 291), (2, 2387629697761, 3468117601973760, 315)] (sk_cons near1030 (sk_cons near1031 (sk_cons near1032 (sk_cons near1033 (sk_cons near1034 (sk_cons near1035 (sk_cons near1036 (sk_cons near1037 (sk_cons near1038 (sk_cons near1039 sk_nil)))))))))) 3 7628209897 11044960515840 33 315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7628209897 11044960515840 315 NB (by decide +kernel) rfl (by decide)))

private theorem near1041 : Good 2 937777674757 1364052623706240 105 NB :=
  (chkN_sound [] sk_nil 2 937777674757 1364052623706240 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1042 : Good 3 9104637619 13115890612560 39 NB :=
  (good_split (chkN_sound [(2, 937777674757, 1364052623706240, 105)] (sk_cons near1041 sk_nil) 3 9104637619 13115890612560 39 191 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9104637619 13115890612560 191 NB (by decide +kernel) rfl (by decide)))

private theorem near1043 : Good 3 15010348507 21399610999440 63 NB :=
  (chkN_sound [] sk_nil 3 15010348507 21399610999440 63 NB (by decide +kernel) rfl (by decide))

private theorem near1044 : Good 3 16486776229 23470541096160 69 NB :=
  (chkN_sound [] sk_nil 3 16486776229 23470541096160 69 NB (by decide +kernel) rfl (by decide))

private theorem near1045 : Good 3 1240445357767 1764777597421560 73 NB :=
  (chkN_sound [] sk_nil 3 1240445357767 1764777597421560 73 NB (by decide +kernel) rfl (by decide))

private theorem near1046 : Good 3 17963203951 25541471192880 75 NB :=
  (chkN_sound [] sk_nil 3 17963203951 25541471192880 75 NB (by decide +kernel) rfl (by decide))

private theorem near1047 : Good 3 19439631673 27612401289600 81 NB :=
  (chkN_sound [] sk_nil 3 19439631673 27612401289600 81 NB (by decide +kernel) rfl (by decide))

private theorem near1048 : Good 4 246071287 345155016120 17 NB :=
  (chkN_sound [(3, 7628209897, 11044960515840, 33), (3, 9104637619, 13115890612560, 39), (3, 15010348507, 21399610999440, 63), (3, 16486776229, 23470541096160, 69), (3, 1240445357767, 1764777597421560, 73), (3, 17963203951, 25541471192880, 75), (3, 19439631673, 27612401289600, 81)] (sk_cons near1040 (sk_cons near1042 (sk_cons near1043 (sk_cons near1044 (sk_cons near1045 (sk_cons near1046 (sk_cons near1047 sk_nil))))))) 4 246071287 345155016120 17 NB (by decide +kernel) rfl (by decide))

private theorem near1049 : Good 4 29774625727 41764014129048 17 NB :=
  (chkN_sound [] sk_nil 4 29774625727 41764014129048 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1050 : Good 2 2687926703 3917371878912 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 2687926703 3917371878912 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 3917371878912 1789 3053 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2687926703 3917371878912 3053 4017 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2687926703 3917371878912 4017 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near1051 : Good 2 202236395669 294551800248192 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 202236395669 294551800248192 73 1421 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 202236395669 294551800248192 1421 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1052 : Good 2 2928636557 4263022338816 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 2928636557 4263022338816 75 1209 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2928636557 4263022338816 1209 NB (by decide +kernel) rfl (by decide)))

private theorem near1053 : Good 2 3169346411 4608672798720 81 NB :=
  (chkN_sound [] sk_nil 2 3169346411 4608672798720 81 NB (by decide +kernel) rfl (by decide))

private theorem near1054 : Good 2 317777125589 461500972381824 91 NB :=
  (chkN_sound [] sk_nil 2 317777125589 461500972381824 91 NB (by decide +kernel) rfl (by decide))

private theorem near1055 : Good 2 409246870109 593539448065152 103 NB :=
  (chkN_sound [] sk_nil 2 409246870109 593539448065152 103 NB (by decide +kernel) rfl (by decide))

private theorem near1056 : Good 2 4132185827 5991274638336 105 NB :=
  (chkN_sound [] sk_nil 2 4132185827 5991274638336 105 NB (by decide +kernel) rfl (by decide))

private theorem near1057 : Good 2 512270687621 742169145823872 115 NB :=
  (chkN_sound [] sk_nil 2 512270687621 742169145823872 115 NB (by decide +kernel) rfl (by decide))

private theorem near1058 : Good 2 5095025243 7373876477952 129 NB :=
  (chkN_sound [] sk_nil 2 5095025243 7373876477952 129 NB (by decide +kernel) rfl (by decide))

private theorem near1059 : Good 2 688470300749 996222233853312 133 NB :=
  (chkN_sound [] sk_nil 2 688470300749 996222233853312 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1060 : Good 3 40118309 57608409984 33 NB :=
  (good_split (chkN_sound [(2, 2687926703, 3917371878912, 69), (2, 202236395669, 294551800248192, 73), (2, 2928636557, 4263022338816, 75), (2, 3169346411, 4608672798720, 81), (2, 317777125589, 461500972381824, 91), (2, 409246870109, 593539448065152, 103), (2, 4132185827, 5991274638336, 105), (2, 512270687621, 742169145823872, 115), (2, 5095025243, 7373876477952, 129), (2, 688470300749, 996222233853312, 133)] (sk_cons near1050 (sk_cons near1051 (sk_cons near1052 (sk_cons near1053 (sk_cons near1054 (sk_cons near1055 (sk_cons near1056 (sk_cons near1057 (sk_cons near1058 (sk_cons near1059 sk_nil)))))))))) 3 40118309 57608409984 33 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40118309 57608409984 133 NB (by decide +kernel) rfl (by decide)))

private theorem near1061 : Good 2 3971030579747 5763606202079232 105 NB :=
  (chkN_sound [] sk_nil 2 3971030579747 5763606202079232 105 NB (by decide +kernel) rfl (by decide))

private theorem near1062 : Good 2 5821607937299 8423732141500416 153 NB :=
  (chkN_sound [] sk_nil 2 5821607937299 8423732141500416 153 NB (by decide +kernel) rfl (by decide))

private theorem near1063 : Good 2 6052930106993 8756247883928064 159 NB :=
  (chkN_sound [] sk_nil 2 6052930106993 8756247883928064 159 NB (by decide +kernel) rfl (by decide))

private theorem near1064 : Good 2 6284252276687 9088763626355712 165 NB :=
  (chkN_sound [] sk_nil 2 6284252276687 9088763626355712 165 NB (by decide +kernel) rfl (by decide))

private theorem near1065 : Good 2 7440863125157 10751342338493952 195 NB :=
  (chkN_sound [] sk_nil 2 7440863125157 10751342338493952 195 NB (by decide +kernel) rfl (by decide))

private theorem near1066 : Good 2 7672185294851 11083858080921600 201 NB :=
  (chkN_sound [] sk_nil 2 7672185294851 11083858080921600 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1067 : Good 3 38553694949 55419290404608 33 NB :=
  (good_split (chkN_sound [(2, 3971030579747, 5763606202079232, 105), (2, 5821607937299, 8423732141500416, 153), (2, 6052930106993, 8756247883928064, 159), (2, 6284252276687, 9088763626355712, 165), (2, 7440863125157, 10751342338493952, 195), (2, 7672185294851, 11083858080921600, 201)] (sk_cons near1061 (sk_cons near1062 (sk_cons near1063 (sk_cons near1064 (sk_cons near1065 (sk_cons near1066 sk_nil)))))) 3 38553694949 55419290404608 33 205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38553694949 55419290404608 205 NB (by decide +kernel) rfl (by decide)))

private theorem near1068 : Good 2 10868563681283 15786562206837984 63 NB :=
  (chkN_sound [] sk_nil 2 10868563681283 15786562206837984 63 NB (by decide +kernel) rfl (by decide))

private theorem near1069 : Good 2 3208170581 4651879106208 69 NB :=
  (chkN_sound [] sk_nil 2 3208170581 4651879106208 69 NB (by decide +kernel) rfl (by decide))

private theorem near1070 : Good 2 14401477738109 20886937186873920 69 NB :=
  (chkN_sound [] sk_nil 2 14401477738109 20886937186873920 69 NB (by decide +kernel) rfl (by decide))

private theorem near1071 : Good 2 241378923863 349780262794728 73 NB :=
  (chkN_sound [] sk_nil 2 241378923863 349780262794728 73 NB (by decide +kernel) rfl (by decide))

private theorem near1072 : Good 2 3782768297 5472798948480 81 NB :=
  (chkN_sound [] sk_nil 2 3782768297 5472798948480 81 NB (by decide +kernel) rfl (by decide))

private theorem near1073 : Good 2 23608256941577 34161211036412160 81 NB :=
  (chkN_sound [] sk_nil 2 23608256941577 34161211036412160 81 NB (by decide +kernel) rfl (by decide))

private theorem near1074 : Good 2 329866972127 477022838346888 85 NB :=
  (chkN_sound [] sk_nil 2 329866972127 477022838346888 85 NB (by decide +kernel) rfl (by decide))

private theorem near1075 : Good 2 379282375703 548032404703416 91 NB :=
  (chkN_sound [] sk_nil 2 379282375703 548032404703416 91 NB (by decide +kernel) rfl (by decide))

private theorem near1076 : Good 2 488455941743 704828094577368 103 NB :=
  (chkN_sound [] sk_nil 2 488455941743 704828094577368 103 NB (by decide +kernel) rfl (by decide))

private theorem near1077 : Good 2 4931963729 7114638633024 105 NB :=
  (chkN_sound [] sk_nil 2 4931963729 7114638633024 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1078 : Good 3 47883143 68409986856 39 NB :=
  (good_split (chkN_sound [(2, 10868563681283, 15786562206837984, 63), (2, 3208170581, 4651879106208, 69), (2, 14401477738109, 20886937186873920, 69), (2, 241378923863, 349780262794728, 73), (2, 3782768297, 5472798948480, 81), (2, 23608256941577, 34161211036412160, 81), (2, 329866972127, 477022838346888, 85), (2, 379282375703, 548032404703416, 91), (2, 488455941743, 704828094577368, 103), (2, 4931963729, 7114638633024, 105)] (sk_cons near1068 (sk_cons near1069 (sk_cons near1070 (sk_cons near1071 (sk_cons near1072 (sk_cons near1073 (sk_cons near1074 (sk_cons near1075 (sk_cons near1076 (sk_cons near1077 sk_nil)))))))))) 3 47883143 68409986856 39 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 47883143 68409986856 105 NB (by decide +kernel) rfl (by decide)))

private theorem near1079 : Good 2 6751858345001 9747054927242880 105 NB :=
  (chkN_sound [] sk_nil 2 6751858345001 9747054927242880 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1080 : Good 3 65552022767 93721681992720 39 NB :=
  (good_split (chkN_sound [(2, 6751858345001, 9747054927242880, 105)] (sk_cons near1079 sk_nil) 3 65552022767 93721681992720 39 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 65552022767 93721681992720 137 NB (by decide +kernel) rfl (by decide)))

private theorem near1081 : Good 2 145754993153 210925992105168 69 NB :=
  (chkN_sound [] sk_nil 2 145754993153 210925992105168 69 NB (by decide +kernel) rfl (by decide))

private theorem near1082 : Good 2 158807679107 229537109055624 75 NB :=
  (chkN_sound [] sk_nil 2 158807679107 229537109055624 75 NB (by decide +kernel) rfl (by decide))

private theorem near1083 : Good 2 171860365061 248148226006080 81 NB :=
  (chkN_sound [] sk_nil 2 171860365061 248148226006080 81 NB (by decide +kernel) rfl (by decide))

private theorem near1084 : Good 2 14986658922851 21629219749254948 85 NB :=
  (chkN_sound [] sk_nil 2 14986658922851 21629219749254948 85 NB (by decide +kernel) rfl (by decide))

private theorem near1085 : Good 2 17231720906939 24848942981683836 91 NB :=
  (chkN_sound [] sk_nil 2 17231720906939 24848942981683836 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1086 : Good 3 2175447659 3101852825076 43 NB :=
  (good_split (chkN_sound [(2, 145754993153, 210925992105168, 69), (2, 158807679107, 229537109055624, 75), (2, 171860365061, 248148226006080, 81), (2, 14986658922851, 21629219749254948, 85), (2, 17231720906939, 24848942981683836, 91)] (sk_cons near1081 (sk_cons near1082 (sk_cons near1083 (sk_cons near1084 (sk_cons near1085 sk_nil))))) 3 2175447659 3101852825076 43 101 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2175447659 3101852825076 101 NB (by decide +kernel) rfl (by decide)))

private theorem near1087 : Good 3 2858753051 4063193166684 49 NB :=
  (chkN_sound [] sk_nil 3 2858753051 4063193166684 49 NB (by decide +kernel) rfl (by decide))

private theorem near1088 : Good 3 78942479 111616294344 63 NB :=
  (chkN_sound [] sk_nil 3 78942479 111616294344 63 NB (by decide +kernel) rfl (by decide))

private theorem near1089 : Good 3 86707313 122421871216 69 NB :=
  (chkN_sound [] sk_nil 3 86707313 122421871216 69 NB (by decide +kernel) rfl (by decide))

private theorem near1090 : Good 3 94472147 133219448088 75 NB :=
  (chkN_sound [] sk_nil 3 94472147 133219448088 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1091 : Good 4 1294139 1800262812 17 NB :=
  (good_split (chkN_sound [(3, 40118309, 57608409984, 33), (3, 38553694949, 55419290404608, 33), (3, 47883143, 68409986856, 39), (3, 65552022767, 93721681992720, 39), (3, 2175447659, 3101852825076, 43), (3, 2858753051, 4063193166684, 49), (3, 78942479, 111616294344, 63), (3, 86707313, 122421871216, 69), (3, 94472147, 133219448088, 75)] (sk_cons near1060 (sk_cons near1067 (sk_cons near1078 (sk_cons near1080 (sk_cons near1086 (sk_cons near1087 (sk_cons near1088 (sk_cons near1089 (sk_cons near1090 sk_nil))))))))) 4 1294139 1800262812 17 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1294139 1800262812 83 NB (by decide +kernel) rfl (by decide)))

private theorem near1092 : Good 2 733001623739 1068290354743296 153 NB :=
  (chkN_sound [] sk_nil 2 733001623739 1068290354743296 153 NB (by decide +kernel) rfl (by decide))

private theorem near1093 : Good 2 762127516073 1110459710851584 159 NB :=
  (chkN_sound [] sk_nil 2 762127516073 1110459710851584 159 NB (by decide +kernel) rfl (by decide))

private theorem near1094 : Good 2 791253408407 1152629066959872 165 NB :=
  (chkN_sound [] sk_nil 2 791253408407 1152629066959872 165 NB (by decide +kernel) rfl (by decide))

private theorem near1095 : Good 2 936882870077 1363475847501312 195 NB :=
  (chkN_sound [] sk_nil 2 936882870077 1363475847501312 195 NB (by decide +kernel) rfl (by decide))

private theorem near1096 : Good 2 966008762411 1405645203609600 201 NB :=
  (chkN_sound [] sk_nil 2 966008762411 1405645203609600 201 NB (by decide +kernel) rfl (by decide))

private theorem near1097 : Good 2 1024260547079 1489983915826176 213 NB :=
  (chkN_sound [] sk_nil 2 1024260547079 1489983915826176 213 NB (by decide +kernel) rfl (by decide))

private theorem near1098 : Good 2 1344645362753 1953846833017344 279 NB :=
  (chkN_sound [] sk_nil 2 1344645362753 1953846833017344 279 NB (by decide +kernel) rfl (by decide))

private theorem near1099 : Good 2 1373771255087 1996016189125632 285 NB :=
  (chkN_sound [] sk_nil 2 1373771255087 1996016189125632 285 NB (by decide +kernel) rfl (by decide))

private theorem near1100 : Good 2 1402897147421 2038185545233920 291 NB :=
  (chkN_sound [] sk_nil 2 1402897147421 2038185545233920 291 NB (by decide +kernel) rfl (by decide))

private theorem near1101 : Good 2 1519400716757 2206862969667072 315 NB :=
  (chkN_sound [] sk_nil 2 1519400716757 2206862969667072 315 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1102 : Good 3 4854315389 7028226018048 33 NB :=
  (good_split (chkN_sound [(2, 733001623739, 1068290354743296, 153), (2, 762127516073, 1110459710851584, 159), (2, 791253408407, 1152629066959872, 165), (2, 936882870077, 1363475847501312, 195), (2, 966008762411, 1405645203609600, 201), (2, 1024260547079, 1489983915826176, 213), (2, 1344645362753, 1953846833017344, 279), (2, 1373771255087, 1996016189125632, 285), (2, 1402897147421, 2038185545233920, 291), (2, 1519400716757, 2206862969667072, 315)] (sk_cons near1092 (sk_cons near1093 (sk_cons near1094 (sk_cons near1095 (sk_cons near1096 (sk_cons near1097 (sk_cons near1098 (sk_cons near1099 (sk_cons near1100 (sk_cons near1101 sk_nil)))))))))) 3 4854315389 7028226018048 33 315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4854315389 7028226018048 315 NB (by decide +kernel) rfl (by decide)))

private theorem near1103 : Good 2 596767611209 867985913228928 105 NB :=
  (chkN_sound [] sk_nil 2 596767611209 867985913228928 105 NB (by decide +kernel) rfl (by decide))

private theorem near1104 : Good 2 944399229389 1368747017014848 165 NB :=
  (chkN_sound [] sk_nil 2 944399229389 1368747017014848 165 NB (by decide +kernel) rfl (by decide))

private theorem near1105 : Good 2 1152978200297 1669203679286400 201 NB :=
  (chkN_sound [] sk_nil 2 1152978200297 1669203679286400 201 NB (by decide +kernel) rfl (by decide))

private theorem near1106 : Good 2 1222504523933 1769355900043584 213 NB :=
  (chkN_sound [] sk_nil 2 1222504523933 1769355900043584 213 NB (by decide +kernel) rfl (by decide))

private theorem near1107 : Good 2 1326794009387 1919584231179360 231 NB :=
  (chkN_sound [] sk_nil 2 1326794009387 1919584231179360 231 NB (by decide +kernel) rfl (by decide))

private theorem near1108 : Good 3 5793860303 8346018396432 39 NB :=
  (chkN_sound [(2, 596767611209, 867985913228928, 105), (2, 944399229389, 1368747017014848, 165), (2, 1152978200297, 1669203679286400, 201), (2, 1222504523933, 1769355900043584, 213), (2, 1326794009387, 1919584231179360, 231)] (sk_cons near1103 (sk_cons near1104 (sk_cons near1105 (sk_cons near1106 (sk_cons near1107 sk_nil))))) 3 5793860303 8346018396432 39 NB (by decide +kernel) rfl (by decide))

private theorem near1109 : Good 3 789374318579 1122978738446232 73 NB :=
  (chkN_sound [] sk_nil 3 789374318579 1122978738446232 73 NB (by decide +kernel) rfl (by decide))

private theorem near1110 : Good 3 11431129787 16252772666736 75 NB :=
  (chkN_sound [] sk_nil 3 11431129787 16252772666736 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1111 : Good 4 156590819 219632063064 17 NB :=
  (good_split (chkN_sound [(3, 4854315389, 7028226018048, 33), (3, 5793860303, 8346018396432, 39)] (sk_cons near1102 (sk_cons near1108 sk_nil)) 4 156590819 219632063064 17 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 789374318579, 1122978738446232, 73), (3, 11431129787, 16252772666736, 75)] (sk_cons near1109 (sk_cons near1110 sk_nil)) 4 156590819 219632063064 59 NB (by decide +kernel) rfl (by decide)))

private theorem near1112 : Good 2 10305711570847 14999165658475840 195 NB :=
  (chkN_sound [] sk_nil 2 10305711570847 14999165658475840 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1113 : Good 3 53397469279 77315286899360 33 NB :=
  (good_split (chkN_sound [(2, 10305711570847, 14999165658475840, 195)] (sk_cons near1112 sk_nil) 3 53397469279 77315286899360 33 203 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 53397469279 77315286899360 203 NB (by decide +kernel) rfl (by decide)))

private theorem near1114 : Good 2 8094022843291 11751923608702720 129 NB :=
  (chkN_sound [] sk_nil 2 8094022843291 11751923608702720 129 NB (by decide +kernel) rfl (by decide))

private theorem near1115 : Good 2 9496137036617 13771785478948500 151 NB :=
  (chkN_sound [] sk_nil 2 9496137036617 13771785478948500 151 NB (by decide +kernel) rfl (by decide))

private theorem near1116 : Good 2 9623601963283 13955409285334480 153 NB :=
  (chkN_sound [] sk_nil 2 9623601963283 13955409285334480 153 NB (by decide +kernel) rfl (by decide))

private theorem near1117 : Good 2 10005996743281 14506280704492420 159 NB :=
  (chkN_sound [] sk_nil 2 10005996743281 14506280704492420 159 NB (by decide +kernel) rfl (by decide))

private theorem near1118 : Good 2 10388391523279 15057152123650360 165 NB :=
  (chkN_sound [] sk_nil 2 10388391523279 15057152123650360 165 NB (by decide +kernel) rfl (by decide))

private theorem near1119 : Good 2 11025716156609 15975271155580260 175 NB :=
  (chkN_sound [] sk_nil 2 11025716156609 15975271155580260 175 NB (by decide +kernel) rfl (by decide))

private theorem near1120 : Good 2 12172900496603 17627885413054080 193 NB :=
  (chkN_sound [] sk_nil 2 12172900496603 17627885413054080 193 NB (by decide +kernel) rfl (by decide))

private theorem near1121 : Good 2 12300365423269 17811509219440060 195 NB :=
  (chkN_sound [] sk_nil 2 12300365423269 17811509219440060 195 NB (by decide +kernel) rfl (by decide))

private theorem near1122 : Good 2 12682760203267 18362380638598000 201 NB :=
  (chkN_sound [] sk_nil 2 12682760203267 18362380638598000 201 NB (by decide +kernel) rfl (by decide))

private theorem near1123 : Good 2 13447549763263 19464123476913880 213 NB :=
  (chkN_sound [] sk_nil 2 13447549763263 19464123476913880 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1124 : Good 3 63732463333 91811903192990 39 NB :=
  (good_split (chkN_sound [(2, 8094022843291, 11751923608702720, 129), (2, 9496137036617, 13771785478948500, 151), (2, 9623601963283, 13955409285334480, 153), (2, 10005996743281, 14506280704492420, 159), (2, 10388391523279, 15057152123650360, 165), (2, 11025716156609, 15975271155580260, 175), (2, 12172900496603, 17627885413054080, 193), (2, 12300365423269, 17811509219440060, 195), (2, 12682760203267, 18362380638598000, 201), (2, 13447549763263, 19464123476913880, 213)] (sk_cons near1114 (sk_cons near1115 (sk_cons near1116 (sk_cons near1117 (sk_cons near1118 (sk_cons near1119 (sk_cons near1120 (sk_cons near1121 (sk_cons near1122 (sk_cons near1123 sk_nil)))))))))) 3 63732463333 91811903192990 39 213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 63732463333 91811903192990 213 NB (by decide +kernel) rfl (by decide)))

private theorem near1125 : Good 2 6395638820417 9277834427923200 81 NB :=
  (chkN_sound [] sk_nil 2 6395638820417 9277834427923200 81 NB (by decide +kernel) rfl (by decide))

private theorem near1126 : Good 2 8338617702569 12061184756300160 105 NB :=
  (chkN_sound [] sk_nil 2 8338617702569 12061184756300160 105 NB (by decide +kernel) rfl (by decide))

private theorem near1127 : Good 2 10281596584721 14844535084677120 129 NB :=
  (chkN_sound [] sk_nil 2 10281596584721 14844535084677120 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1128 : Good 3 80957453423 115972930349040 49 NB :=
  (good_split (chkN_sound [(2, 6395638820417, 9277834427923200, 81), (2, 8338617702569, 12061184756300160, 105), (2, 10281596584721, 14844535084677120, 129)] (sk_cons near1125 (sk_cons near1126 (sk_cons near1127 sk_nil))) 3 80957453423 115972930349040 49 151 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 80957453423 115972930349040 151 NB (by decide +kernel) rfl (by decide)))

private theorem near1129 : Good 3 101627441531 144966162936300 61 NB :=
  (chkN_sound [] sk_nil 3 101627441531 144966162936300 61 NB (by decide +kernel) rfl (by decide))

private theorem near1130 : Good 3 105072439549 149798368367510 63 NB :=
  (chkN_sound [] sk_nil 3 105072439549 149798368367510 63 NB (by decide +kernel) rfl (by decide))

private theorem near1131 : Good 4 1722499009 2416102715605 17 NB :=
  (chkN_sound [(3, 53397469279, 77315286899360, 33), (3, 63732463333, 91811903192990, 39), (3, 80957453423, 115972930349040, 49), (3, 101627441531, 144966162936300, 61), (3, 105072439549, 149798368367510, 63)] (sk_cons near1113 (sk_cons near1124 (sk_cons near1128 (sk_cons near1129 (sk_cons near1130 sk_nil))))) 4 1722499009 2416102715605 17 NB (by decide +kernel) rfl (by decide))

private theorem near1132 : Good 4 208422380089 292350228851017 17 NB :=
  (chkN_sound [] sk_nil 4 208422380089 292350228851017 17 NB (by decide +kernel) rfl (by decide))

private theorem near1133 : Good 4 2292646180979 3215852667383088 17 NB :=
  (chkN_sound [] sk_nil 4 2292646180979 3215852667383088 17 NB (by decide +kernel) rfl (by decide))

private theorem near1134 : Good 2 784715418179 1141526234035200 105 NB :=
  (chkN_sound [] sk_nil 2 784715418179 1141526234035200 105 NB (by decide +kernel) rfl (by decide))

private theorem near1135 : Good 2 1241831195759 1800099061363200 165 NB :=
  (chkN_sound [] sk_nil 2 1241831195759 1800099061363200 165 NB (by decide +kernel) rfl (by decide))

private theorem near1136 : Good 2 1516100662307 2195242757760000 201 NB :=
  (chkN_sound [] sk_nil 2 1516100662307 2195242757760000 201 NB (by decide +kernel) rfl (by decide))

private theorem near1137 : Good 2 1607523817823 2326957323225600 213 NB :=
  (chkN_sound [] sk_nil 2 1607523817823 2326957323225600 213 NB (by decide +kernel) rfl (by decide))

private theorem near1138 : Good 3 7618596293 10976213788800 31 NB :=
  (chkN_sound [(2, 784715418179, 1141526234035200, 105), (2, 1241831195759, 1800099061363200, 165), (2, 1516100662307, 2195242757760000, 201), (2, 1607523817823, 2326957323225600, 213)] (sk_cons near1134 (sk_cons near1135 (sk_cons near1136 (sk_cons near1137 sk_nil)))) 3 7618596293 10976213788800 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1139 : Good 2 18815486921 27421631692800 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 18815486921 27421631692800 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18815486921 27421631692800 1789 3051 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18815486921 27421631692800 3051 3991 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 18815486921 27421631692800 3991 NB (by decide +kernel) rfl (by decide)))))

private theorem near1140 : Good 2 1415654769683 2061864747724800 73 NB :=
  (chkN_sound [] sk_nil 2 1415654769683 2061864747724800 73 NB (by decide +kernel) rfl (by decide))

private theorem near1141 : Good 2 20500455899 29841187430400 75 NB :=
  (chkN_sound [] sk_nil 2 20500455899 29841187430400 75 NB (by decide +kernel) rfl (by decide))

private theorem near1142 : Good 2 22185424877 32260743168000 81 NB :=
  (chkN_sound [] sk_nil 2 22185424877 32260743168000 81 NB (by decide +kernel) rfl (by decide))

private theorem near1143 : Good 2 2864728090763 4154780460748800 103 NB :=
  (chkN_sound [] sk_nil 2 2864728090763 4154780460748800 103 NB (by decide +kernel) rfl (by decide))

private theorem near1144 : Good 2 28925300789 41938966118400 105 NB :=
  (chkN_sound [] sk_nil 2 28925300789 41938966118400 105 NB (by decide +kernel) rfl (by decide))

private theorem near1145 : Good 2 3585894813347 5195189427916800 115 NB :=
  (chkN_sound [] sk_nil 2 3585894813347 5195189427916800 115 NB (by decide +kernel) rfl (by decide))

private theorem near1146 : Good 2 35665176701 51617189068800 129 NB :=
  (chkN_sound [] sk_nil 2 35665176701 51617189068800 129 NB (by decide +kernel) rfl (by decide))

private theorem near1147 : Good 2 4819292105243 6973562895052800 133 NB :=
  (chkN_sound [] sk_nil 2 4819292105243 6973562895052800 133 NB (by decide +kernel) rfl (by decide))

private theorem near1148 : Good 2 42405052613 61295412019200 153 NB :=
  (chkN_sound [] sk_nil 2 42405052613 61295412019200 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1149 : Good 3 280828163 403259289600 33 NB :=
  (good_split (chkN_sound [(2, 18815486921, 27421631692800, 69), (2, 1415654769683, 2061864747724800, 73), (2, 20500455899, 29841187430400, 75), (2, 22185424877, 32260743168000, 81), (2, 2864728090763, 4154780460748800, 103), (2, 28925300789, 41938966118400, 105), (2, 3585894813347, 5195189427916800, 115), (2, 35665176701, 51617189068800, 129), (2, 4819292105243, 6973562895052800, 133), (2, 42405052613, 61295412019200, 153)] (sk_cons near1139 (sk_cons near1140 (sk_cons near1141 (sk_cons near1142 (sk_cons near1143 (sk_cons near1144 (sk_cons near1145 (sk_cons near1146 (sk_cons near1147 (sk_cons near1148 sk_nil)))))))))) 3 280828163 403259289600 33 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 280828163 403259289600 153 NB (by decide +kernel) rfl (by decide)))

private theorem near1150 : Good 2 22457194067 32563187635200 69 NB :=
  (chkN_sound [] sk_nil 2 22457194067 32563187635200 69 NB (by decide +kernel) rfl (by decide))

private theorem near1151 : Good 2 1689652467041 2448464387923200 73 NB :=
  (chkN_sound [] sk_nil 2 1689652467041 2448464387923200 73 NB (by decide +kernel) rfl (by decide))

private theorem near1152 : Good 2 26479378079 38309632512000 81 NB :=
  (chkN_sound [] sk_nil 2 26479378079 38309632512000 81 NB (by decide +kernel) rfl (by decide))

private theorem near1153 : Good 2 2309068804889 3339163343827200 85 NB :=
  (chkN_sound [] sk_nil 2 2309068804889 3339163343827200 85 NB (by decide +kernel) rfl (by decide))

private theorem near1154 : Good 2 2654976629921 3836230825670400 91 NB :=
  (chkN_sound [] sk_nil 2 2654976629921 3836230825670400 91 NB (by decide +kernel) rfl (by decide))

private theorem near1155 : Good 2 3419191592201 4933801797139200 103 NB :=
  (chkN_sound [] sk_nil 2 3419191592201 4933801797139200 103 NB (by decide +kernel) rfl (by decide))

private theorem near1156 : Good 2 34523746103 49802522265600 105 NB :=
  (chkN_sound [] sk_nil 2 34523746103 49802522265600 105 NB (by decide +kernel) rfl (by decide))

private theorem near1157 : Good 2 4279938970769 6169287445651200 115 NB :=
  (chkN_sound [] sk_nil 2 4279938970769 6169287445651200 115 NB (by decide +kernel) rfl (by decide))

private theorem near1158 : Good 2 42568114127 61295412019200 129 NB :=
  (chkN_sound [] sk_nil 2 42568114127 61295412019200 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1159 : Good 3 335182001 478870406400 39 NB :=
  (good_split (chkN_sound [(2, 22457194067, 32563187635200, 69), (2, 1689652467041, 2448464387923200, 73), (2, 26479378079, 38309632512000, 81), (2, 2309068804889, 3339163343827200, 85), (2, 2654976629921, 3836230825670400, 91), (2, 3419191592201, 4933801797139200, 103), (2, 34523746103, 49802522265600, 105), (2, 4279938970769, 6169287445651200, 115), (2, 42568114127, 61295412019200, 129)] (sk_cons near1150 (sk_cons near1151 (sk_cons near1152 (sk_cons near1153 (sk_cons near1154 (sk_cons near1155 (sk_cons near1156 (sk_cons near1157 (sk_cons near1158 sk_nil))))))))) 3 335182001 478870406400 39 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 335182001 478870406400 129 NB (by decide +kernel) rfl (by decide)))

private theorem near1160 : Good 3 15228133613 21712992374400 43 NB :=
  (chkN_sound [] sk_nil 3 15228133613 21712992374400 43 NB (by decide +kernel) rfl (by decide))

private theorem near1161 : Good 3 20011271357 28442381769600 49 NB :=
  (chkN_sound [] sk_nil 3 20011271357 28442381769600 49 NB (by decide +kernel) rfl (by decide))

private theorem near1162 : Good 3 31534285013 44623160764800 61 NB :=
  (chkN_sound [] sk_nil 3 31534285013 44623160764800 61 NB (by decide +kernel) rfl (by decide))

private theorem near1163 : Good 3 552597353 781314873600 63 NB :=
  (chkN_sound [] sk_nil 3 552597353 781314873600 63 NB (by decide +kernel) rfl (by decide))

private theorem near1164 : Good 3 2056214750513 2908053959539200 63 NB :=
  (chkN_sound [] sk_nil 3 2056214750513 2908053959539200 63 NB (by decide +kernel) rfl (by decide))

private theorem near1165 : Good 3 606951191 856925990400 69 NB :=
  (chkN_sound [] sk_nil 3 606951191 856925990400 69 NB (by decide +kernel) rfl (by decide))

private theorem near1166 : Good 3 2724603896399 3847597696896000 69 NB :=
  (chkN_sound [] sk_nil 3 2724603896399 3847597696896000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1167 : Good 4 9058973 12601852800 17 NB :=
  (good_split (chkN_sound [(3, 7618596293, 10976213788800, 31), (3, 280828163, 403259289600, 33), (3, 335182001, 478870406400, 39), (3, 15228133613, 21712992374400, 43), (3, 20011271357, 28442381769600, 49), (3, 31534285013, 44623160764800, 61), (3, 552597353, 781314873600, 63), (3, 2056214750513, 2908053959539200, 63), (3, 606951191, 856925990400, 69), (3, 2724603896399, 3847597696896000, 69)] (sk_cons near1138 (sk_cons near1149 (sk_cons near1159 (sk_cons near1160 (sk_cons near1161 (sk_cons near1162 (sk_cons near1163 (sk_cons near1164 (sk_cons near1165 (sk_cons near1166 sk_nil)))))))))) 4 9058973 12601852800 17 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 9058973 12601852800 69 NB (by decide +kernel) rfl (by decide)))

private theorem near1168 : Good 2 6762061336877 9839526666240000 201 NB :=
  (chkN_sound [] sk_nil 2 6762061336877 9839526666240000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1169 : Good 3 33980207723 49197633331200 33 NB :=
  (good_split (chkN_sound [(2, 6762061336877, 9839526666240000, 201)] (sk_cons near1168 sk_nil) 3 33980207723 49197633331200 33 213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 33980207723 49197633331200 213 NB (by decide +kernel) rfl (by decide)))

private theorem near1170 : Good 2 6367452472997 9230705953766400 159 NB :=
  (chkN_sound [] sk_nil 2 6367452472997 9230705953766400 159 NB (by decide +kernel) rfl (by decide))

private theorem near1171 : Good 2 6610794605723 9581239091251200 165 NB :=
  (chkN_sound [] sk_nil 2 6610794605723 9581239091251200 165 NB (by decide +kernel) rfl (by decide))

private theorem near1172 : Good 2 7827505269353 11333904778675200 195 NB :=
  (chkN_sound [] sk_nil 2 7827505269353 11333904778675200 195 NB (by decide +kernel) rfl (by decide))

private theorem near1173 : Good 2 8070847402079 11684437916160000 201 NB :=
  (chkN_sound [] sk_nil 2 8070847402079 11684437916160000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1174 : Good 3 40557022121 58422189580800 39 NB :=
  (good_split (chkN_sound [(2, 6367452472997, 9230705953766400, 159), (2, 6610794605723, 9581239091251200, 165), (2, 7827505269353, 11333904778675200, 195), (2, 8070847402079, 11684437916160000, 201)] (sk_cons near1170 (sk_cons near1171 (sk_cons near1172 (sk_cons near1173 sk_nil)))) 3 40557022121 58422189580800 39 227 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40557022121 58422189580800 227 NB (by decide +kernel) rfl (by decide)))

private theorem near1175 : Good 4 1096135733 1537426041600 17 NB :=
  (chkN_sound [(3, 33980207723, 49197633331200, 33), (3, 40557022121, 58422189580800, 39)] (sk_cons near1169 (sk_cons near1174 sk_nil)) 4 1096135733 1537426041600 17 NB (by decide +kernel) rfl (by decide))

private theorem near1176 : Good 3 711392090717 1014764196720000 61 NB :=
  (chkN_sound [] sk_nil 3 711392090717 1014764196720000 61 NB (by decide +kernel) rfl (by decide))

private theorem near1177 : Good 3 735507076843 1048589669944000 63 NB :=
  (chkN_sound [] sk_nil 3 735507076843 1048589669944000 63 NB (by decide +kernel) rfl (by decide))

private theorem near1178 : Good 3 807852035221 1150066089616000 69 NB :=
  (chkN_sound [] sk_nil 3 807852035221 1150066089616000 69 NB (by decide +kernel) rfl (by decide))

private theorem near1179 : Good 4 12057493063 16912736612000 17 NB :=
  (chkN_sound [(3, 711392090717, 1014764196720000, 61), (3, 735507076843, 1048589669944000, 63), (3, 807852035221, 1150066089616000, 69)] (sk_cons near1176 (sk_cons near1177 (sk_cons near1178 sk_nil))) 4 12057493063 16912736612000 17 NB (by decide +kernel) rfl (by decide))

private theorem near1180 : Good 4 1458956660623 2046453731904800 17 NB :=
  (chkN_sound [] sk_nil 4 1458956660623 2046453731904800 17 NB (by decide +kernel) rfl (by decide))

private theorem near1181 : Good 4 16048523266853 22510992101107200 17 NB :=
  (chkN_sound [] sk_nil 4 16048523266853 22510992101107200 17 NB (by decide +kernel) rfl (by decide))

private theorem near1182 : Good 2 12233155608443 17704698912817152 129 NB :=
  (chkN_sound [] sk_nil 2 12233155608443 17704698912817152 129 NB (by decide +kernel) rfl (by decide))

private theorem near1183 : Good 2 14544933046259 21024329958970368 153 NB :=
  (chkN_sound [] sk_nil 2 14544933046259 21024329958970368 153 NB (by decide +kernel) rfl (by decide))

private theorem near1184 : Good 2 15122877405713 21854237720508672 159 NB :=
  (chkN_sound [] sk_nil 2 15122877405713 21854237720508672 159 NB (by decide +kernel) rfl (by decide))

private theorem near1185 : Good 2 15700821765167 22684145482046976 165 NB :=
  (chkN_sound [] sk_nil 2 15700821765167 22684145482046976 165 NB (by decide +kernel) rfl (by decide))

private theorem near1186 : Good 2 18590543562437 26833684289738496 195 NB :=
  (chkN_sound [] sk_nil 2 18590543562437 26833684289738496 195 NB (by decide +kernel) rfl (by decide))

private theorem near1187 : Good 3 96324059909 138317960256384 33 NB :=
  (chkN_sound [(2, 12233155608443, 17704698912817152, 129), (2, 14544933046259, 21024329958970368, 153), (2, 15122877405713, 21854237720508672, 159), (2, 15700821765167, 22684145482046976, 165), (2, 18590543562437, 26833684289738496, 195)] (sk_cons near1182 (sk_cons near1183 (sk_cons near1184 (sk_cons near1185 (sk_cons near1186 sk_nil))))) 3 96324059909 138317960256384 33 NB (by decide +kernel) rfl (by decide))

private theorem near1188 : Good 3 114967426343 164252577804456 39 NB :=
  (chkN_sound [] sk_nil 3 114967426343 164252577804456 39 NB (by decide +kernel) rfl (by decide))

private theorem near1189 : Good 4 3107227739 4322436258012 17 NB :=
  (chkN_sound [(3, 96324059909, 138317960256384, 33), (3, 114967426343, 164252577804456, 39)] (sk_cons near1187 (sk_cons near1188 sk_nil)) 4 3107227739 4322436258012 17 NB (by decide +kernel) rfl (by decide))

private theorem near1190 : Good 4 375974556419 527337223477464 17 NB :=
  (chkN_sound [] sk_nil 4 375974556419 527337223477464 17 NB (by decide +kernel) rfl (by decide))

private theorem near1191 : Good 4 4135720120609 5801069661273605 17 NB :=
  (chkN_sound [] sk_nil 4 4135720120609 5801069661273605 17 NB (by decide +kernel) rfl (by decide))

private theorem near1192 : Good 4 152254159211 211799376747516 17 NB :=
  (chkN_sound [] sk_nil 4 152254159211 211799376747516 17 NB (by decide +kernel) rfl (by decide))

private theorem near1193 : Good 4 1065779114477 1482595637245728 17 NB :=
  (chkN_sound [] sk_nil 4 1065779114477 1482595637245728 17 NB (by decide +kernel) rfl (by decide))


/- Increase the exponent of 7 using representatives made from divisors of 9. -/

private lemma twice_pow {p : ℕ} (h : 2 ≤ p) (e : ℕ) : sigmaPE p e ≤ 2 * p ^ e := by
  have := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 2) h e
  simpa [Nat.mul_comm] using this.le

private lemma sig_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (i j : ℕ) :
    ∑ d ∈ (p ^ i * q ^ j).divisors, d ≤ 4 * (p ^ i * q ^ j) := by
  rw [sig_mul_pow hq (not_dvd_pow hq hp hne.symm), sum_divisors_prime_pow_eq_sigmaPE hp]
  exact (Nat.mul_le_mul (twice_pow hp.two_le i) (twice_pow hq.two_le j)).trans_eq (by ring)

private lemma low_lift {m p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp7 : p ≤ 7)
    (hnd : ¬ p ∣ m) (hm : 0 < m) (hk : 7 ≤ p ^ k) (hb : 56133 ∣ m * p ^ k)
    (hs : ∑ d ∈ m.divisors, d ≤ 4 * m) (hc : Cov (m * p ^ k))
    (hr : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % p = c) :
    Cov (m * p ^ (k + 1)) := by
  refine cov_lift hp hnd hm 13 hc hr ?_ ?_
  · intro t ht hu
    obtain ⟨T,hT,hs⟩ := base_facts t ht (by omega)
    exact ⟨T, hT.trans (prop_mono (hb.trans ⟨p, by rw [pow_succ, mul_assoc]⟩) (by positivity)), hs⟩
  · have h3 := three_le_prop ((by decide : 3 ∣ 56133).trans hb) (by positivity)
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

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (729 * (7 * 11 ^ b)) := by
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
  rw [← mul_assoc]
  exact cov11 j

private lemma base_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 56133 ∣ 729 * (7 ^ a * 11 ^ b) := by
  exact Nat.mul_dvd_mul_left 729 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 11 hb))

private lemma cov7 {b : ℕ} (hb : 1 ≤ b) : ∀ k, Cov (729 * 11 ^ b * 7 ^ (k + 1))
  | 0 => by simpa [mul_assoc, mul_left_comm, mul_comm] using covM0 hb
  | k + 1 => by
    have hn : ¬ 7 ∣ 729 * 11 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 729) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (by decide) (by decide) (by decide) hn (by positivity)
      (pow_ge_self (by decide) (Nat.succ_pos k)) ?_ ?_ (cov7 hb k) ?_
    · rw [show 729 * 11 ^ b * 7 ^ (k + 1) = 729 * (7 ^ (k + 1) * 11 ^ b) by ring]
      exact base_dvd (Nat.succ_pos k) hb
    · exact sig_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 11) (by decide) 6 b
    · exact residues7 (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 729) _)


private lemma lsk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) (t : ∀ y ∈ l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0) :
    ∀ y ∈ x :: l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0 := List.forall_mem_cons.2 ⟨h, t⟩


private theorem cover0 : LGh 2 134827 196425216 105 0 :=
  lchk_sound [] lsk_nil
    2 134827 196425216 105 0 (by decide +kernel) rfl (by decide)

private theorem cover1 : LGh 2 132209 192647808 103 0 :=
  lchk_sound [] lsk_nil
    2 132209 192647808 103 0 (by decide +kernel) rfl (by decide)

private theorem cover2 : LGh 2 126973 185092992 99 0 :=
  lchk_sound [] lsk_nil
    2 126973 185092992 99 0 (by decide +kernel) rfl (by decide)

private theorem cover3 : LGh 2 140063 203980032 109 0 :=
  lchk_sound [] lsk_nil
    2 140063 203980032 109 0 (by decide +kernel) rfl (by decide)

private theorem cover4 : LGh 2 142681 207757440 111 0 :=
  lchk_sound [] lsk_nil
    2 142681 207757440 111 0 (by decide +kernel) rfl (by decide)

private theorem cover5 : LGh 2 147917 215312256 115 0 :=
  lchk_sound [] lsk_nil
    2 147917 215312256 115 0 (by decide +kernel) rfl (by decide)

private theorem cover6 : LGh 2 166243 241754112 129 0 :=
  lchk_sound [] lsk_nil
    2 166243 241754112 129 0 (by decide +kernel) rfl (by decide)

private theorem cover7 : LGh 2 171479 249308928 133 0 :=
  lchk_sound [] lsk_nil
    2 171479 249308928 133 0 (by decide +kernel) rfl (by decide)

private theorem cover8 : LGh 2 179333 260641152 139 0 :=
  lchk_sound [] lsk_nil
    2 179333 260641152 139 0 (by decide +kernel) rfl (by decide)

private theorem cover9 : LGh 3 1309 1888704 19 0 :=
  lchk_sound [(2, 134827, 196425216, 105), (2, 132209, 192647808, 103), (2, 126973, 185092992, 99), (2, 140063, 203980032, 109), (2, 142681, 207757440, 111), (2, 147917, 215312256, 115), (2, 166243, 241754112, 129), (2, 171479, 249308928, 133), (2, 179333, 260641152, 139)] (lsk_cons cover0 (lsk_cons cover1 (lsk_cons cover2 (lsk_cons cover3 (lsk_cons cover4 (lsk_cons cover5 (lsk_cons cover6 (lsk_cons cover7 (lsk_cons cover8 lsk_nil)))))))))
    3 1309 1888704 19 0 (by decide +kernel) rfl (by decide)

private theorem cover10 : LGh 2 89243 130110720 63 0 :=
  lchk_sound [] lsk_nil
    2 89243 130110720 63 0 (by decide +kernel) rfl (by decide)

private theorem cover11 : LGh 2 98021 142702080 69 0 :=
  lchk_sound [] lsk_nil
    2 98021 142702080 69 0 (by decide +kernel) rfl (by decide)

private theorem cover12 : LGh 3 1463 2098560 21 0 :=
  lchk_sound [(2, 89243, 130110720, 63), (2, 98021, 142702080, 69)] (lsk_cons cover10 (lsk_cons cover11 lsk_nil))
    3 1463 2098560 21 0 (by decide +kernel) rfl (by decide)

private theorem cover13 : LGh 3 1771 2518272 25 0 :=
  lchk_sound [] lsk_nil
    3 1771 2518272 25 0 (by decide +kernel) rfl (by decide)

private theorem cover14 : LGh 3 2233 3147840 31 0 :=
  lchk_sound [] lsk_nil
    3 2233 3147840 31 0 (by decide +kernel) rfl (by decide)

private theorem cover15 : LGh 3 2387 3357696 33 0 :=
  lchk_sound [] lsk_nil
    3 2387 3357696 33 0 (by decide +kernel) rfl (by decide)

private theorem cover16 : LGh 4 77 104928 17 0 :=
  lchk_sound [(3, 1309, 1888704, 19), (3, 1463, 2098560, 21), (3, 1771, 2518272, 25), (3, 2233, 3147840, 31), (3, 2387, 3357696, 33)] (lsk_cons cover9 (lsk_cons cover12 (lsk_cons cover13 (lsk_cons cover14 (lsk_cons cover15 lsk_nil)))))
    4 77 104928 17 0 (by decide +kernel) rfl (by decide)

private theorem cover17 : LGh 3 19943 28409256 39 0 :=
  lchk_sound [] lsk_nil
    3 19943 28409256 39 0 (by decide +kernel) rfl (by decide)

private theorem cover18 : LGh 3 16709 23923584 33 0 :=
  lchk_sound [] lsk_nil
    3 16709 23923584 33 0 (by decide +kernel) rfl (by decide)

private theorem cover19 : LGh 3 15631 22428360 31 0 :=
  lchk_sound [] lsk_nil
    3 15631 22428360 31 0 (by decide +kernel) rfl (by decide)

private theorem cover20 : LGh 3 22099 31399704 43 0 :=
  lchk_sound [] lsk_nil
    3 22099 31399704 43 0 (by decide +kernel) rfl (by decide)

private theorem cover21 : LGh 3 23177 32894928 45 0 :=
  lchk_sound [] lsk_nil
    3 23177 32894928 45 0 (by decide +kernel) rfl (by decide)

private theorem cover22 : LGh 4 539 747612 17 0 :=
  lchk_sound [(3, 19943, 28409256, 39), (3, 16709, 23923584, 33), (3, 15631, 22428360, 31), (3, 22099, 31399704, 43), (3, 23177, 32894928, 45)] (lsk_cons cover17 (lsk_cons cover18 (lsk_cons cover19 (lsk_cons cover20 (lsk_cons cover21 lsk_nil)))))
    4 539 747612 17 0 (by decide +kernel) rfl (by decide)

private theorem cover23 : LGh 4 5929 8286033 17 0 :=
  lchk_sound [] lsk_nil
    4 5929 8286033 17 0 (by decide +kernel) rfl (by decide)

private theorem cover24 : LGh 4 65219 91208664 17 0 :=
  lchk_sound [] lsk_nil
    4 65219 91208664 17 0 (by decide +kernel) rfl (by decide)

private theorem cover25 : LGh 4 717409 1003357605 17 0 :=
  lchk_sound [] lsk_nil
    4 717409 1003357605 17 0 (by decide +kernel) rfl (by decide)

private theorem cover26 : LGh 4 7891499 11036995956 17 0 :=
  lchk_sound [] lsk_nil
    4 7891499 11036995956 17 0 (by decide +kernel) rfl (by decide)

private theorem cover27 : LGh 4 86806489 121407017817 17 0 :=
  lchk_sound [] lsk_nil
    4 86806489 121407017817 17 0 (by decide +kernel) rfl (by decide)

private theorem cover28 : LGh 4 954871379 1335477258288 17 0 :=
  lchk_sound [] lsk_nil
    4 954871379 1335477258288 17 0 (by decide +kernel) rfl (by decide)

private theorem cover29 : LGh 4 10503585169 14690249903469 17 0 :=
  lchk_sound [] lsk_nil
    4 10503585169 14690249903469 17 0 (by decide +kernel) rfl (by decide)

private theorem cover30 : LGh 4 115539436859 161592749000460 17 0 :=
  lchk_sound [] lsk_nil
    4 115539436859 161592749000460 17 0 (by decide +kernel) rfl (by decide)

private theorem cover31 : LGh 4 1270933805449 1777520239067361 17 0 :=
  lchk_sound [] lsk_nil
    4 1270933805449 1777520239067361 17 0 (by decide +kernel) rfl (by decide)

private theorem cover32 : LGh 4 13980271859939 19552722629803272 17 0 :=
  lchk_sound [] lsk_nil
    4 13980271859939 19552722629803272 17 0 (by decide +kernel) rfl (by decide)

private theorem cover33 : LGh 4 3773 5246400 17 0 :=
  lchk_sound [] lsk_nil
    4 3773 5246400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover34 : LGh 4 41503 58147600 17 0 :=
  lchk_sound [] lsk_nil
    4 41503 58147600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover35 : LGh 4 456533 640060800 17 0 :=
  lchk_sound [] lsk_nil
    4 456533 640060800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover36 : LGh 4 5021863 7041106000 17 0 :=
  lchk_sound [] lsk_nil
    4 5021863 7041106000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover37 : LGh 4 55240493 77452603200 17 0 :=
  lchk_sound [] lsk_nil
    4 55240493 77452603200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover38 : LGh 4 607645423 851979072400 17 0 :=
  lchk_sound [] lsk_nil
    4 607645423 851979072400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover39 : LGh 4 6684099653 9371770233600 17 0 :=
  lchk_sound [] lsk_nil
    4 6684099653 9371770233600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover40 : LGh 4 73525096183 103089473006800 17 0 :=
  lchk_sound [] lsk_nil
    4 73525096183 103089473006800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover41 : LGh 4 808776058013 1133984203512000 17 0 :=
  lchk_sound [] lsk_nil
    4 808776058013 1133984203512000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover42 : LGh 4 8896536638143 12473826239069200 17 0 :=
  lchk_sound [] lsk_nil
    4 8896536638143 12473826239069200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover43 : LGh 4 26411 36737916 17 0 :=
  lchk_sound [] lsk_nil
    4 26411 36737916 17 0 (by decide +kernel) rfl (by decide)

private theorem cover44 : LGh 4 290521 407178569 17 0 :=
  lchk_sound [] lsk_nil
    4 290521 407178569 17 0 (by decide +kernel) rfl (by decide)

private theorem cover45 : LGh 4 3195731 4482025752 17 0 :=
  lchk_sound [] lsk_nil
    4 3195731 4482025752 17 0 (by decide +kernel) rfl (by decide)

private theorem cover46 : LGh 4 35153041 49305344765 17 0 :=
  lchk_sound [] lsk_nil
    4 35153041 49305344765 17 0 (by decide +kernel) rfl (by decide)

private theorem cover47 : LGh 4 386683451 542361853908 17 0 :=
  lchk_sound [] lsk_nil
    4 386683451 542361853908 17 0 (by decide +kernel) rfl (by decide)

private theorem cover48 : LGh 4 4253517961 5965983454481 17 0 :=
  lchk_sound [] lsk_nil
    4 4253517961 5965983454481 17 0 (by decide +kernel) rfl (by decide)

private theorem cover49 : LGh 4 46788697571 65625821060784 17 0 :=
  lchk_sound [] lsk_nil
    4 46788697571 65625821060784 17 0 (by decide +kernel) rfl (by decide)

private theorem cover50 : LGh 4 514675673281 721884034730117 17 0 :=
  lchk_sound [] lsk_nil
    4 514675673281 721884034730117 17 0 (by decide +kernel) rfl (by decide)

private theorem cover51 : LGh 4 5661432406091 7940724385092780 17 0 :=
  lchk_sound [] lsk_nil
    4 5661432406091 7940724385092780 17 0 (by decide +kernel) rfl (by decide)

private theorem cover52 : LGh 4 184877 257178528 17 0 :=
  lchk_sound [] lsk_nil
    4 184877 257178528 17 0 (by decide +kernel) rfl (by decide)

private theorem cover53 : LGh 4 2033647 2850395352 17 0 :=
  lchk_sound [] lsk_nil
    4 2033647 2850395352 17 0 (by decide +kernel) rfl (by decide)

private theorem cover54 : LGh 4 22370117 31375780416 17 0 :=
  lchk_sound [] lsk_nil
    4 22370117 31375780416 17 0 (by decide +kernel) rfl (by decide)

private theorem cover55 : LGh 4 246071287 345155016120 17 0 :=
  lchk_sound [] lsk_nil
    4 246071287 345155016120 17 0 (by decide +kernel) rfl (by decide)

private theorem cover56 : LGh 4 2706784157 3796726608864 17 0 :=
  lchk_sound [] lsk_nil
    4 2706784157 3796726608864 17 0 (by decide +kernel) rfl (by decide)

private theorem cover57 : LGh 4 29774625727 41764014129048 17 0 :=
  lchk_sound [] lsk_nil
    4 29774625727 41764014129048 17 0 (by decide +kernel) rfl (by decide)

private theorem cover58 : LGh 4 327520882997 459404176851072 17 0 :=
  lchk_sound [] lsk_nil
    4 327520882997 459404176851072 17 0 (by decide +kernel) rfl (by decide)

private theorem cover59 : LGh 4 3602729712967 5053445966793336 17 0 :=
  lchk_sound [] lsk_nil
    4 3602729712967 5053445966793336 17 0 (by decide +kernel) rfl (by decide)

private theorem cover60 : LGh 4 1294139 1800262812 17 0 :=
  lchk_sound [] lsk_nil
    4 1294139 1800262812 17 0 (by decide +kernel) rfl (by decide)

private theorem cover61 : LGh 4 14235529 19952912833 17 0 :=
  lchk_sound [] lsk_nil
    4 14235529 19952912833 17 0 (by decide +kernel) rfl (by decide)

private theorem cover62 : LGh 4 156590819 219632063064 17 0 :=
  lchk_sound [] lsk_nil
    4 156590819 219632063064 17 0 (by decide +kernel) rfl (by decide)

private theorem cover63 : LGh 4 1722499009 2416102715605 17 0 :=
  lchk_sound [] lsk_nil
    4 1722499009 2416102715605 17 0 (by decide +kernel) rfl (by decide)

private theorem cover64 : LGh 4 18947489099 26577279893556 17 0 :=
  lchk_sound [] lsk_nil
    4 18947489099 26577279893556 17 0 (by decide +kernel) rfl (by decide)

private theorem cover65 : LGh 4 208422380089 292350228851017 17 0 :=
  lchk_sound [] lsk_nil
    4 208422380089 292350228851017 17 0 (by decide +kernel) rfl (by decide)

private theorem cover66 : LGh 4 2292646180979 3215852667383088 17 0 :=
  lchk_sound [] lsk_nil
    4 2292646180979 3215852667383088 17 0 (by decide +kernel) rfl (by decide)

private theorem cover67 : LGh 4 9058973 12601852800 17 0 :=
  lchk_sound [] lsk_nil
    4 9058973 12601852800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover68 : LGh 4 99648703 139670535200 17 0 :=
  lchk_sound [] lsk_nil
    4 99648703 139670535200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover69 : LGh 4 1096135733 1537426041600 17 0 :=
  lchk_sound [] lsk_nil
    4 1096135733 1537426041600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover70 : LGh 4 12057493063 16912736612000 17 0 :=
  lchk_sound [] lsk_nil
    4 12057493063 16912736612000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover71 : LGh 4 132632423693 186041152886400 17 0 :=
  lchk_sound [] lsk_nil
    4 132632423693 186041152886400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover72 : LGh 4 1458956660623 2046453731904800 17 0 :=
  lchk_sound [] lsk_nil
    4 1458956660623 2046453731904800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover73 : LGh 4 16048523266853 22510992101107200 17 0 :=
  lchk_sound [] lsk_nil
    4 16048523266853 22510992101107200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover74 : LGh 4 63412811 88212982716 17 0 :=
  lchk_sound [] lsk_nil
    4 63412811 88212982716 17 0 (by decide +kernel) rfl (by decide)

private theorem cover75 : LGh 4 697540921 977693891769 17 0 :=
  lchk_sound [] lsk_nil
    4 697540921 977693891769 17 0 (by decide +kernel) rfl (by decide)

private theorem cover76 : LGh 4 7672950131 10761983891352 17 0 :=
  lchk_sound [] lsk_nil
    4 7672950131 10761983891352 17 0 (by decide +kernel) rfl (by decide)

private theorem cover77 : LGh 4 84402451441 118389173886765 17 0 :=
  lchk_sound [] lsk_nil
    4 84402451441 118389173886765 17 0 (by decide +kernel) rfl (by decide)

private theorem cover78 : LGh 4 928426965851 1302288263836308 17 0 :=
  lchk_sound [] lsk_nil
    4 928426965851 1302288263836308 17 0 (by decide +kernel) rfl (by decide)

private theorem cover79 : LGh 4 10212696624361 14325178253281281 17 0 :=
  lchk_sound [] lsk_nil
    4 10212696624361 14325178253281281 17 0 (by decide +kernel) rfl (by decide)

private theorem cover80 : LGh 4 443889677 617490892128 17 0 :=
  lchk_sound [] lsk_nil
    4 443889677 617490892128 17 0 (by decide +kernel) rfl (by decide)

private theorem cover81 : LGh 4 4882786447 6843857387752 17 0 :=
  lchk_sound [] lsk_nil
    4 4882786447 6843857387752 17 0 (by decide +kernel) rfl (by decide)

private theorem cover82 : LGh 4 53710650917 75333888839616 17 0 :=
  lchk_sound [] lsk_nil
    4 53710650917 75333888839616 17 0 (by decide +kernel) rfl (by decide)

private theorem cover83 : LGh 4 590817160087 828724234810120 17 0 :=
  lchk_sound [] lsk_nil
    4 590817160087 828724234810120 17 0 (by decide +kernel) rfl (by decide)

private theorem cover84 : LGh 4 6498988760957 9116018040485664 17 0 :=
  lchk_sound [] lsk_nil
    4 6498988760957 9116018040485664 17 0 (by decide +kernel) rfl (by decide)

private theorem cover85 : LGh 4 3107227739 4322436258012 17 0 :=
  lchk_sound [] lsk_nil
    4 3107227739 4322436258012 17 0 (by decide +kernel) rfl (by decide)

private theorem cover86 : LGh 4 34179505129 47907001859633 17 0 :=
  lchk_sound [] lsk_nil
    4 34179505129 47907001859633 17 0 (by decide +kernel) rfl (by decide)

private theorem cover87 : LGh 4 375974556419 527337223477464 17 0 :=
  lchk_sound [] lsk_nil
    4 375974556419 527337223477464 17 0 (by decide +kernel) rfl (by decide)

private theorem cover88 : LGh 4 4135720120609 5801069661273605 17 0 :=
  lchk_sound [] lsk_nil
    4 4135720120609 5801069661273605 17 0 (by decide +kernel) rfl (by decide)

private theorem cover89 : LGh 4 21750594173 30257053819200 17 0 :=
  lchk_sound [] lsk_nil
    4 21750594173 30257053819200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover90 : LGh 4 239256535903 335349013162800 17 0 :=
  lchk_sound [] lsk_nil
    4 239256535903 335349013162800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover91 : LGh 4 2631821894933 3691360565942400 17 0 :=
  lchk_sound [] lsk_nil
    4 2631821894933 3691360565942400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover92 : LGh 4 152254159211 211799376747516 17 0 :=
  lchk_sound [] lsk_nil
    4 152254159211 211799376747516 17 0 (by decide +kernel) rfl (by decide)

private theorem cover93 : LGh 4 1674795751321 2347443092284969 17 0 :=
  lchk_sound [] lsk_nil
    4 1674795751321 2347443092284969 17 0 (by decide +kernel) rfl (by decide)

private theorem cover94 : LGh 4 1065779114477 1482595637245728 17 0 :=
  lchk_sound [] lsk_nil
    4 1065779114477 1482595637245728 17 0 (by decide +kernel) rfl (by decide)

private theorem cover95 : LGh 4 11723570259247 16432101646140152 17 0 :=
  lchk_sound [] lsk_nil
    4 11723570259247 16432101646140152 17 0 (by decide +kernel) rfl (by decide)

private theorem cover96 : LGh 4 7460453801339 10378169460733212 17 0 :=
  lchk_sound [] lsk_nil
    4 7460453801339 10378169460733212 17 0 (by decide +kernel) rfl (by decide)

private def Seed (a b : ℕ) : Prop :=
  let u := 7 ^ a * 11 ^ b
  let s := sigmaPE 3 6 * sigmaPE 7 a * sigmaPE 11 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 11 ^ b = u)
    (hs : sigmaPE 3 6 * sigmaPE 7 a * sigmaPE 11 b = s) (hinv : 1334 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : LGh 4 u s 17 0) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact hl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private def size (a b : ℕ) := 729 * (7 ^ a * 11 ^ b) * 17 ^ 4

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    size i j ≤ size a b :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))

private theorem seed_1 : Seed 1 1 := by
  exact seed_of_checks (u := 77) (s := 104928) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near181 cover16

private theorem seed_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 b < NB) : Seed 2 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 12))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 539) (s := 747612) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover22
  · exact seed_of_checks (u := 5929) (s := 8286033) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover23
  · exact seed_of_checks (u := 65219) (s := 91208664) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover24
  · exact seed_of_checks (u := 717409) (s := 1003357605) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near252 cover25
  · exact seed_of_checks (u := 7891499) (s := 11036995956) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover26
  · exact seed_of_checks (u := 86806489) (s := 121407017817) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near275 cover27
  · exact seed_of_checks (u := 954871379) (s := 1335477258288) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover28
  · exact seed_of_checks (u := 10503585169) (s := 14690249903469) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover29
  · exact seed_of_checks (u := 115539436859) (s := 161592749000460) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover30
  · exact seed_of_checks (u := 1270933805449) (s := 1777520239067361) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near276 cover31
  · exact seed_of_checks (u := 13980271859939) (s := 19552722629803272) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover32

private theorem seed_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 b < NB) : Seed 3 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 11))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3773) (s := 5246400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near416 cover33
  · exact seed_of_checks (u := 41503) (s := 58147600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover34
  · exact seed_of_checks (u := 456533) (s := 640060800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near514 cover35
  · exact seed_of_checks (u := 5021863) (s := 7041106000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near701 cover36
  · exact seed_of_checks (u := 55240493) (s := 77452603200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover37
  · exact seed_of_checks (u := 607645423) (s := 851979072400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near748 cover38
  · exact seed_of_checks (u := 6684099653) (s := 9371770233600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near749 cover39
  · exact seed_of_checks (u := 73525096183) (s := 103089473006800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover40
  · exact seed_of_checks (u := 808776058013) (s := 1133984203512000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near750 cover41
  · exact seed_of_checks (u := 8896536638143) (s := 12473826239069200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near751 cover42

private theorem seed_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 b < NB) : Seed 4 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 10))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 26411) (s := 36737916) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near845 cover43
  · exact seed_of_checks (u := 290521) (s := 407178569) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover44
  · exact seed_of_checks (u := 3195731) (s := 4482025752) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near912 cover45
  · exact seed_of_checks (u := 35153041) (s := 49305344765) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1019 cover46
  · exact seed_of_checks (u := 386683451) (s := 542361853908) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover47
  · exact seed_of_checks (u := 4253517961) (s := 5965983454481) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1027 cover48
  · exact seed_of_checks (u := 46788697571) (s := 65625821060784) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1028 cover49
  · exact seed_of_checks (u := 514675673281) (s := 721884034730117) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover50
  · exact seed_of_checks (u := 5661432406091) (s := 7940724385092780) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1029 cover51

private theorem seed_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 b < NB) : Seed 5 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 9))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 184877) (s := 257178528) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover52
  · exact seed_of_checks (u := 2033647) (s := 2850395352) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover53
  · exact seed_of_checks (u := 22370117) (s := 31375780416) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover54
  · exact seed_of_checks (u := 246071287) (s := 345155016120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1048 cover55
  · exact seed_of_checks (u := 2706784157) (s := 3796726608864) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover56
  · exact seed_of_checks (u := 29774625727) (s := 41764014129048) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1049 cover57
  · exact seed_of_checks (u := 327520882997) (s := 459404176851072) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover58
  · exact seed_of_checks (u := 3602729712967) (s := 5053445966793336) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover59

private theorem seed_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 b < NB) : Seed 6 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 8))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1294139) (s := 1800262812) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1091 cover60
  · exact seed_of_checks (u := 14235529) (s := 19952912833) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover61
  · exact seed_of_checks (u := 156590819) (s := 219632063064) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1111 cover62
  · exact seed_of_checks (u := 1722499009) (s := 2416102715605) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1131 cover63
  · exact seed_of_checks (u := 18947489099) (s := 26577279893556) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover64
  · exact seed_of_checks (u := 208422380089) (s := 292350228851017) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1132 cover65
  · exact seed_of_checks (u := 2292646180979) (s := 3215852667383088) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1133 cover66

private theorem seed_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 b < NB) : Seed 7 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 8))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 9058973) (s := 12601852800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1167 cover67
  · exact seed_of_checks (u := 99648703) (s := 139670535200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover68
  · exact seed_of_checks (u := 1096135733) (s := 1537426041600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1175 cover69
  · exact seed_of_checks (u := 12057493063) (s := 16912736612000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1179 cover70
  · exact seed_of_checks (u := 132632423693) (s := 186041152886400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover71
  · exact seed_of_checks (u := 1458956660623) (s := 2046453731904800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1180 cover72
  · exact seed_of_checks (u := 16048523266853) (s := 22510992101107200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1181 cover73

private theorem seed_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 b < NB) : Seed 8 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 7))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 63412811) (s := 88212982716) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover74
  · exact seed_of_checks (u := 697540921) (s := 977693891769) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover75
  · exact seed_of_checks (u := 7672950131) (s := 10761983891352) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover76
  · exact seed_of_checks (u := 84402451441) (s := 118389173886765) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover77
  · exact seed_of_checks (u := 928426965851) (s := 1302288263836308) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover78
  · exact seed_of_checks (u := 10212696624361) (s := 14325178253281281) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover79

private theorem seed_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 b < NB) : Seed 9 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 6))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 443889677) (s := 617490892128) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover80
  · exact seed_of_checks (u := 4882786447) (s := 6843857387752) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover81
  · exact seed_of_checks (u := 53710650917) (s := 75333888839616) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover82
  · exact seed_of_checks (u := 590817160087) (s := 828724234810120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover83
  · exact seed_of_checks (u := 6498988760957) (s := 9116018040485664) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover84

private theorem seed_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 b < NB) : Seed 10 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 5))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3107227739) (s := 4322436258012) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1189 cover85
  · exact seed_of_checks (u := 34179505129) (s := 47907001859633) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover86
  · exact seed_of_checks (u := 375974556419) (s := 527337223477464) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1190 cover87
  · exact seed_of_checks (u := 4135720120609) (s := 5801069661273605) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1191 cover88

private theorem seed_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 11 b < NB) : Seed 11 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 21750594173) (s := 30257053819200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover89
  · exact seed_of_checks (u := 239256535903) (s := 335349013162800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover90
  · exact seed_of_checks (u := 2631821894933) (s := 3691360565942400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover91

private theorem seed_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 12 b < NB) : Seed 12 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 3))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 152254159211) (s := 211799376747516) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1192 cover92
  · exact seed_of_checks (u := 1674795751321) (s := 2347443092284969) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover93

private theorem seed_13 {b : ℕ} (hb : 1 ≤ b)
    (h : size 13 b < NB) : Seed 13 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 13 3))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1065779114477) (s := 1482595637245728) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1193 cover94
  · exact seed_of_checks (u := 11723570259247) (s := 16432101646140152) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover95

private theorem seed_14 {b : ℕ} (hb : 1 ≤ b)
    (h : size 14 b < NB) : Seed 14 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 14 2))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 7460453801339) (s := 10378169460733212) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover96

private theorem seed_all {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a = 1 → b = 1)
    (h : size a b < NB) : Seed a b := by
  have hmax : a ≤ 14 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 15 1))
      (lt_of_le_of_lt (size_mono hbig hb) h)
  interval_cases a
  · rw [hab rfl]
    exact seed_1
  · exact seed_2 hb h
  · exact seed_3 hb h
  · exact seed_4 hb h
  · exact seed_5 hb h
  · exact seed_6 hb h
  · exact seed_7 hb h
  · exact seed_8 hb h
  · exact seed_9 hb h
  · exact seed_10 hb h
  · exact seed_11 hb h
  · exact seed_12 hb h
  · exact seed_13 hb h
  · exact seed_14 hb h

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 729 * (7 ^ a * 11 ^ b) := by
  rw [show 729 * (7 ^ a * 11 ^ b) = 3 ^ 6 * 7 ^ a * 11 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1

private lemma sigmaBase (a b : ℕ) :
    ∑ d ∈ (729 * (7 ^ a * 11 ^ b)).divisors, d =
      sigmaPE 3 6 * sigmaPE 7 a * sigmaPE 11 b := by
  have hn : ¬ 11 ∣ 3 ^ 6 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 11).dvd_mul.mp hd with h | h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  have h7 : ¬ 7 ∣ 3 ^ 6 := not_dvd_pow (by decide) (by decide) (by decide)
  rw [show 729 * (7 ^ a * 11 ^ b) = 3 ^ 6 * 7 ^ a * 11 ^ b by ring,
    sig_mul_pow (by decide) hn, sig_mul_pow (by decide) h7,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a = 1 → b = 1)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 77 ≤ 7 ^ a * 11 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 11) (by decide) hb)
  have h56133 := base_dvd ha hb
  have hcov : Cov (729 * (7 ^ a * 11 ^ b)) := by
    obtain ⟨j,rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    rw [show 729 * (7 ^ (j+1) * 11 ^ b) = 729 * 11 ^ b * 7 ^ (j+1) by ring]
    exact cov7 hb j
  have small : 729 * (7 ^ a * 11 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 729 * (7 ^ a * 11 ^ b) * 17 ^ 4 =
      729 * (7 ^ a * 11 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all ha hb hab small
  exact core_gen hu0 (sigmaBase a b) hcov h56133 (fun q hq h => nd_zero hq h) hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef


end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by

  intro _ _ upper _ _ xs ys ⟨hxs, hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  by_cases hhi : a = 1 ∧ 2 ≤ b
  · exact upper [(p3', e3), (p7', a), (p11', b)] ys
      ⟨.cons h3 (.cons ⟨h7.1, h7.2.1, h7.2.2.1, fun _ => hhi.1.symm⟩
        (.cons ⟨h11.1, h11.2.1, hhi.2, fun h => by contradiction⟩ .nil)), hys, hlen⟩ hsorted
  rcases h3 with ⟨_, rfl, _, hh⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h11 with ⟨_, rfl, hb, _⟩
  change 1 ≤ b at hb
  have hab : a = 1 → b = 1 := by omega
  have he : e3 = 6 := (hh rfl).symm
  subst e3
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hfirst : 17 ≤ q1 := by
    by_contra! ht
    change 15 ≤ q1 at h17
    interval_cases q1 <;> revert hq1 <;> decide
  have hn_eq : n = 729 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact Eleven.core ha hb hab hq1 hq2 hq3 hq4 hfirst h12 h23 h34 he1 he2 he3 he4 hn hW hdef

