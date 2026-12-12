import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Credit: @Ethant35
-- Author: Ethan
/-!
The only new prime when passing from cutoff 43 to cutoff 39 is 41.

For n in this branch write D = σ(n) - 2n. A subset of proper divisors
summing to D has a complement summing to n. Proper divisors of 3^8*5^2
cover [23,141023] and every positive integer below 23 except 2,7,11,22.
To propagate coverage, use unscaled divisors for a residue and a disjoint
scaled copy for the quotient. Grouping extra powers of 5 into powers of
125 leaves at most two unused factors of 5. The available interval still
covers D because n divided by its last prime is deficient.

For the four gaps, fix a prefix A and let S = σ(A). The remaining factor m
satisfies S ∣ 2Am + D. A short progression test using the next prime and
its divisor sum rules out all four values. All numerical tests use the kernel.

For background see Fang, https://arxiv.org/abs/2207.12906. The interval
implementation is credited at its source below.
-/

namespace GapTest

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geom p k + p^(k+1)

def residue (a s d : ℕ) : ℕ :=
  let g := Nat.gcd a s
  ((-(↑(d/g):ℤ) * Nat.gcdA a s) % (↑(s/g):ℤ)).toNat

def nextOK (p a s d m : ℕ) : Bool :=
  decide ((p+2)^4 ≤ m) && decide (a*m < 10^21) &&
    (decide (545^4 ≤ m) || (List.range 545).any (fun q =>
      decide (m%q=0) && decide (p+2 ≤ q) && decide (q^4 ≤ m) &&
        (decide (m%(q*q)=0) || decide ((2*a*m+d)/s % (q+1)=0))))

def prog (p a s d : ℕ) : Bool :=
  let g := Nat.gcd (2*a) s
  let l := s/g
  let r := residue (2*a) s d
  decide (d%g=0) && (List.range (10^21/a/l+1)).any (fun t =>
    nextOK p a s d (r + l*t))

def testP (a s d p : ℕ) : Bool :=
  decide (43 ≤ p) && decide (Nat.Prime p) && decide (a*p^5 < 10^21) &&
  [1,2,3,4].any (fun e =>
    decide (a*p^(e+4) < 10^21) && prog p (a*p^e) (s*geom p e) d)

def test (b f d : ℕ) : Bool :=
  let a := 3^8*5^b*41^f
  let s := geom 3 8 * geom 5 b * geom 41 f
  decide (a * 43^5 < 10^21) && decide (d % (Nat.gcd (2*a) s) = 0) &&
    (decide (a * 330^5 < 10^21) || (List.range 330).any (testP a s d))

def anyGap (b f : ℕ) : Bool := [2,7,11,22].any (test b f)

def allGaps : Bool := [2,3,4,5,6,7,8,9,10].any
  (fun b => [1,2,3,4].any (fun f => anyGap b f))

end GapTest

/- Correctness of the short arithmetic sieve. -/
namespace GapTest

theorem gcd_condition {a s m d : ℕ} (h : s ∣ a*m+d) : Nat.gcd a s ∣ d :=
  (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a s) m)).mpr
    ((Nat.gcd_dvd_right a s).trans h)

theorem residue_correct {a s m d : ℕ} (hs : 0<s) (h : s ∣ a*m+d) :
    m % (s/Nat.gcd a s) = residue a s d := by
  let g := Nat.gcd a s
  have hg : 0<g := Nat.gcd_pos_of_pos_right a hs
  have hsg : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_right a s)
  have hdg : g*(d/g)=d := Nat.mul_div_cancel' (gcd_condition h)
  have he : (m:ℤ) ≡ -(↑(d/g):ℤ)*Nat.gcdA a s [ZMOD (↑(s/g):ℤ)] := by
    rw [Int.modEq_iff_dvd]
    apply (mul_dvd_mul_iff_left (show (g:ℤ) ≠ 0 by positivity)).mp
    rw [← Nat.cast_mul, hsg]
    obtain ⟨k,hk⟩ := h
    refine ⟨-(k:ℤ)*Nat.gcdA a s - m*Nat.gcdB a s,?_⟩
    have hi : (a:ℤ)*m+d=s*k := by exact_mod_cast hk
    have hd : (g:ℤ)*↑(d/g) = d := by exact_mod_cast hdg
    have he' : (g:ℤ) = a * Nat.gcdA a s + s * Nat.gcdB a s := Nat.gcd_eq_gcd_ab a s
    linear_combination -Nat.gcdA a s*hd - (m:ℤ)*he' - Nat.gcdA a s*hi
  have he' := congrArg Int.toNat he.eq
  rw [← Int.natCast_emod, Int.toNat_natCast] at he'
  exact he'

theorem prog_sound {p a s d m q : ℕ} (ha : 0<a) (hs : 0<s) (hm : a*m < 10^21)
    (hd : s ∣ 2*a*m+d) (hp : p+2 ≤ q) (hql : q^4 ≤ m)
    (hq : q ∣ m) (hqq : q*q ∣ m ∨ q+1 ∣ (2*a*m+d)/s) : prog p a s d = true := by
  let l := s/Nat.gcd (2*a) s
  have hm' : m ≤ 10^21/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; omega)
  have he : residue (2*a) s d + l*(m/l) = m := by
    rw [← residue_correct hs hd]
    exact Nat.mod_add_div _ _
  unfold prog
  dsimp only
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨Nat.dvd_iff_mod_eq_zero.mp (gcd_condition hd),List.any_eq_true.mpr
    ⟨m/l, List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hm')),?_⟩⟩
  change nextOK p a s d (residue (2*a) s d + l*(m/l)) = true
  rw [he]
  unfold nextOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, Bool.or_eq_true, ← Nat.dvd_iff_mod_eq_zero]
  refine ⟨⟨(Nat.pow_le_pow_left hp 4).trans hql,hm⟩,?_⟩
  by_cases hqb : q < 545
  · exact .inr ⟨q,hqb,⟨⟨hq,hp⟩,hql⟩,hqq⟩
  · exact .inl ((Nat.pow_le_pow_left (le_of_not_gt hqb) 4).trans hql)
end GapTest

/- The four small excesses cannot occur. -/
namespace GapTest
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem empty : allGaps = false := by decide +kernel
end GapTest

/- Reachable subset sums for the 26 proper divisors of 3^8*5^2. -/
namespace Block41

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c01cda631580d1c19772169b0ff0fb855df6f91/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1.lean (via LTS Wiki)
-- Interval lemmas by @adammcarter, following @bdolan02 (PRs 235310 and 235023).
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

def Represents (n t : ℕ) : Prop :=
  ∃ S ⊆ n.properDivisors, ∑ d ∈ S, d = t

def Covers (n c : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ c → Represents n t

def block : List ℕ :=
  [54675,32805,18225,10935,6561,6075,3645,2187,2025,1215,729,675,405,
    243,225,135,81,75,45,27,25,15,9,5,3,1]

set_option maxRecDepth 4000 in
private theorem base_intervals :
    ValidIvs (164025:ℕ).properDivisors
      [(0,1),(3,6),(8,10),(12,21),(23,141023)] := by
  have hsub : block.toFinset ⊆ (164025:ℕ).properDivisors := by
    have hd : block.all (fun x => decide (x ∣ 164025 ∧ x < 164025)) = true := by decide
    intro x hx
    exact Nat.mem_properDivisors.mpr (of_decide_eq_true
      (List.all_eq_true.mp hd _ (List.mem_toFinset.mp hx)))
  have hi := validIvs_subsetSumIvs block (by decide)
  have hlist : [(0,1),(3,6),(8,10),(12,21),(23,141023)] ⊆ subsetSumIvs block := by
    have hc : ([(0,1),(3,6),(8,10),(12,21),(23,141023)] : List (ℕ × ℕ)).all
      (fun iv => (subsetSumIvs block).contains iv) = true := by decide +kernel
    exact fun iv hiv => List.contains_iff_mem.mp (List.all_eq_true.mp hc iv hiv)
  intro iv hiv t hlo hhi
  obtain ⟨S,hS,hs⟩ := hi iv (hlist hiv) t hlo hhi
  exact ⟨S,hS.trans hsub,hs⟩

theorem base_cover : Covers 164025 141023 :=
  fun t ht hl => base_intervals (23,141023) (by decide) t ht hl

theorem small {t : ℕ} (ht : t<23) (hne : t ∉ ([2,7,11,22] : List ℕ)) :
    Represents 164025 t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hne
  by_cases h1 : t ≤ 1
  · exact base_intervals (0,1) (by decide) t (Nat.zero_le _) h1
  by_cases h6 : t ≤ 6
  · exact base_intervals (3,6) (by decide) t (by change 3 ≤ t; omega) h6
  by_cases h10 : t ≤ 10
  · exact base_intervals (8,10) (by decide) t (by change 8 ≤ t; omega) h10
  exact base_intervals (12,21) (by decide) t (by change 12 ≤ t; omega) (by change t ≤ 21; omega)

end Block41

/- A block of subset sums stays dense under multiplication by prime powers.
The same argument handles powers of 125 from the free exponent at 5. -/
namespace Block41

theorem lift {a b t : ℕ} (hab : a ∣ b) (hb : 0 < b) (h : Represents a t) :
    Represents b t := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,?_,hs⟩
  intro u hu
  obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hS hu)
  exact Nat.mem_properDivisors.mpr ⟨hd.trans hab,hl.trans_le (Nat.le_of_dvd hb hab)⟩

theorem add_blocks {A B u v q : ℕ} (ha : Represents A u) (hb : Represents B v)
    (hab : A ∣ B) (hB : 0 < B) (hq : 0 < q) (hne : ¬ q ∣ A) :
    Represents (q*B) (u+q*v) := by
  obtain ⟨U,hU,rfl⟩ := ha
  obtain ⟨V,hV,rfl⟩ := hb
  have hdis : Disjoint U (V.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx'
    exact hne ((dvd_mul_right _ _).trans (Nat.mem_properDivisors.mp (hU hx)).1)
  refine ⟨U ∪ V.image (q * ·),?_,?_⟩
  · intro x hx
    rw [Nat.mem_properDivisors]
    rcases Finset.mem_union.mp hx with hh | hh
    · obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hU hh)
      have hab' := hab.trans (dvd_mul_left B q)
      exact ⟨hd.trans hab',hl.trans_le (Nat.le_of_dvd (by positivity) hab')⟩
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hV hy)
      exact ⟨Nat.mul_dvd_mul_left _ hd,Nat.mul_lt_mul_of_pos_left hl hq⟩
  · rw [Finset.sum_union hdis, Finset.sum_image, Finset.mul_sum]
    exact fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hq hh

theorem grow {A C q : ℕ} (hA : 0 < A) (hc : Covers A C) (hq : 0<q)
    (hnd : ¬ q ∣ A) (hwidth : 23 + 23*q ≤ C) (e : ℕ) :
    Covers (A*q^e) (C*q^e) := by
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ, show A*(q^e*q)=q*(A*q^e) by ring, show C*(q^e*q)=q*(C*q^e) by ring]
    intro t ht ht'
    by_cases h : t ≤ C
    · exact lift ((dvd_mul_right A (q^e)).trans (dvd_mul_left _ _)) (by positivity) (hc _ ht h)
    have hv : 23 ≤ (t-23)/q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hv' : (t-23)/q ≤ C*q^e := by
      have hd := Nat.div_le_div_right (c := q) (show t-23 ≤ q*(C*q^e) by omega)
      rwa [Nat.mul_div_cancel_left _ hq] at hd
    have hu : 23+(t-23)%q ≤ C := by have := Nat.mod_lt (t-23) hq; omega
    have he : t = (23+(t-23)%q) + q*((t-23)/q) := by
      have := Nat.mod_add_div (t-23) q
      omega
    exact he.symm ▸ add_blocks (hc _ (by omega) hu) (ih _ hv hv')
      (dvd_mul_right A _) (by positivity) hq hnd

/-- The fraction retained after discarding up to two factors of 5
is still larger than the entire possible primitive excess. -/
theorem base_fives {b : ℕ} (hb : 2 ≤ b) :
    ∃ B C : ℕ, 0<B ∧ B ∣ 3^8*5^b ∧ 141023 ≤ C ∧ 2*(3^8*5^b) ≤ 59*C ∧ Covers B C := by
  let k := (b-2)/3
  have hb1 : 2+3*k ≤ b := by unfold k; omega
  have hb2 : b ≤ (2+3*k)+2 := by unfold k; omega
  have he : 3^8 * 5^(2+3*k) = 164025 * 125^k := by
    rw [pow_add, pow_mul, ← mul_assoc]; rfl
  have hc := grow (A:=164025) (C:=141023) (q:=125) (by decide) base_cover
    (by decide) (by decide) (by decide) k
  refine ⟨_,_,by positivity,?_,Nat.le_mul_of_pos_right _ (by positivity),?_,hc⟩
  · rw [← he]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hb1)
  · have hle := Nat.mul_le_mul_left (3^8) (Nat.pow_le_pow_right (by decide : 0<5) hb2)
    rw [pow_add _ (2+3*k), ← mul_assoc, he] at hle
    omega
end Block41

/- Divisor sums and transfer from a proper divisor. -/
namespace Block41
open GapTest

def sig (n : ℕ) := ∑ d ∈ n.divisors, d

theorem sig_split (n : ℕ) : sig n = ∑ d ∈ n.properDivisors, d + n := by
  exact Nat.sum_divisors_eq_sum_properDivisors_add_self

theorem geom_sum (p e : ℕ) : geom p e = ∑ i ∈ Finset.range (e+1), p^i := by
  induction e with
  | zero => simp [geom]
  | succ k ih => rw [geom,Finset.sum_range_succ,ih]

theorem geom_next (p e : ℕ) : geom p (e+1)=1+p*geom p e := by
  induction e with
  | zero => simp [geom]
  | succ k ih =>
    calc
      _ = geom p (k+1)+p^(k+2) := rfl
      _ = 1+p*(geom p k+p^(k+1)) := by rw [ih,pow_succ p (k+1)]; ring
      _ = _ := rfl

theorem geom_pos (p e : ℕ) : 0 < geom p e := by
  cases e with
  | zero => exact Nat.zero_lt_one
  | succ k => rw [geom_next]; omega

theorem sig_prime {p : ℕ} (hp : p.Prime) (k : ℕ) : sig (p^k) = geom p k := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hp,geom_sum]

theorem sig_mul {a b : ℕ} (h : a.Coprime b) : sig (a*b) = sig a * sig b := by
  have he : ArithmeticFunction.sigma 1 (a*b) =
      ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [sig,ArithmeticFunction.sigma_apply] using he

theorem sig_step {a p : ℕ} (hp : p.Prime) (h : ¬p ∣ a) (e : ℕ) :
    sig (a*p^e)=sig a * geom p e := by
  rw [sig_mul ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right e),sig_prime hp]

theorem ndpow {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    ¬p ∣ q^e := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

theorem ndmul {p x y : ℕ} (hp : p.Prime) (hx : ¬p ∣ x) (hy : ¬p ∣ y) : ¬p ∣ x*y :=
  fun h => (hp.dvd_mul.mp h).elim hx hy

/-- Dividing by the largest prime gives a deficient proper divisor, so the
excess over twice n is less than 2n divided by that prime. -/
theorem excess_small {a r e : ℕ} (ha : 0<a) (hr : r.Prime) (hn : ¬r ∣ a)
    (he : 0<e) (hd : ∀ d ∈ (a*r^e).properDivisors, d.Deficient) :
    r * (sig (a*r^e) - 2*(a*r^e)) ≤ 2*(a*r^e) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hr0 := hr.pos
  have hb : 0<a*r^k := by positivity
  have hfac : a*r^(k+1) = (a*r^k)*r := by rw [pow_succ,mul_assoc]
  have hmem : a*r^k ∈ (a*r^(k+1)).properDivisors := by
    rw [Nat.mem_properDivisors,hfac]
    exact ⟨dvd_mul_right _ _,by nlinarith [hr.one_lt]⟩
  have hbdef := hd _ hmem
  unfold Nat.Deficient at hbdef
  have hb' : sig (a*r^k) < 2*(a*r^k) := by rw [sig_split]; omega
  have hs : sig a ≤ sig (a*r^k) := by
    rw [sig_step hr hn]; exact Nat.le_mul_of_pos_right _ (geom_pos _ _)
  have heq : sig (a*r^(k+1)) = sig a + r*sig (a*r^k) := by
    rw [sig_step hr hn,geom_next,sig_step hr hn]; ring
  have hlt := Nat.mul_lt_mul_of_pos_left hb' hr0
  have heq2 : r * (2*(a*r^k)) = 2*(a*r^(k+1)) := by rw [hfac]; ring
  rw [heq2] at hlt
  apply le_trans _ heq2.le
  apply Nat.mul_le_mul_left
  change sig (a*r^(k+1)) - 2*(a*r^(k+1)) ≤ 2*(a*r^k)
  omega

theorem complement {n t : ℕ} (hn : 0<n) (he : sig n=2*n+t)
    (h : Represents n t) : n.Pseudoperfect := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨hn,n.properDivisors \ S,Finset.sdiff_subset,?_⟩
  have := Finset.sum_sdiff (f := fun x : ℕ => x) hS
  rw [sig_split] at he
  omega

def Good (a : ℕ) : Prop :=
  ∃ B C : ℕ, 0<B ∧ B ∣ a ∧ 141023 ≤ C ∧ 2*a ≤ 59*C ∧ Covers B C

theorem Good.extend {a p e : ℕ} (h : Good a) (hp : 0<p) (hne : ¬p ∣ a)
    (hw : p ≤ 6000 ∨ (p ≤ 10^8 ∧ 10^11 ≤ a)) : Good (a*p^e) := by
  obtain ⟨B,C,hB,hba,hc,h2,hs⟩ := h
  have hwidth : 23+23*p ≤ C := by omega
  have hpB : ¬p ∣ B := fun he => hne (he.trans hba)
  refine ⟨B*p^e,C*p^e,by positivity,Nat.mul_dvd_mul_right hba _,
    hc.trans (Nat.le_mul_of_pos_right _ (by positivity)),?_,grow hB hs hp hpB hwidth e⟩
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ h2

theorem Good.gives {n t : ℕ} (h : Good n) (hn : 0 < n) (ht : 23 ≤ t)
    (hb : 59*t ≤ 2*n) : Represents n t := by
  obtain ⟨B,C,_,hbn,_,h2,hs⟩ := h
  exact lift hbn hn (hs t ht (by omega))
end Block41

/- Connecting a short arithmetic search to the excess of an actual product. -/
namespace Block41
open GapTest

theorem prefix_min {b f : ℕ} (hb : 2 ≤ b) (hf : 0 < f) :
    6725025 ≤ 3^8*5^b*41^f := by
  calc
    _ = 3^8 * 5^2 * 41 := by decide
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))
      (Nat.le_self_pow hf.ne' 41)

set_option maxHeartbeats 600000 in
theorem exclude_gap {b f p e q m d : ℕ} (hb : 2 ≤ b) (hf : 0<f) (hp : Nat.Prime p)
    (hp0 : 43 ≤ p) (he : 0<e) (hq0 : p+2 ≤ q) (hq4 : q^4 ≤ m) (hq : q ∣ m)
    (hqq : q*q ∣ m ∨ q+1 ∣ sig m)
    (hn : 3^8*5^b*41^f*p^e*m < 10^21)
    (hs : geom 3 8*geom 5 b*geom 41 f*geom p e*sig m=2*(3^8*5^b*41^f*p^e*m)+d)
    (hd : d ∈ ([2,7,11,22] : List ℕ)) : False := by
  let a := 3^8*5^b*41^f
  let s := geom 3 8*geom 5 b*geom 41 f
  have hA : 6725025 ≤ a := prefix_min hb hf
  have ha : 0<a := by omega
  have hs0 : 0<s := Nat.mul_pos (Nat.mul_pos (geom_pos _ _) (geom_pos _ _)) (geom_pos _ _)
  have hp4 : p^4 ≤ m := (Nat.pow_le_pow_left (by omega : p ≤ q) _).trans hq4
  have hn5 : a*p^5 < 10^21 := by
    calc
      a*p^5 = a*p*p^4 := by ring
      _ ≤ a*p^e*m := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow he.ne' p)) hp4
      _ < _ := hn
  have ha43 : a*43^5 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hp0 5)) hn5
  have hb' : b ≤ 10 := by
    by_contra! h
    have hh : 3^8*5^11*41*43^5 ≤ a*43^5 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
        (Nat.le_self_pow hf.ne' _))
    omega
  have hf' : f ≤ 4 := by
    by_contra! h
    have hh : 3^8*5^2*41^5*43^5 ≤ a*43^5 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))
        (Nat.pow_le_pow_right (by decide) h))
    omega
  have hne : a*p^(e+4) < 10^21 := by
    rw [pow_add,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hp4) hn
  have he' : e ≤ 4 := by
    by_contra! h
    have hh : 6725025*43^9 ≤ a*p^(e+4) := Nat.mul_le_mul hA
      ((Nat.pow_le_pow_left hp0 9).trans (Nat.pow_le_pow_right hp.pos (by omega)))
    omega
  have hs' : s*geom p e*sig m=2*(a*p^e)*m+d := by
    rw [mul_assoc 2]
    exact hs
  have hdiv : s*geom p e ∣ 2*(a*p^e)*m+d := ⟨sig m,hs'.symm⟩
  have hg : Nat.gcd (2*a) s ∣ d := by
    apply gcd_condition (m := p^e*m)
    rw [← mul_assoc, mul_assoc 2]
    exact (dvd_mul_right _ _).trans hdiv
  have htest : test b f d = true := by
    change (decide (a*43^5 < 10^21) && decide (d % Nat.gcd (2*a) s = 0) &&
      (decide (a*330^5 < 10^21) || (List.range 330).any (testP a s d))) = true
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨decide_eq_true ha43,decide_eq_true (Nat.dvd_iff_mod_eq_zero.mp hg)⟩,?_⟩
    by_cases hlt : p < 330
    · right
      apply List.any_eq_true.mpr
      refine ⟨p,List.mem_range.mpr hlt,?_⟩
      unfold testP
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨⟨⟨hp0,hp⟩,hn5⟩,List.any_eq_true.mpr ⟨e,?_,?_⟩⟩
      · simp; omega
      · rw [Bool.and_eq_true,decide_eq_true_eq]
        have hsp := Nat.mul_pos hs0 (geom_pos p e)
        refine ⟨hne,prog_sound (Nat.mul_pos ha (pow_pos hp.pos _)) hsp hn hdiv hq0 hq4 hq ?_⟩
        rw [← hs',Nat.mul_div_cancel_left _ hsp]
        exact hqq
    · exact .inl (decide_eq_true (lt_of_le_of_lt
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_not_gt hlt) _)) hn5))
  have hall : allGaps = true := by
    exact List.any_eq_true.mpr ⟨b,by simp; omega,List.any_eq_true.mpr
      ⟨f,by simp; omega,List.any_eq_true.mpr ⟨d,hd,htest⟩⟩⟩
  rw [GapTest.empty] at hall
  contradiction

end Block41

/- The size limit forces enough room to append each of the remaining primes. -/
namespace Block41

theorem tail_good {a p e q i r j s k t l : ℕ} (ha : 6725025 ≤ a)
    (hg : Good a) (hp : 43 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hs : r+2 ≤ s) (ht : s+2 ≤ t)
    (he : 0 < e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (np : ¬p ∣ a) (nq : ¬q ∣ a*p^e) (nr : ¬r ∣ a*p^e*q^i)
    (ns : ¬s ∣ a*p^e*q^i*r^j) (nt : ¬t ∣ a*p^e*q^i*r^j*s^k)
    (hn : a*p^e*q^i*r^j*s^k*t^l < 10^21) :
    Good (a*p^e*q^i*r^j*s^k*t^l) := by
  have h₁ := Nat.le_self_pow he.ne' p
  have h₂ := Nat.le_self_pow hi.ne' q
  have h₃ := Nat.le_self_pow hj.ne' r
  have h₄ := Nat.le_self_pow hk.ne' s
  have h₅ := Nat.le_self_pow hl.ne' t
  have hpq : 6725025*43*43 ≤ a*p^e*q^i :=
    Nat.mul_le_mul (Nat.mul_le_mul ha (by omega)) (by omega)
  have hr6 : r ≤ 6000 := by
    by_contra! h
    have heq : 6725025*43*43*6000*6000*6000 ≤ a*p^e*q^i*r^j*s^k*t^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpq (by omega)) (by omega)) (by omega)
    omega
  have hpqr : 6725025*43*43*43 ≤ a*p^e*q^i*r^j := Nat.mul_le_mul hpq (by omega)
  have hpqrs : 6725025*43*43*43*43 ≤ a*p^e*q^i*r^j*s^k := Nat.mul_le_mul hpqr (by omega)
  have ht8 : t ≤ 10^8 := by
    by_contra! h
    have heq : 6725025*43*43*43*43*10^8 ≤ a*p^e*q^i*r^j*s^k*t^l :=
      Nat.mul_le_mul hpqrs (by omega)
    omega
  have h₆ := hg.extend (e:=e) (by omega) np (.inl (by omega))
  have h₇ := h₆.extend (e:=i) (by omega) nq (.inl (by omega))
  have h₈ := h₇.extend (e:=j) (by omega) nr (.inl hr6)
  have h₉ := h₈.extend (e:=k) (by omega) ns (.inr ⟨by omega,by omega⟩)
  exact h₉.extend (by omega) nt (.inr ⟨ht8,by omega⟩)

theorem last_prime {r s t : ℕ} (hs : s.Prime) (ht : t.Prime)
    (hl : 47 ≤ r) (hrs : r+2 ≤ s) (hst : s+2 ≤ t) : 59 ≤ t := by
  by_contra! h
  have hs' : 53 ≤ s := by
    by_contra! h'
    have : 49 ≤ s := by omega
    interval_cases s <;> norm_num at hs
  have ht' : 55 ≤ t := by omega
  interval_cases t <;> norm_num at ht

theorem tail_sig {q i z : ℕ} (hq : q.Prime) (hi : 0 < i) (hn : ¬q ∣ z) :
    q ∣ q^i*z ∧ (q*q ∣ q^i*z ∨ q+1 ∣ sig (q^i*z)) := by
  refine ⟨dvd_mul_of_dvd_left (dvd_pow_self _ hi.ne') _,?_⟩
  by_cases hi1 : i=1
  · right
    rw [mul_comm, sig_step hq hn, hi1, geom_next, GapTest.geom, mul_one, add_comm 1]
    exact dvd_mul_left _ _
  · left
    rw [← sq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2 ≤ i)) _

theorem fourth_power {q i r j s k t l : ℕ} (hq : q ≤ r) (hr : r ≤ s) (hs : s ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    q^4 ≤ q^i*(r^j*(s^k*t^l)) := by
  have hq' := Nat.le_self_pow hi.ne' q
  have hr' := Nat.le_self_pow hj.ne' r
  have hs' := Nat.le_self_pow hk.ne' s
  have ht' := Nat.le_self_pow hl.ne' t
  rw [show q^4 = q*(q*(q*q)) by ring]
  exact Nat.mul_le_mul hq' (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
end Block41

/- The first new prime is 41. -/
namespace Block41
open GapTest

theorem base_avoid {p b : ℕ} (hp : p.Prime) (h : 5<p) : ¬p ∣ 3^8*5^b :=
  ndmul hp (ndpow hp (by decide) (by omega)) (ndpow hp (by decide) (by omega))

theorem prefix_avoid {p b f : ℕ} (hp : p.Prime) (h : 41<p) : ¬p ∣ 3^8*5^b*41^f :=
  ndmul hp (base_avoid hp (by omega)) (ndpow hp (by decide) (by omega))

theorem prefix_sig (b f : ℕ) :
    sig (3^8*5^b*41^f) = geom 3 8*geom 5 b*geom 41 f := by
  rw [sig_step (by decide : Nat.Prime 41) (base_avoid (by decide) (by decide)),
    sig_step (by decide : Nat.Prime 5) (ndpow (by decide) (by decide) (by decide)),
    sig_prime (by decide)]

theorem prefix_good {b : ℕ} (hb : 2 ≤ b) (f : ℕ) : Good (3^8*5^b*41^f) := by
  have h : Good (3^8*5^b) := base_fives hb
  exact h.extend (by decide) (base_avoid (by decide) (by decide)) (.inl (by decide))

set_option maxHeartbeats 800000 in
theorem core {b f p e q i r j s k t l : ℕ} (hb : 2 ≤ b) (hf : 0 < f)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hp0 : 43 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (ht0 : s+2 ≤ t)
    (he : 0 < e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hn : 3^8*5^b*41^f*p^e*q^i*r^j*s^k*t^l < 10^21)
    (hw : (3^8*5^b*41^f*p^e*q^i*r^j*s^k*t^l).Weird)
    (hd : ∀ d ∈ (3^8*5^b*41^f*p^e*q^i*r^j*s^k*t^l).properDivisors, d.Deficient) :
    False := by
  let a := 3^8*5^b*41^f
  let n := a*p^e*q^i*r^j*s^k*t^l
  let m := q^i*(r^j*(s^k*t^l))
  have heq : n = a*p^e*m := by unfold n m; simp only [mul_assoc]
  have hp' := hp.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have ht' := ht.pos
  have ha := prefix_min hb hf
  have ha0 : 0 < a := lt_of_lt_of_le (by decide : 0<6725025) ha
  have hn0 : 0 < n := by unfold n; positivity
  have hpn : ¬p ∣ a := prefix_avoid hp (by omega)
  have hqn : ¬q ∣ a*p^e :=
    ndmul hq (prefix_avoid hq (by omega)) (ndpow hq hp (by omega))
  have hrn : ¬r ∣ a*p^e*q^i :=
    ndmul hr (ndmul hr (prefix_avoid hr (by omega)) (ndpow hr hp (by omega)))
      (ndpow hr hq (by omega))
  have hsn : ¬s ∣ a*p^e*q^i*r^j :=
    ndmul hs (ndmul hs (ndmul hs (prefix_avoid hs (by omega)) (ndpow hs hp (by omega)))
      (ndpow hs hq (by omega))) (ndpow hs hr (by omega))
  have htn : ¬t ∣ a*p^e*q^i*r^j*s^k :=
    ndmul ht (ndmul ht (ndmul ht (ndmul ht (prefix_avoid ht (by omega))
      (ndpow ht hp (by omega))) (ndpow ht hq (by omega))) (ndpow ht hr (by omega)))
      (ndpow ht hs (by omega))
  let d := sig n - 2*n
  have hsum : sig n = 2*n+d := by
    have h : ∑ x ∈ n.properDivisors, x > n := hw.1
    unfold d
    rw [sig_split]; omega
  apply hw.2
  apply complement hn0 hsum
  by_cases hsmall : d < 23
  · have hdiv : 164025 ∣ n := by
      have hb' : 164025 ∣ 3^8*5^b := Nat.mul_dvd_mul_left (3^8) (pow_dvd_pow 5 hb)
      rw [heq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb' _) _) _
    apply lift hdiv hn0
    apply small hsmall
    intro hgap
    have hqm : ¬q ∣ r^j*(s^k*t^l) :=
      ndmul hq (ndpow hq hr (by omega))
        (ndmul hq (ndpow hq hs (by omega)) (ndpow hq ht (by omega)))
    obtain ⟨h₁,h₂⟩ := tail_sig hq hi hqm
    have h₃ : q^4 ≤ m := fourth_power (by omega : q ≤ r) (by omega : r ≤ s)
      (by omega : s ≤ t) hi hj hk hl
    have hcop : (a*p^e).Coprime m := by
      have hqA := hq.coprime_iff_not_dvd.mpr hqn
      have hrA := hr.coprime_iff_not_dvd.mpr
        (show ¬r ∣ a*p^e from fun h => hrn (dvd_mul_of_dvd_left h _))
      have hsA := hs.coprime_iff_not_dvd.mpr
        (show ¬s ∣ a*p^e from fun h => hsn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _))
      have htA := ht.coprime_iff_not_dvd.mpr
        (show ¬t ∣ a*p^e from fun h => htn (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _))
      exact (hqA.symm.pow_right i).mul_right ((hrA.symm.pow_right j).mul_right
        ((hsA.symm.pow_right k).mul_right (htA.symm.pow_right l)))
    have hsum' : geom 3 8*geom 5 b*geom 41 f*geom p e*sig m=2*(a*p^e*m)+d := by
      rw [← prefix_sig, ← sig_step hp hpn, ← sig_mul hcop, ← heq]
      exact hsum
    have hn' : a*p^e*m < 10^21 := by rw [← heq]; exact hn
    exact exclude_gap hb hf hp hp0 he hq0 h₃ h₁ h₂ hn' hsum' hgap
  · have hg : Good n := tail_good ha (prefix_good hb f) hp0 hq0 hr0 hs0 ht0
      he hi hj hk hl hpn hqn hrn hsn htn hn
    have ht59 := last_prime hs ht (by omega) hs0 ht0
    have hle : t*d ≤ 2*n := excess_small (by positivity) ht htn hl hd
    exact hg.gives hn0 (le_of_not_gt hsmall) ((Nat.mul_le_mul_right d ht59).trans hle)

end Block41

/- The cutoff of 39 differs from 43 only at the prime 41. -/
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro hcover xs ys hslots hall
  obtain ⟨hx,hy,hlen⟩ := hslots
  rcases ys with _ | ⟨⟨p₁,f⟩,ys⟩
  · simp at hlen
  rw [List.foldr_cons] at hy
  by_cases h43 : 43 ≤ p₁
  · exact hcover _ _ ⟨hx,⟨h43,hy.2⟩,hlen⟩ hall
  obtain ⟨h39,_,hprime,_,hf,hy⟩ := hy
  have hp₁ : p₁=41 := by
    interval_cases p₁ <;> first | rfl | norm_num at hprime
  subst p₁
  rcases xs with _ | ⟨⟨a,c⟩, _ | ⟨⟨b',b⟩, _ | ⟨w,ws⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨_,rfl,_,hc⟩,_,rfl,hb⟩ := hx
  subst c
  rcases ys with _ | ⟨⟨p,e⟩, _ | ⟨⟨q,i⟩, _ | ⟨⟨r,j⟩, _ | ⟨⟨s,k⟩, _ |
    ⟨⟨t,l⟩, _ | ⟨u,us⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons,List.foldr_nil] at hy
  obtain ⟨hp0,_,hp,_,he,hq0,_,hq,_,hi,hr0,_,hr,_,hj,hs0,_,hs,_,hk,ht0,_,ht,_,hl,_⟩ := hy
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  exact Block41.core hb hf hp hq hr hs ht hp0 hq0 hr0 hs0 ht0 he hi hj hk hl
