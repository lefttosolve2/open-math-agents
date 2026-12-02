import OMAStatements.S_oeis_a195307

/-!
# A certificate for the failure of the prime-parent conjecture

The proposed list of records is due to D. A. Corneth (OEIS A195307). The
finite conditional-record argument and the witness at 3983546286720 were
posted by @Air-crypto on the Left to Solve task board on 30 November 2026.
This formalization counts the gains at each possible prime multiplier by
grouping the oblongs adjacent to divisors of the parent. No assumption that
the witness is itself a record is needed.
-/

namespace FastDivisors

abbrev Factors := List (ℕ × ℕ)

def value : Factors → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ e * value fs

def divisors : Factors → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let rest := divisors fs
    (List.range (e+1)).flatMap fun i => rest.map (p ^ i * ·)

def PrimeBases (fs : Factors) : Prop := ∀ a ∈ fs, Nat.Prime a.1

/-- No coprimality or ordering assumption is needed for coverage. -/
theorem mem_divisors_iff {fs : Factors} (h : PrimeBases fs) (d : ℕ) :
    d ∈ divisors fs ↔ d ∣ value fs := by
  induction fs generalizing d with
  | nil => simp [divisors, value]
  | cons a fs ih =>
    rcases a with ⟨p, e⟩
    have hp : p.Prime := h (p, e) (by simp)
    have ht : PrimeBases fs := fun a ha => h a (by simp [ha])
    simp only [divisors, List.mem_flatMap, List.mem_range, List.mem_map, value, Nat.dvd_mul]
    constructor
    · rintro ⟨i, hi, v, hv, rfl⟩
      exact ⟨p^i, v, (Nat.dvd_prime_pow hp).2 ⟨i, by omega, rfl⟩, (ih ht v).1 hv, rfl⟩
    · rintro ⟨a, v, ha, hv, hprod⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 ha
      exact ⟨i, by omega, v, (ih ht v).2 hv, hprod⟩

def valid : Factors → Bool
  | [] => true
  | (p,_) :: fs => decide p.Prime && decide (¬ p ∣ value fs) && valid fs

theorem valid_step {p e : ℕ} {fs : Factors} (h : valid ((p,e)::fs) = true) :
    p.Prime ∧ ¬ p ∣ value fs ∧ valid fs = true := by
  simpa [valid, and_assoc] using h

theorem primeBases_of_valid {fs : Factors} (h : valid fs = true) : PrimeBases fs := by
  induction fs with
  | nil => simp [PrimeBases]
  | cons a fs ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨hp, _, ht⟩ := valid_step h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hp
    · exact ih ht a ha

theorem value_ne_zero {fs : Factors} (h : valid fs = true) : value fs ≠ 0 := by
  induction fs with
  | nil => decide
  | cons a fs ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨hp, _, ht⟩ := valid_step h
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (ih ht)

private theorem exponent {p i u : ℕ} (hp : p.Prime) (hu : u ≠ 0) (hpu : ¬p ∣ u) :
    (p^i*u).factorization p = i := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu, Finsupp.add_apply,
    Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hpu, add_zero]

theorem divisors_nodup {fs : Factors} (h : valid fs = true) : (divisors fs).Nodup := by
  induction fs with
  | nil => simp [divisors]
  | cons a fs ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨hp, hsep, ht⟩ := valid_step h
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (ih ht).map (fun _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) h)
    · apply (List.nodup_range (n := e+1)).imp
      intro i j hij
      change List.Disjoint ((divisors fs).map (p^i * ·)) ((divisors fs).map (p^j * ·))
      apply List.disjoint_left.mpr
      intro x hx hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv, he⟩ := List.mem_map.mp hy
      have hd (q : ℕ) (hq : q ∈ divisors fs) : q ∣ value fs :=
        (mem_divisors_iff (primeBases_of_valid ht) q).1 hq
      have exp (k q : ℕ) (hq : q ∈ divisors fs) : (p^k*q).factorization p = k :=
        exponent hp (fun h => value_ne_zero ht (by simpa [h] using hd q hq))
          (fun h => hsep (h.trans (hd q hq)))
      exact hij ((exp i u hu).symm.trans ((congrArg (fun x : ℕ => x.factorization p) he.symm).trans (exp j v hv)))

/-- Count by examining the divisors of the supplied integer, not its full interval. -/
def countOblong (fs : Factors) : ℕ :=
  (divisors fs).countP fun k => value fs % (k * (k+1)) == 0

theorem oblongCount_eq {fs : Factors} {m : ℕ} (h : valid fs = true) (hm : value fs = m) :
    ((Finset.Icc 1 m).filter fun k => k*(k+1) ∣ m).card = countOblong fs := by
  subst m
  have hm := value_ne_zero h
  have heq : (Finset.Icc 1 (value fs)).filter (fun k => k*(k+1) ∣ value fs) =
      ((divisors fs).filter fun k => value fs % (k * (k+1)) == 0).toFinset := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter,
      beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, mem_divisors_iff (primeBases_of_valid h)]
    constructor
    · rintro ⟨_, hk⟩
      exact ⟨(Nat.dvd_mul_right k (k+1)).trans hk, hk⟩
    · rintro ⟨hd, hk⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd⟩, hk⟩
  rw [heq, List.toFinset_card_of_nodup ((divisors_nodup h).filter _)]
  exact List.countP_eq_length_filter.symm

end FastDivisors

namespace OblongRecordStep

open OMA.S_oeis_a195307

/-- Multiplication by `p` must supply exactly this missing factor of `z`. -/
theorem missing_dvd_iff {z m u : ℕ} (hm : 0 < m) :
    z ∣ m * u ↔ z / z.gcd m ∣ u := by
  let g := z.gcd m
  have hg : 0 < g := Nat.gcd_pos_of_pos_right z hm
  have hz : z / g * g = z := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hmg : m / g * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : Nat.Coprime (z / g) (m / g) := Nat.coprime_div_gcd_div_gcd hg
  change z ∣ m*u ↔ z/g ∣ u
  calc
    z ∣ m*u ↔ (z/g)*g ∣ ((m/g)*u)*g := by
      rw [hz,show ((m/g)*u)*g = (m/g*g)*u by ac_rfl,hmg]
    _ ↔ z/g ∣ (m/g)*u := Nat.mul_dvd_mul_iff_right hg
    _ ↔ z/g ∣ u := hc.dvd_mul_left

/-- A prime child can acquire an oblong only adjacent to an old divisor.
The missing factor of that oblong equals the child prime. -/
theorem gained_oblong {m p q : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hz : q*(q+1) ∣ m*p) (hold : ¬ q*(q+1) ∣ m) :
    (q ∣ m ∨ q+1 ∣ m) ∧ q*(q+1) / (q*(q+1)).gcd m = p := by
  let z := q*(q+1)
  have hq : q ∣ m*p := (dvd_mul_right q (q+1)).trans hz
  have hn : q+1 ∣ m*p := (dvd_mul_left (q+1) q).trans hz
  refine ⟨?_, ?_⟩
  · by_cases h : p ∣ q
    · have hn' : ¬ p ∣ q+1 := fun hd =>
        (Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hd) (by simp)
      exact Or.inr ((hp.coprime_iff_not_dvd.mpr hn').symm.dvd_of_dvd_mul_right hn)
    · exact Or.inl ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hq)
  · have hdiv : z/z.gcd m ∣ p := (missing_dvd_iff hm).mp hz
    refine (Nat.dvd_prime hp).mp hdiv |>.resolve_left ?_
    intro he
    apply hold
    have : z ∣ m*1 := (missing_dvd_iff hm).mpr (by rw [he])
    simpa [z] using this

/-- Every strict increase supplies one of the old-divisor candidates. -/
theorem rise_prime {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hr : oblongCount m < oblongCount (m*p)) :
    ∃ q, 0 < q ∧ (q ∣ m ∨ q+1 ∣ m) ∧ q*(q+1) / (q*(q+1)).gcd m = p := by
  obtain ⟨q, hnew, hnold⟩ := Finset.exists_mem_notMem_of_card_lt_card hr
  obtain ⟨hrange,hz⟩ := Finset.mem_filter.mp hnew
  have hq : 0 < q := (Finset.mem_Icc.mp hrange).1
  have hold : ¬ q*(q+1) ∣ m := by
    intro hd
    have hqm : q ≤ m := Nat.le_of_dvd hm ((dvd_mul_right q (q+1)).trans hd)
    exact hnold (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq,hqm⟩,hd⟩)
  exact ⟨q,hq,gained_oblong hm hp hz hold⟩

/-- With every `d ∣ m` it suffices to test the two neighboring oblongs:
`d(d+1)` and `(d-1)d`. No enumeration of primes up to `m+1` is needed. -/
theorem record_prime_candidates {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hr : IsRecord (m*p)) :
    ∃ d ∈ m.divisors,
      (d*(d+1) / (d*(d+1)).gcd m = p) ∨
      ((d-1)*d / ((d-1)*d).gcd m = p) := by
  have hlt : m < m*p := by nlinarith [Nat.mul_le_mul_left m hp.two_le]
  obtain ⟨q,hq,hd,hw⟩ := rise_prime hm hp (hr.2 m hm hlt)
  rcases hd with h | h
  · exact ⟨q,Nat.mem_divisors.mpr ⟨h,hm.ne'⟩,Or.inl hw⟩
  · exact ⟨q+1,Nat.mem_divisors.mpr ⟨h,hm.ne'⟩,Or.inr (by simpa using hw)⟩

end OblongRecordStep

namespace OblongRecordStep
open OMA.S_oeis_a195307

/-- Candidate indices of the oblongs adjacent to one of the supplied divisors. -/
def neighbors (ds : Finset ℕ) : Finset ℕ := ds ∪ ds.image (fun d => d - 1)

/-- An exact update, using only the parent's divisors; the finite union removes
duplicate indices and `0` automatically fails the prime test. -/
theorem prime_gain_count {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    oblongCount (m * p) = oblongCount m +
      ((neighbors m.divisors).filter fun q =>
        q*(q+1) / (q*(q+1)).gcd m = p).card := by
  let I (n : ℕ) := (Finset.Icc 1 n).filter fun q => q*(q+1) ∣ n
  have hmpos : 0 < m*p := Nat.mul_pos hm hp.pos
  have memI (q n : ℕ) (hn : 0 < n) : q ∈ I n ↔ 0 < q ∧ q*(q+1) ∣ n := by
    constructor
    · rintro h
      exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
    · rintro ⟨hq,hd⟩
      have hqn := Nat.le_of_dvd hn ((dvd_mul_right q (q+1)).trans hd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq,hqn⟩,hd⟩
  have sub : I m ⊆ I (m*p) := by
    intro q hq
    obtain ⟨hq,hd⟩ := (memI q m hm).mp hq
    exact (memI _ _ hmpos).mpr ⟨hq,hd.trans (dvd_mul_right m p)⟩
  have gain : I (m*p) \ I m = (neighbors m.divisors).filter fun q =>
      q*(q+1) / (q*(q+1)).gcd m = p := by
    ext q
    rw [Finset.mem_sdiff, memI q _ hmpos, memI q _ hm,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq,hz⟩,ho⟩
      obtain ⟨h,hw⟩ := gained_oblong hm hp hz (fun h => ho ⟨hq,h⟩)
      refine ⟨?_,hw⟩
      rcases h with h|h
      · exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨h,hm.ne'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨q+1,Nat.mem_divisors.mpr ⟨h,hm.ne'⟩,by omega⟩)
    · rintro ⟨_,hw⟩
      have hz := (missing_dvd_iff (z:=q*(q+1)) (u:=p) hm).mpr (by rw [hw])
      have hq : 0 < q := by
        by_contra! h
        have : q = 0 := by omega
        simp [this,hp.ne_zero.symm] at hw
      refine ⟨⟨hq,hz⟩,?_⟩
      rintro ⟨_,hd⟩
      have hone := (missing_dvd_iff (z:=q*(q+1)) (u:=1) hm).mp (by simpa using hd)
      rw [hw] at hone
      exact hp.not_dvd_one hone
  change (I (m*p)).card = (I m).card + _
  rw [← gain, Nat.add_comm]
  exact (Finset.card_sdiff_add_card_eq_card sub).symm

end OblongRecordStep

namespace OblongRecordStep
open OMA.S_oeis_a195307

/-- Unsorted list of candidate prime factors, including repetitions and units. -/
def gains (m : ℕ) (ds : List ℕ) : List ℕ :=
  ds.flatMap fun d =>
    [d*(d+1) / (d*(d+1)).gcd m, (d-1)*d / ((d-1)*d).gcd m]

/-- Compute the parent's exact score from a duplicate-free divisor certificate. -/
theorem oblongCount_eq_filter_length {m : ℕ} (hm : 0 < m) (ds : List ℕ)
    (hds : ∀ d, d ∣ m ↔ d ∈ ds) (hnd : ds.Nodup) :
    oblongCount m = (ds.filter (fun d => decide (d*(d+1) ∣ m))).length := by
  have he : (Finset.Icc 1 m).filter (fun d => d*(d+1) ∣ m) =
      (ds.filter (fun d => decide (d*(d+1) ∣ m))).toFinset := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_,hz⟩
      exact ⟨(hds d).mp ((dvd_mul_right d (d+1)).trans hz),hz⟩
    · rintro ⟨hd,hz⟩
      have hdm := (hds d).mpr hd
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdm hm,Nat.le_of_dvd hm hdm⟩,hz⟩
  unfold oblongCount
  rw [he, List.toFinset_card_of_nodup (hnd.filter _)]

/-- Upper bound using the list exactly as passed. There is no need to remove
repetitions, filter values of at most one, or factor primality candidates. -/
theorem oblongCount_mul_le_gains {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (ds : List ℕ) (hds : ∀ d, d ∣ m ↔ d ∈ ds) :
    oblongCount (m*p) ≤ oblongCount m + (gains m ds).count p := by
  let R (q : ℕ) := q*(q+1) / (q*(q+1)).gcd m
  let qs (l : List ℕ) := l.flatMap (fun d => [d,d-1])
  have hfin : (neighbors m.divisors).filter (fun q => R q = p) =
      ((qs ds).filter (fun q => decide (R q = p))).toFinset := by
    ext q
    simp only [neighbors, Finset.mem_filter, Finset.mem_union, Nat.mem_divisors,
      ne_eq, hm.ne', not_false_eq_true, and_true, Finset.mem_image,
      List.mem_toFinset, List.mem_filter, decide_eq_true_eq, qs, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨(hd | ⟨d,hd,he⟩),hr⟩
      · exact ⟨⟨q,(hds q).mp hd,Or.inl rfl⟩,hr⟩
      · exact ⟨⟨d,(hds d).mp hd,Or.inr he.symm⟩,hr⟩
    · rintro ⟨⟨d,hd,(rfl|eq)⟩,hr⟩
      · exact ⟨Or.inl ((hds q).mpr hd),hr⟩
      · exact ⟨Or.inr ⟨d,(hds d).mpr hd,eq.symm⟩,hr⟩
  have count (l : List ℕ) :
      ((qs l).filter (fun q => decide (R q = p))).length = (gains m l).count p := by
    induction l with
    | nil => rfl
    | cons d ds ih =>
      have hd : (d-1)*((d-1)+1) = (d-1)*d := by cases d <;> simp
      change (([d,d-1] ++ qs ds).filter _).length =
        ([R d,(d-1)*d / ((d-1)*d).gcd m] ++ gains m ds).count p
      rw [List.filter_append, List.length_append, List.count_append, ih]
      congr 1
      have hR : R (d-1) = (d-1)*d / ((d-1)*d).gcd m := by unfold R; rw [hd]
      rw [← hR]
      by_cases h₁ : R d = p <;> by_cases h₂ : R (d-1) = p <;>
        simp [List.count_cons,h₁,h₂]
  rw [prime_gain_count hm hp]
  apply Nat.add_le_add_left
  change ((neighbors m.divisors).filter (fun q => R q = p)).card ≤ _
  rw [hfin, ← count ds]
  exact List.toFinset_card_le _

end OblongRecordStep

namespace OMA.A195307Certificate
open OMA.S_oeis_a195307 OblongRecordStep

/-- `x` is listed, or an earlier positive row has a score at least `s`. -/
def pass (table : List (ℕ × ℕ)) (x s : ℕ) : Bool :=
  table.any (fun e => decide (e.1 = x ∨ (0 < e.1 ∧ e.1 < x ∧ s ≤ e.2)))

def keys (table : List (ℕ × ℕ)) : Finset ℕ := (table.map Prod.fst).toFinset

/-- For one parent row, the finite list test excludes all unlisted record children. -/
theorem row_sound (table : List (ℕ × ℕ)) (m s M : ℕ) (ds : List ℕ)
    (hm : 0 < m) (hds : ∀ d, d ∣ m ↔ d ∈ ds)
    (hscore : oblongCount m = s)
    (htable : ∀ e ∈ table, e.2 = oblongCount e.1)
    (hpass : let raw := gains m ds
             let sub := raw.filter (fun p => decide (1 < p ∧ m*p ≤ M))
             ∀ p ∈ sub, pass table (m*p) (s + sub.count p) = true) :
    ∀ p : ℕ, p.Prime → m*p ≤ M → IsRecord (m*p) → m*p ∈ keys table := by
  intro p hp hM hrec
  let raw := gains m ds
  let keep := fun p : ℕ => decide (1 < p ∧ m*p ≤ M)
  let sub := raw.filter keep
  have hkeep : keep p = true := decide_eq_true (And.intro hp.one_lt hM)
  have hlt : m < m*p := by nlinarith [Nat.mul_le_mul_left m hp.two_le]
  have hstrict := hrec.2 m hm hlt
  have hupper := oblongCount_mul_le_gains hm hp ds hds
  have hcount : 0 < raw.count p := by change 0 < (gains m ds).count p; omega
  have hin : p ∈ sub := List.mem_filter.mpr ⟨List.count_pos_iff.mp hcount, hkeep⟩
  have hsame : sub.count p = raw.count p := List.count_filter hkeep
  have htest : pass table (m*p) (s + sub.count p) = true := hpass p hin
  obtain ⟨e,he,h⟩ := List.any_eq_true.mp htest
  rcases of_decide_eq_true h with eq | ⟨hpos,hprior,hwinner⟩
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,eq⟩)
  · have hearlier := hrec.2 e.1 hpos hprior
    rw [htable e he, hsame, ← hscore] at hwinner
    change oblongCount m + (gains m ds).count p ≤ oblongCount e.1 at hwinner
    omega

end OMA.A195307Certificate

open OMA.S_oeis_a195307

namespace OMA.A195307Certificate

/-- Under the prime-parent conjecture, a list closed under record prime children
contains every record up to the specified bound. -/
theorem records_mem_of_prime_parent
    (R : Finset ℕ) (M : ℕ) (seed : 1 ∈ R)
    (closed : ∀ m ∈ R, ∀ p : ℕ, p.Prime → m * p ≤ M →
      IsRecord (m * p) → m * p ∈ R)
    (parent : ∀ k : ℕ, 1 < k → IsRecord k →
      ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ IsRecord (k / p))
    (n : ℕ) (hn : n ≤ M) (hrec : IsRecord n) : n ∈ R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · simpa [hn1] using seed
    have npos : 1 ≤ n := hrec.1
    obtain ⟨p, prime, divides, parentRec⟩ := parent n (by omega) hrec
    have lt : n / p < n := Nat.div_lt_self (by omega) prime.one_lt
    have hm := ih (n / p) lt (by omega) parentRec
    have heq := Nat.div_mul_cancel divides
    rw [← heq] at hn hrec ⊢
    exact closed _ hm p prime hn hrec

/-- The first positive integer attaining the score at the bound is a record.
Hence a finite list of strictly lower-scoring candidates that is closed under
record prime children disproves the prime-parent conjecture. -/
theorem record_induction_refutes
    (R : Finset ℕ) (M : ℕ) (hM : 1 ≤ M) (seed : 1 ∈ R)
    (closed : ∀ m ∈ R, ∀ p : ℕ, p.Prime → m * p ≤ M →
      IsRecord (m * p) → m * p ∈ R)
    (scores : ∀ r ∈ R, oblongCount r < oblongCount M) :
    ¬ (∀ k : ℕ, 1 < k → IsRecord k →
      ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ IsRecord (k / p)) := by
  classical
  intro parent
  have existsIdx : ∃ n : ℕ, 1 ≤ n ∧ oblongCount M ≤ oblongCount n :=
    ⟨M, hM, le_rfl⟩
  let n := Nat.find existsIdx
  have spec : 1 ≤ n ∧ oblongCount M ≤ oblongCount n := Nat.find_spec existsIdx
  have hn : n ≤ M := Nat.find_min' existsIdx ⟨hM, le_rfl⟩
  have hrec : IsRecord n := by
    refine ⟨spec.1, fun m hm hmn => ?_⟩
    have hsmall : oblongCount m < oblongCount M := by
      by_contra! h
      exact (Nat.find_min existsIdx hmn) ⟨hm, h⟩
    exact hsmall.trans_le spec.2
  exact (scores n (records_mem_of_prime_parent R M seed closed parent n hn hrec)).not_ge spec.2

end OMA.A195307Certificate

namespace OMA.A195307Certificate

/-- Checking a multiplicity property separately on two complementary key buckets
checks it on their union, since all occurrences of a key enter the same bucket. -/
theorem counts_on_split (ok : ℕ → ℕ → Bool) (xs : List ℕ) (side : ℕ → Bool)
    (left : ∀ p ∈ xs.filter side, ok p ((xs.filter side).count p) = true)
    (right : ∀ p ∈ xs.filter (fun v => !(side v)),
      ok p ((xs.filter (fun v => !(side v))).count p) = true)
    {p : ℕ} (hp : p ∈ xs) : ok p (xs.count p) = true := by
  cases h : side p with
  | true =>
    have result := left p (List.mem_filter.mpr ⟨hp, h⟩)
    simpa only [List.count_filter h] using result
  | false =>
    have h' : (fun v => !(side v)) p = true := by simp [h]
    have result := right p (List.mem_filter.mpr ⟨hp, h'⟩)
    have hc : ((xs.filter (fun v => !(side v))).count p) = xs.count p :=
      List.count_filter (p := fun v => !(side v)) (a := p) (l := xs) h'
    exact hc ▸ result

private def allKey (x : ℕ) (xs : List ℕ) : Bool := xs.all (· == x)

private theorem in_one_run (ok : ℕ → ℕ → Bool) (x : ℕ) (xs : List ℕ)
    (same : allKey x xs = true) (accepted : ok x (xs.length + 1) = true)
    {p : ℕ} (hp : p ∈ x :: xs) : ok p ((x :: xs).count p) = true := by
  have eqkey : ∀ v ∈ x :: xs, x = v := by
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · exact h.symm
    · exact (beq_iff_eq.mp (List.all_eq_true.mp same v h)).symm
  obtain rfl := eqkey p hp
  rw [List.count_eq_length.mpr eqkey]
  exact accepted

/-- The low bits are tested first, so small and large keys can part ways
immediately. A uniform bucket is accepted only at its actual length.
Every recursive call uses less fuel; evaluation uses structural recursion. -/
def radixRuns (ok : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, _, [] => true
  | 0, _, x :: xs => allKey x xs && ok x (xs.length + 1)
  | _ + 1, _, [] => true
  | fuel + 1, bit, x :: xs =>
    if allKey x xs then ok x (xs.length + 1)
    else
      let entries := x :: xs
      let side := fun v : ℕ => v.testBit bit
      radixRuns ok fuel (bit + 1) (entries.filter side) &&
        radixRuns ok fuel (bit + 1) (entries.filter fun v => !(side v))

theorem radixRuns_sound (ok : ℕ → ℕ → Bool) (fuel bit : ℕ) (xs : List ℕ)
    (h : radixRuns ok fuel bit xs = true) {p : ℕ} (hp : p ∈ xs) :
    ok p (xs.count p) = true := by
  induction fuel generalizing bit xs p with
  | zero =>
    cases xs with
    | nil => simp at hp
    | cons x xs =>
      have a : allKey x xs = true ∧ ok x (xs.length + 1) = true := by
        simpa [radixRuns] using h
      exact in_one_run ok x xs a.1 a.2 hp
  | succ f ih =>
    cases xs with
    | nil => simp at hp
    | cons x xs =>
      by_cases same : allKey x xs = true
      · exact in_one_run ok x xs same (by simpa [radixRuns, same] using h) hp
      · let side := fun v : ℕ => v.testBit bit
        have a : radixRuns ok f (bit + 1) ((x :: xs).filter side) = true ∧
            radixRuns ok f (bit + 1) ((x :: xs).filter (fun v => !(side v))) = true := by
          simpa only [radixRuns, if_neg same, Bool.and_eq_true, side] using h
        exact counts_on_split ok (x :: xs) side (fun v hv => ih _ _ a.1 hv)
          (fun v hv => ih _ _ a.2 hv) hp

/-- Sixty-four binary partitions suffice for the residuals in this certificate;
a still mixed bucket at the cutoff returns false. -/
def checkRuns (ok : ℕ → ℕ → Bool) (xs : List ℕ) : Bool := radixRuns ok 64 0 xs

theorem checkRuns_sound (ok : ℕ → ℕ → Bool) (xs : List ℕ)
    (h : checkRuns ok xs = true) {p : ℕ} (hp : p ∈ xs) :
    ok p (xs.count p) = true :=
  radixRuns_sound ok 64 0 xs h hp

end OMA.A195307Certificate

namespace OMA.A195307Certificate
open OMA.S_oeis_a195307 OblongRecordStep

def ceilingN : ℕ := 3983546286720
def dataTable : List (ℕ × ℕ) := [(3491888400,69), (12252240,39), (160626866400,100), (360360,24), (367567200,54), (5040,13), (26771144400,84), (963761198400,113), (73513440,47), (27720,17), (2827440,30), (1396755360,63), (6983776800,75), (1260,10), (80313433200,93), (2329089562800,121), (83160,19), (321253732800,106), (1081080,27), (6126120,34), (698377680,58), (36756720,44), (420,8), (183783600,50), (16062686640,80), (2520,12), (2327925600,66), (32125373280,86), (1863271650240,117), (60,5), (13860,14), (12,3), (55440,18), (166320,20), (720720,26), (2162160,29), (4324320,32), (53542288800,89), (180,6), (277200,21), (232792560,52), (465585120,55), (1163962800,62), (10708457760,76), (642507465600,109), (1552726375200,116), (3105452750400,122), (2,1), (6,2), (360,7), (840,9), (24504480,40), (147026880,49), (5354228880,72), (13967553600,78), (64250746560,90), (107084577600,94), (481880599200,107), (931635825120,112), (2248776129600,119), (1,0)]

def testInputs (ds : List ℕ) (m : ℕ) : List ℕ :=
  (gains m ds).filter fun p => decide (1 < p ∧ m*p ≤ ceilingN)

def fs1 : FastDivisors.Factors := []
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score1 : oblongCount 1 = 0 := by
  exact (FastDivisors.oblongCount_eq (fs := fs1) (m := 1) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan1 : checkRuns (fun p k => pass dataTable (1*p) (0+k)) (testInputs (FastDivisors.divisors fs1) 1) = true := by
  decide +kernel

def fs2 : FastDivisors.Factors := [(2,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score2 : oblongCount 2 = 1 := by
  exact (FastDivisors.oblongCount_eq (fs := fs2) (m := 2) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan2 : checkRuns (fun p k => pass dataTable (2*p) (1+k)) (testInputs (FastDivisors.divisors fs2) 2) = true := by
  decide +kernel

def fs6 : FastDivisors.Factors := [(2,1), (3,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score6 : oblongCount 6 = 2 := by
  exact (FastDivisors.oblongCount_eq (fs := fs6) (m := 6) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan6 : checkRuns (fun p k => pass dataTable (6*p) (2+k)) (testInputs (FastDivisors.divisors fs6) 6) = true := by
  decide +kernel

def fs12 : FastDivisors.Factors := [(2,2), (3,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score12 : oblongCount 12 = 3 := by
  exact (FastDivisors.oblongCount_eq (fs := fs12) (m := 12) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan12 : checkRuns (fun p k => pass dataTable (12*p) (3+k)) (testInputs (FastDivisors.divisors fs12) 12) = true := by
  decide +kernel

def fs60 : FastDivisors.Factors := [(2,2), (3,1), (5,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score60 : oblongCount 60 = 5 := by
  exact (FastDivisors.oblongCount_eq (fs := fs60) (m := 60) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan60 : checkRuns (fun p k => pass dataTable (60*p) (5+k)) (testInputs (FastDivisors.divisors fs60) 60) = true := by
  decide +kernel

def fs180 : FastDivisors.Factors := [(2,2), (3,2), (5,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score180 : oblongCount 180 = 6 := by
  exact (FastDivisors.oblongCount_eq (fs := fs180) (m := 180) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan180 : checkRuns (fun p k => pass dataTable (180*p) (6+k)) (testInputs (FastDivisors.divisors fs180) 180) = true := by
  decide +kernel

def fs360 : FastDivisors.Factors := [(2,3), (3,2), (5,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score360 : oblongCount 360 = 7 := by
  exact (FastDivisors.oblongCount_eq (fs := fs360) (m := 360) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan360 : checkRuns (fun p k => pass dataTable (360*p) (7+k)) (testInputs (FastDivisors.divisors fs360) 360) = true := by
  decide +kernel

def fs420 : FastDivisors.Factors := [(2,2), (3,1), (5,1), (7,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score420 : oblongCount 420 = 8 := by
  exact (FastDivisors.oblongCount_eq (fs := fs420) (m := 420) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan420 : checkRuns (fun p k => pass dataTable (420*p) (8+k)) (testInputs (FastDivisors.divisors fs420) 420) = true := by
  decide +kernel

def fs840 : FastDivisors.Factors := [(2,3), (3,1), (5,1), (7,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score840 : oblongCount 840 = 9 := by
  exact (FastDivisors.oblongCount_eq (fs := fs840) (m := 840) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan840 : checkRuns (fun p k => pass dataTable (840*p) (9+k)) (testInputs (FastDivisors.divisors fs840) 840) = true := by
  decide +kernel

def fs1260 : FastDivisors.Factors := [(2,2), (3,2), (5,1), (7,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score1260 : oblongCount 1260 = 10 := by
  exact (FastDivisors.oblongCount_eq (fs := fs1260) (m := 1260) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan1260 : checkRuns (fun p k => pass dataTable (1260*p) (10+k)) (testInputs (FastDivisors.divisors fs1260) 1260) = true := by
  decide +kernel

def fs2520 : FastDivisors.Factors := [(2,3), (3,2), (5,1), (7,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score2520 : oblongCount 2520 = 12 := by
  exact (FastDivisors.oblongCount_eq (fs := fs2520) (m := 2520) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan2520 : checkRuns (fun p k => pass dataTable (2520*p) (12+k)) (testInputs (FastDivisors.divisors fs2520) 2520) = true := by
  decide +kernel

def fs5040 : FastDivisors.Factors := [(2,4), (3,2), (5,1), (7,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score5040 : oblongCount 5040 = 13 := by
  exact (FastDivisors.oblongCount_eq (fs := fs5040) (m := 5040) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan5040 : checkRuns (fun p k => pass dataTable (5040*p) (13+k)) (testInputs (FastDivisors.divisors fs5040) 5040) = true := by
  decide +kernel

def fs13860 : FastDivisors.Factors := [(2,2), (3,2), (5,1), (7,1), (11,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score13860 : oblongCount 13860 = 14 := by
  exact (FastDivisors.oblongCount_eq (fs := fs13860) (m := 13860) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan13860 : checkRuns (fun p k => pass dataTable (13860*p) (14+k)) (testInputs (FastDivisors.divisors fs13860) 13860) = true := by
  decide +kernel

def fs27720 : FastDivisors.Factors := [(2,3), (3,2), (5,1), (7,1), (11,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score27720 : oblongCount 27720 = 17 := by
  exact (FastDivisors.oblongCount_eq (fs := fs27720) (m := 27720) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan27720 : checkRuns (fun p k => pass dataTable (27720*p) (17+k)) (testInputs (FastDivisors.divisors fs27720) 27720) = true := by
  decide +kernel

def fs55440 : FastDivisors.Factors := [(2,4), (3,2), (5,1), (7,1), (11,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score55440 : oblongCount 55440 = 18 := by
  exact (FastDivisors.oblongCount_eq (fs := fs55440) (m := 55440) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan55440 : checkRuns (fun p k => pass dataTable (55440*p) (18+k)) (testInputs (FastDivisors.divisors fs55440) 55440) = true := by
  decide +kernel

def fs83160 : FastDivisors.Factors := [(2,3), (3,3), (5,1), (7,1), (11,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score83160 : oblongCount 83160 = 19 := by
  exact (FastDivisors.oblongCount_eq (fs := fs83160) (m := 83160) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan83160 : checkRuns (fun p k => pass dataTable (83160*p) (19+k)) (testInputs (FastDivisors.divisors fs83160) 83160) = true := by
  decide +kernel

def fs166320 : FastDivisors.Factors := [(2,4), (3,3), (5,1), (7,1), (11,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score166320 : oblongCount 166320 = 20 := by
  exact (FastDivisors.oblongCount_eq (fs := fs166320) (m := 166320) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan166320 : checkRuns (fun p k => pass dataTable (166320*p) (20+k)) (testInputs (FastDivisors.divisors fs166320) 166320) = true := by
  decide +kernel

def fs277200 : FastDivisors.Factors := [(2,4), (3,2), (5,2), (7,1), (11,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score277200 : oblongCount 277200 = 21 := by
  exact (FastDivisors.oblongCount_eq (fs := fs277200) (m := 277200) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan277200 : checkRuns (fun p k => pass dataTable (277200*p) (21+k)) (testInputs (FastDivisors.divisors fs277200) 277200) = true := by
  decide +kernel

def fs360360 : FastDivisors.Factors := [(2,3), (3,2), (5,1), (7,1), (11,1), (13,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score360360 : oblongCount 360360 = 24 := by
  exact (FastDivisors.oblongCount_eq (fs := fs360360) (m := 360360) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan360360 : checkRuns (fun p k => pass dataTable (360360*p) (24+k)) (testInputs (FastDivisors.divisors fs360360) 360360) = true := by
  decide +kernel

def fs720720 : FastDivisors.Factors := [(2,4), (3,2), (5,1), (7,1), (11,1), (13,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score720720 : oblongCount 720720 = 26 := by
  exact (FastDivisors.oblongCount_eq (fs := fs720720) (m := 720720) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan720720 : checkRuns (fun p k => pass dataTable (720720*p) (26+k)) (testInputs (FastDivisors.divisors fs720720) 720720) = true := by
  decide +kernel

def fs1081080 : FastDivisors.Factors := [(2,3), (3,3), (5,1), (7,1), (11,1), (13,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score1081080 : oblongCount 1081080 = 27 := by
  exact (FastDivisors.oblongCount_eq (fs := fs1081080) (m := 1081080) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan1081080 : checkRuns (fun p k => pass dataTable (1081080*p) (27+k)) (testInputs (FastDivisors.divisors fs1081080) 1081080) = true := by
  decide +kernel

def fs2162160 : FastDivisors.Factors := [(2,4), (3,3), (5,1), (7,1), (11,1), (13,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score2162160 : oblongCount 2162160 = 29 := by
  exact (FastDivisors.oblongCount_eq (fs := fs2162160) (m := 2162160) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan2162160 : checkRuns (fun p k => pass dataTable (2162160*p) (29+k)) (testInputs (FastDivisors.divisors fs2162160) 2162160) = true := by
  decide +kernel

def fs2827440 : FastDivisors.Factors := [(2,4), (3,3), (5,1), (7,1), (11,1), (17,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score2827440 : oblongCount 2827440 = 30 := by
  exact (FastDivisors.oblongCount_eq (fs := fs2827440) (m := 2827440) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan2827440 : checkRuns (fun p k => pass dataTable (2827440*p) (30+k)) (testInputs (FastDivisors.divisors fs2827440) 2827440) = true := by
  decide +kernel

def fs4324320 : FastDivisors.Factors := [(2,5), (3,3), (5,1), (7,1), (11,1), (13,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score4324320 : oblongCount 4324320 = 32 := by
  exact (FastDivisors.oblongCount_eq (fs := fs4324320) (m := 4324320) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan4324320 : checkRuns (fun p k => pass dataTable (4324320*p) (32+k)) (testInputs (FastDivisors.divisors fs4324320) 4324320) = true := by
  decide +kernel

def fs6126120 : FastDivisors.Factors := [(2,3), (3,2), (5,1), (7,1), (11,1), (13,1), (17,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score6126120 : oblongCount 6126120 = 34 := by
  exact (FastDivisors.oblongCount_eq (fs := fs6126120) (m := 6126120) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan6126120 : checkRuns (fun p k => pass dataTable (6126120*p) (34+k)) (testInputs (FastDivisors.divisors fs6126120) 6126120) = true := by
  decide +kernel

def fs12252240 : FastDivisors.Factors := [(2,4), (3,2), (5,1), (7,1), (11,1), (13,1), (17,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score12252240 : oblongCount 12252240 = 39 := by
  exact (FastDivisors.oblongCount_eq (fs := fs12252240) (m := 12252240) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan12252240 : checkRuns (fun p k => pass dataTable (12252240*p) (39+k)) (testInputs (FastDivisors.divisors fs12252240) 12252240) = true := by
  decide +kernel

def fs24504480 : FastDivisors.Factors := [(2,5), (3,2), (5,1), (7,1), (11,1), (13,1), (17,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score24504480 : oblongCount 24504480 = 40 := by
  exact (FastDivisors.oblongCount_eq (fs := fs24504480) (m := 24504480) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan24504480 : checkRuns (fun p k => pass dataTable (24504480*p) (40+k)) (testInputs (FastDivisors.divisors fs24504480) 24504480) = true := by
  decide +kernel

def fs36756720 : FastDivisors.Factors := [(2,4), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score36756720 : oblongCount 36756720 = 44 := by
  exact (FastDivisors.oblongCount_eq (fs := fs36756720) (m := 36756720) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan36756720 : checkRuns (fun p k => pass dataTable (36756720*p) (44+k)) (testInputs (FastDivisors.divisors fs36756720) 36756720) = true := by
  decide +kernel

def fs73513440 : FastDivisors.Factors := [(2,5), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score73513440 : oblongCount 73513440 = 47 := by
  exact (FastDivisors.oblongCount_eq (fs := fs73513440) (m := 73513440) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan73513440 : checkRuns (fun p k => pass dataTable (73513440*p) (47+k)) (testInputs (FastDivisors.divisors fs73513440) 73513440) = true := by
  decide +kernel

def fs147026880 : FastDivisors.Factors := [(2,6), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score147026880 : oblongCount 147026880 = 49 := by
  exact (FastDivisors.oblongCount_eq (fs := fs147026880) (m := 147026880) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan147026880 : checkRuns (fun p k => pass dataTable (147026880*p) (49+k)) (testInputs (FastDivisors.divisors fs147026880) 147026880) = true := by
  decide +kernel

def fs183783600 : FastDivisors.Factors := [(2,4), (3,3), (5,2), (7,1), (11,1), (13,1), (17,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score183783600 : oblongCount 183783600 = 50 := by
  exact (FastDivisors.oblongCount_eq (fs := fs183783600) (m := 183783600) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan183783600 : checkRuns (fun p k => pass dataTable (183783600*p) (50+k)) (testInputs (FastDivisors.divisors fs183783600) 183783600) = true := by
  decide +kernel

def fs232792560 : FastDivisors.Factors := [(2,4), (3,2), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score232792560 : oblongCount 232792560 = 52 := by
  exact (FastDivisors.oblongCount_eq (fs := fs232792560) (m := 232792560) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan232792560 : checkRuns (fun p k => pass dataTable (232792560*p) (52+k)) (testInputs (FastDivisors.divisors fs232792560) 232792560) = true := by
  decide +kernel

def fs367567200 : FastDivisors.Factors := [(2,5), (3,3), (5,2), (7,1), (11,1), (13,1), (17,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score367567200 : oblongCount 367567200 = 54 := by
  exact (FastDivisors.oblongCount_eq (fs := fs367567200) (m := 367567200) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan367567200 : checkRuns (fun p k => pass dataTable (367567200*p) (54+k)) (testInputs (FastDivisors.divisors fs367567200) 367567200) = true := by
  decide +kernel

def fs465585120 : FastDivisors.Factors := [(2,5), (3,2), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score465585120 : oblongCount 465585120 = 55 := by
  exact (FastDivisors.oblongCount_eq (fs := fs465585120) (m := 465585120) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan465585120 : checkRuns (fun p k => pass dataTable (465585120*p) (55+k)) (testInputs (FastDivisors.divisors fs465585120) 465585120) = true := by
  decide +kernel

def fs698377680 : FastDivisors.Factors := [(2,4), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score698377680 : oblongCount 698377680 = 58 := by
  exact (FastDivisors.oblongCount_eq (fs := fs698377680) (m := 698377680) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan698377680 : checkRuns (fun p k => pass dataTable (698377680*p) (58+k)) (testInputs (FastDivisors.divisors fs698377680) 698377680) = true := by
  decide +kernel

def fs1163962800 : FastDivisors.Factors := [(2,4), (3,2), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score1163962800 : oblongCount 1163962800 = 62 := by
  exact (FastDivisors.oblongCount_eq (fs := fs1163962800) (m := 1163962800) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan1163962800 : checkRuns (fun p k => pass dataTable (1163962800*p) (62+k)) (testInputs (FastDivisors.divisors fs1163962800) 1163962800) = true := by
  decide +kernel

def fs1396755360 : FastDivisors.Factors := [(2,5), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score1396755360 : oblongCount 1396755360 = 63 := by
  exact (FastDivisors.oblongCount_eq (fs := fs1396755360) (m := 1396755360) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan1396755360 : checkRuns (fun p k => pass dataTable (1396755360*p) (63+k)) (testInputs (FastDivisors.divisors fs1396755360) 1396755360) = true := by
  decide +kernel

def fs2327925600 : FastDivisors.Factors := [(2,5), (3,2), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score2327925600 : oblongCount 2327925600 = 66 := by
  exact (FastDivisors.oblongCount_eq (fs := fs2327925600) (m := 2327925600) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan2327925600 : checkRuns (fun p k => pass dataTable (2327925600*p) (66+k)) (testInputs (FastDivisors.divisors fs2327925600) 2327925600) = true := by
  decide +kernel

def fs3491888400 : FastDivisors.Factors := [(2,4), (3,3), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score3491888400 : oblongCount 3491888400 = 69 := by
  exact (FastDivisors.oblongCount_eq (fs := fs3491888400) (m := 3491888400) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan3491888400 : checkRuns (fun p k => pass dataTable (3491888400*p) (69+k)) (testInputs (FastDivisors.divisors fs3491888400) 3491888400) = true := by
  decide +kernel

def fs5354228880 : FastDivisors.Factors := [(2,4), (3,2), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score5354228880 : oblongCount 5354228880 = 72 := by
  exact (FastDivisors.oblongCount_eq (fs := fs5354228880) (m := 5354228880) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan5354228880 : checkRuns (fun p k => pass dataTable (5354228880*p) (72+k)) (testInputs (FastDivisors.divisors fs5354228880) 5354228880) = true := by
  decide +kernel

def fs6983776800 : FastDivisors.Factors := [(2,5), (3,3), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score6983776800 : oblongCount 6983776800 = 75 := by
  exact (FastDivisors.oblongCount_eq (fs := fs6983776800) (m := 6983776800) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan6983776800 : checkRuns (fun p k => pass dataTable (6983776800*p) (75+k)) (testInputs (FastDivisors.divisors fs6983776800) 6983776800) = true := by
  decide +kernel

def fs10708457760 : FastDivisors.Factors := [(2,5), (3,2), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score10708457760 : oblongCount 10708457760 = 76 := by
  exact (FastDivisors.oblongCount_eq (fs := fs10708457760) (m := 10708457760) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan10708457760 : checkRuns (fun p k => pass dataTable (10708457760*p) (76+k)) (testInputs (FastDivisors.divisors fs10708457760) 10708457760) = true := by
  decide +kernel

def fs13967553600 : FastDivisors.Factors := [(2,6), (3,3), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score13967553600 : oblongCount 13967553600 = 78 := by
  exact (FastDivisors.oblongCount_eq (fs := fs13967553600) (m := 13967553600) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan13967553600 : checkRuns (fun p k => pass dataTable (13967553600*p) (78+k)) (testInputs (FastDivisors.divisors fs13967553600) 13967553600) = true := by
  decide +kernel

def fs16062686640 : FastDivisors.Factors := [(2,4), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score16062686640 : oblongCount 16062686640 = 80 := by
  exact (FastDivisors.oblongCount_eq (fs := fs16062686640) (m := 16062686640) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan16062686640 : checkRuns (fun p k => pass dataTable (16062686640*p) (80+k)) (testInputs (FastDivisors.divisors fs16062686640) 16062686640) = true := by
  decide +kernel

def fs26771144400 : FastDivisors.Factors := [(2,4), (3,2), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score26771144400 : oblongCount 26771144400 = 84 := by
  exact (FastDivisors.oblongCount_eq (fs := fs26771144400) (m := 26771144400) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan26771144400 : checkRuns (fun p k => pass dataTable (26771144400*p) (84+k)) (testInputs (FastDivisors.divisors fs26771144400) 26771144400) = true := by
  decide +kernel

def fs32125373280 : FastDivisors.Factors := [(2,5), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score32125373280 : oblongCount 32125373280 = 86 := by
  exact (FastDivisors.oblongCount_eq (fs := fs32125373280) (m := 32125373280) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan32125373280 : checkRuns (fun p k => pass dataTable (32125373280*p) (86+k)) (testInputs (FastDivisors.divisors fs32125373280) 32125373280) = true := by
  decide +kernel

def fs53542288800 : FastDivisors.Factors := [(2,5), (3,2), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score53542288800 : oblongCount 53542288800 = 89 := by
  exact (FastDivisors.oblongCount_eq (fs := fs53542288800) (m := 53542288800) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan53542288800 : checkRuns (fun p k => pass dataTable (53542288800*p) (89+k)) (testInputs (FastDivisors.divisors fs53542288800) 53542288800) = true := by
  decide +kernel

def fs64250746560 : FastDivisors.Factors := [(2,6), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score64250746560 : oblongCount 64250746560 = 90 := by
  exact (FastDivisors.oblongCount_eq (fs := fs64250746560) (m := 64250746560) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan64250746560 : checkRuns (fun p k => pass dataTable (64250746560*p) (90+k)) (testInputs (FastDivisors.divisors fs64250746560) 64250746560) = true := by
  decide +kernel

def fs80313433200 : FastDivisors.Factors := [(2,4), (3,3), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score80313433200 : oblongCount 80313433200 = 93 := by
  exact (FastDivisors.oblongCount_eq (fs := fs80313433200) (m := 80313433200) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan80313433200 : checkRuns (fun p k => pass dataTable (80313433200*p) (93+k)) (testInputs (FastDivisors.divisors fs80313433200) 80313433200) = true := by
  decide +kernel

def fs107084577600 : FastDivisors.Factors := [(2,6), (3,2), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score107084577600 : oblongCount 107084577600 = 94 := by
  exact (FastDivisors.oblongCount_eq (fs := fs107084577600) (m := 107084577600) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan107084577600 : checkRuns (fun p k => pass dataTable (107084577600*p) (94+k)) (testInputs (FastDivisors.divisors fs107084577600) 107084577600) = true := by
  decide +kernel

def fs160626866400 : FastDivisors.Factors := [(2,5), (3,3), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score160626866400 : oblongCount 160626866400 = 100 := by
  exact (FastDivisors.oblongCount_eq (fs := fs160626866400) (m := 160626866400) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan160626866400 : checkRuns (fun p k => pass dataTable (160626866400*p) (100+k)) (testInputs (FastDivisors.divisors fs160626866400) 160626866400) = true := by
  decide +kernel

def fs321253732800 : FastDivisors.Factors := [(2,6), (3,3), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score321253732800 : oblongCount 321253732800 = 106 := by
  exact (FastDivisors.oblongCount_eq (fs := fs321253732800) (m := 321253732800) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan321253732800 : checkRuns (fun p k => pass dataTable (321253732800*p) (106+k)) (testInputs (FastDivisors.divisors fs321253732800) 321253732800) = true := by
  decide +kernel

def fs481880599200 : FastDivisors.Factors := [(2,5), (3,4), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score481880599200 : oblongCount 481880599200 = 107 := by
  exact (FastDivisors.oblongCount_eq (fs := fs481880599200) (m := 481880599200) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan481880599200 : checkRuns (fun p k => pass dataTable (481880599200*p) (107+k)) (testInputs (FastDivisors.divisors fs481880599200) 481880599200) = true := by
  decide +kernel

def fs642507465600 : FastDivisors.Factors := [(2,7), (3,3), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score642507465600 : oblongCount 642507465600 = 109 := by
  exact (FastDivisors.oblongCount_eq (fs := fs642507465600) (m := 642507465600) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan642507465600 : checkRuns (fun p k => pass dataTable (642507465600*p) (109+k)) (testInputs (FastDivisors.divisors fs642507465600) 642507465600) = true := by
  decide +kernel

def fs931635825120 : FastDivisors.Factors := [(2,5), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1), (29,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score931635825120 : oblongCount 931635825120 = 112 := by
  exact (FastDivisors.oblongCount_eq (fs := fs931635825120) (m := 931635825120) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan931635825120 : checkRuns (fun p k => pass dataTable (931635825120*p) (112+k)) (testInputs (FastDivisors.divisors fs931635825120) 931635825120) = true := by
  decide +kernel

def fs963761198400 : FastDivisors.Factors := [(2,6), (3,4), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score963761198400 : oblongCount 963761198400 = 113 := by
  exact (FastDivisors.oblongCount_eq (fs := fs963761198400) (m := 963761198400) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan963761198400 : checkRuns (fun p k => pass dataTable (963761198400*p) (113+k)) (testInputs (FastDivisors.divisors fs963761198400) 963761198400) = true := by
  decide +kernel

def fs1552726375200 : FastDivisors.Factors := [(2,5), (3,2), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1), (29,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score1552726375200 : oblongCount 1552726375200 = 116 := by
  exact (FastDivisors.oblongCount_eq (fs := fs1552726375200) (m := 1552726375200) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan1552726375200 : checkRuns (fun p k => pass dataTable (1552726375200*p) (116+k)) (testInputs (FastDivisors.divisors fs1552726375200) 1552726375200) = true := by
  decide +kernel

def fs1863271650240 : FastDivisors.Factors := [(2,6), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1), (29,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score1863271650240 : oblongCount 1863271650240 = 117 := by
  exact (FastDivisors.oblongCount_eq (fs := fs1863271650240) (m := 1863271650240) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan1863271650240 : checkRuns (fun p k => pass dataTable (1863271650240*p) (117+k)) (testInputs (FastDivisors.divisors fs1863271650240) 1863271650240) = true := by
  decide +kernel

def fs2248776129600 : FastDivisors.Factors := [(2,6), (3,3), (5,2), (7,2), (11,1), (13,1), (17,1), (19,1), (23,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score2248776129600 : oblongCount 2248776129600 = 119 := by
  exact (FastDivisors.oblongCount_eq (fs := fs2248776129600) (m := 2248776129600) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan2248776129600 : checkRuns (fun p k => pass dataTable (2248776129600*p) (119+k)) (testInputs (FastDivisors.divisors fs2248776129600) 2248776129600) = true := by
  decide +kernel

def fs2329089562800 : FastDivisors.Factors := [(2,4), (3,3), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1), (29,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score2329089562800 : oblongCount 2329089562800 = 121 := by
  exact (FastDivisors.oblongCount_eq (fs := fs2329089562800) (m := 2329089562800) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan2329089562800 : checkRuns (fun p k => pass dataTable (2329089562800*p) (121+k)) (testInputs (FastDivisors.divisors fs2329089562800) 2329089562800) = true := by
  decide +kernel

def fs3105452750400 : FastDivisors.Factors := [(2,6), (3,2), (5,2), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1), (29,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score3105452750400 : oblongCount 3105452750400 = 122 := by
  exact (FastDivisors.oblongCount_eq (fs := fs3105452750400) (m := 3105452750400) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem scan3105452750400 : checkRuns (fun p k => pass dataTable (3105452750400*p) (122+k)) (testInputs (FastDivisors.divisors fs3105452750400) 3105452750400) = true := by
  decide +kernel

def fs3983546286720 : FastDivisors.Factors := [(2,7), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1), (23,1), (31,1)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem score3983546286720 : oblongCount 3983546286720 = 123 := by
  exact (FastDivisors.oblongCount_eq (fs := fs3983546286720) (m := 3983546286720) (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem table_scores : ∀ e ∈ dataTable, e.2 = oblongCount e.1 := by
  simp only [dataTable, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨score3491888400.symm, score12252240.symm, score160626866400.symm, score360360.symm, score367567200.symm, score5040.symm, score26771144400.symm, score963761198400.symm, score73513440.symm, score27720.symm, score2827440.symm, score1396755360.symm, score6983776800.symm, score1260.symm, score80313433200.symm, score2329089562800.symm, score83160.symm, score321253732800.symm, score1081080.symm, score6126120.symm, score698377680.symm, score36756720.symm, score420.symm, score183783600.symm, score16062686640.symm, score2520.symm, score2327925600.symm, score32125373280.symm, score1863271650240.symm, score60.symm, score13860.symm, score12.symm, score55440.symm, score166320.symm, score720720.symm, score2162160.symm, score4324320.symm, score53542288800.symm, score180.symm, score277200.symm, score232792560.symm, score465585120.symm, score1163962800.symm, score10708457760.symm, score642507465600.symm, score1552726375200.symm, score3105452750400.symm, score2.symm, score6.symm, score360.symm, score840.symm, score24504480.symm, score147026880.symm, score5354228880.symm, score13967553600.symm, score64250746560.symm, score107084577600.symm, score481880599200.symm, score931635825120.symm, score2248776129600.symm, score1.symm⟩

def ClosedAt (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → m*p ≤ ceilingN →
  IsRecord (m*p) → m*p ∈ keys dataTable
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem row_of_scan (m s : ℕ) (fs : FastDivisors.Factors)
    (valid : FastDivisors.valid fs = true) (value : FastDivisors.value fs = m)
    (hm : 0 < m) (hs : oblongCount m = s)
    (test : checkRuns (fun p k => pass dataTable (m*p) (s+k))
      (testInputs (FastDivisors.divisors fs) m) = true) : ClosedAt m := by
  refine row_sound dataTable m s ceilingN (FastDivisors.divisors fs) hm ?_ hs table_scores ?_
  · intro d
    rw [← value]
    exact (FastDivisors.mem_divisors_iff (FastDivisors.primeBases_of_valid valid) d).symm
  · change ∀ p ∈ testInputs (FastDivisors.divisors fs) m,
        pass dataTable (m*p) (s + (testInputs (FastDivisors.divisors fs) m).count p) = true
    intro p hp
    exact checkRuns_sound _ _ test hp

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem table_closed : ∀ e ∈ dataTable, ClosedAt e.1 := by
  simp only [dataTable, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨row_of_scan 3491888400 69 fs3491888400 (by decide) (by decide) (by decide) score3491888400 scan3491888400, row_of_scan 12252240 39 fs12252240 (by decide) (by decide) (by decide) score12252240 scan12252240, row_of_scan 160626866400 100 fs160626866400 (by decide) (by decide) (by decide) score160626866400 scan160626866400, row_of_scan 360360 24 fs360360 (by decide) (by decide) (by decide) score360360 scan360360, row_of_scan 367567200 54 fs367567200 (by decide) (by decide) (by decide) score367567200 scan367567200, row_of_scan 5040 13 fs5040 (by decide) (by decide) (by decide) score5040 scan5040, row_of_scan 26771144400 84 fs26771144400 (by decide) (by decide) (by decide) score26771144400 scan26771144400, row_of_scan 963761198400 113 fs963761198400 (by decide) (by decide) (by decide) score963761198400 scan963761198400, row_of_scan 73513440 47 fs73513440 (by decide) (by decide) (by decide) score73513440 scan73513440, row_of_scan 27720 17 fs27720 (by decide) (by decide) (by decide) score27720 scan27720, row_of_scan 2827440 30 fs2827440 (by decide) (by decide) (by decide) score2827440 scan2827440, row_of_scan 1396755360 63 fs1396755360 (by decide) (by decide) (by decide) score1396755360 scan1396755360, row_of_scan 6983776800 75 fs6983776800 (by decide) (by decide) (by decide) score6983776800 scan6983776800, row_of_scan 1260 10 fs1260 (by decide) (by decide) (by decide) score1260 scan1260, row_of_scan 80313433200 93 fs80313433200 (by decide) (by decide) (by decide) score80313433200 scan80313433200, row_of_scan 2329089562800 121 fs2329089562800 (by decide) (by decide) (by decide) score2329089562800 scan2329089562800, row_of_scan 83160 19 fs83160 (by decide) (by decide) (by decide) score83160 scan83160, row_of_scan 321253732800 106 fs321253732800 (by decide) (by decide) (by decide) score321253732800 scan321253732800, row_of_scan 1081080 27 fs1081080 (by decide) (by decide) (by decide) score1081080 scan1081080, row_of_scan 6126120 34 fs6126120 (by decide) (by decide) (by decide) score6126120 scan6126120, row_of_scan 698377680 58 fs698377680 (by decide) (by decide) (by decide) score698377680 scan698377680, row_of_scan 36756720 44 fs36756720 (by decide) (by decide) (by decide) score36756720 scan36756720, row_of_scan 420 8 fs420 (by decide) (by decide) (by decide) score420 scan420, row_of_scan 183783600 50 fs183783600 (by decide) (by decide) (by decide) score183783600 scan183783600, row_of_scan 16062686640 80 fs16062686640 (by decide) (by decide) (by decide) score16062686640 scan16062686640, row_of_scan 2520 12 fs2520 (by decide) (by decide) (by decide) score2520 scan2520, row_of_scan 2327925600 66 fs2327925600 (by decide) (by decide) (by decide) score2327925600 scan2327925600, row_of_scan 32125373280 86 fs32125373280 (by decide) (by decide) (by decide) score32125373280 scan32125373280, row_of_scan 1863271650240 117 fs1863271650240 (by decide) (by decide) (by decide) score1863271650240 scan1863271650240, row_of_scan 60 5 fs60 (by decide) (by decide) (by decide) score60 scan60, row_of_scan 13860 14 fs13860 (by decide) (by decide) (by decide) score13860 scan13860, row_of_scan 12 3 fs12 (by decide) (by decide) (by decide) score12 scan12, row_of_scan 55440 18 fs55440 (by decide) (by decide) (by decide) score55440 scan55440, row_of_scan 166320 20 fs166320 (by decide) (by decide) (by decide) score166320 scan166320, row_of_scan 720720 26 fs720720 (by decide) (by decide) (by decide) score720720 scan720720, row_of_scan 2162160 29 fs2162160 (by decide) (by decide) (by decide) score2162160 scan2162160, row_of_scan 4324320 32 fs4324320 (by decide) (by decide) (by decide) score4324320 scan4324320, row_of_scan 53542288800 89 fs53542288800 (by decide) (by decide) (by decide) score53542288800 scan53542288800, row_of_scan 180 6 fs180 (by decide) (by decide) (by decide) score180 scan180, row_of_scan 277200 21 fs277200 (by decide) (by decide) (by decide) score277200 scan277200, row_of_scan 232792560 52 fs232792560 (by decide) (by decide) (by decide) score232792560 scan232792560, row_of_scan 465585120 55 fs465585120 (by decide) (by decide) (by decide) score465585120 scan465585120, row_of_scan 1163962800 62 fs1163962800 (by decide) (by decide) (by decide) score1163962800 scan1163962800, row_of_scan 10708457760 76 fs10708457760 (by decide) (by decide) (by decide) score10708457760 scan10708457760, row_of_scan 642507465600 109 fs642507465600 (by decide) (by decide) (by decide) score642507465600 scan642507465600, row_of_scan 1552726375200 116 fs1552726375200 (by decide) (by decide) (by decide) score1552726375200 scan1552726375200, row_of_scan 3105452750400 122 fs3105452750400 (by decide) (by decide) (by decide) score3105452750400 scan3105452750400, row_of_scan 2 1 fs2 (by decide) (by decide) (by decide) score2 scan2, row_of_scan 6 2 fs6 (by decide) (by decide) (by decide) score6 scan6, row_of_scan 360 7 fs360 (by decide) (by decide) (by decide) score360 scan360, row_of_scan 840 9 fs840 (by decide) (by decide) (by decide) score840 scan840, row_of_scan 24504480 40 fs24504480 (by decide) (by decide) (by decide) score24504480 scan24504480, row_of_scan 147026880 49 fs147026880 (by decide) (by decide) (by decide) score147026880 scan147026880, row_of_scan 5354228880 72 fs5354228880 (by decide) (by decide) (by decide) score5354228880 scan5354228880, row_of_scan 13967553600 78 fs13967553600 (by decide) (by decide) (by decide) score13967553600 scan13967553600, row_of_scan 64250746560 90 fs64250746560 (by decide) (by decide) (by decide) score64250746560 scan64250746560, row_of_scan 107084577600 94 fs107084577600 (by decide) (by decide) (by decide) score107084577600 scan107084577600, row_of_scan 481880599200 107 fs481880599200 (by decide) (by decide) (by decide) score481880599200 scan481880599200, row_of_scan 931635825120 112 fs931635825120 (by decide) (by decide) (by decide) score931635825120 scan931635825120, row_of_scan 2248776129600 119 fs2248776129600 (by decide) (by decide) (by decide) score2248776129600 scan2248776129600, row_of_scan 1 0 fs1 (by decide) (by decide) (by decide) score1 scan1⟩

end OMA.A195307Certificate

open OMA.S_oeis_a195307 OMA.A195307Certificate in
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a195307.main) := by
  apply record_induction_refutes (keys dataTable) ceilingN (by decide) (by decide)
  · intro m h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact table_closed e he
  · intro r h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    rw [← table_scores e he]
    change e.2 < oblongCount 3983546286720
    rw [score3983546286720]
    have h : dataTable.all (fun v => decide (v.2 < 123)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h e he)
