import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Reducing the branch with 3, 5 and 13 to one small excess

Write n = 195 M = 15 X. Two small primes occur in M by abundance.
Starting with the divisors of 195r for the first such prime r,
realize all multiples 6t through 144M except possibly t=2,5.
We use a digit argument when adjoining repeated prime factors.
The missing values cause no difficulty unless t=5 and neither 17
nor 29 divides X. In that case 4 σ(X) = 5(X+1). Split this equation
by the multiplicity of 13, and for a single 13 by the presence of 19.

The mask and excess constructions adapt the support-ten reductions
under Erdos470.erdos_470.variants.odd_weird_10_pow_21.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ X : ℕ, 15*X < 10^21 → Odd X → X.primeFactors.card = 8 →
    ¬ 3 ∣ X → ¬ 5 ∣ X → ¬ 7 ∣ X → ¬ 11 ∣ X → ¬ 17 ∣ X → ¬ 29 ∣ X →
    13 ∣ X → ¬ 169 ∣ X → 19 ∣ X → 4*sigma 1 X ≠ 5*X+5

def H2 : Prop :=
  ∀ X : ℕ, 15*X < 10^21 → Odd X → X.primeFactors.card = 8 →
    ¬ 3 ∣ X → ¬ 5 ∣ X → ¬ 7 ∣ X → ¬ 11 ∣ X → ¬ 17 ∣ X → ¬ 29 ∣ X →
    13 ∣ X → ¬ 169 ∣ X → ¬ 19 ∣ X → 4*sigma 1 X ≠ 5*X+5

def H3 : Prop :=
  ∀ X : ℕ, 15*X < 10^21 → Odd X → X.primeFactors.card = 8 →
    ¬ 3 ∣ X → ¬ 5 ∣ X → ¬ 7 ∣ X → ¬ 11 ∣ X → ¬ 17 ∣ X → ¬ 29 ∣ X →
    13 ∣ X → 169 ∣ X → ¬ 2197 ∣ X → 4*sigma 1 X ≠ 5*X+5

def H4 : Prop :=
  ∀ X : ℕ, 15*X < 10^21 → Odd X → X.primeFactors.card = 8 →
    ¬ 3 ∣ X → ¬ 5 ∣ X → ¬ 7 ∣ X → ¬ 11 ∣ X → ¬ 17 ∣ X → ¬ 29 ∣ X →
    13 ∣ X → 2197 ∣ X → 4*sigma 1 X ≠ 5*X+5

private lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega
private def subsetMask : List ℕ → ℕ
  | [] => 1

  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def Rep (m x : ℕ) : Prop :=
  ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ ∑ d ∈ t, d = x



-- Write R m t for a representation of six times t.
private def R (m t : ℕ) := Rep m (6*t)
private def Dense (x : ℕ) := ∀ t : ℕ, t ≤ 24*x → t ≠ 2 → t ≠ 5 → R (195*x) t

-- Two disjoint layers of divisors.
private lemma mix {m p a b : ℕ} (hf : ¬ p ∣ m) (hp : 0 < p)
    (h : R m a) (g : R m b) : R (m*p) (a+p*b) := by
  obtain ⟨u,hu,hsu⟩ := h
  obtain ⟨v,hv,hsv⟩ := g
  have hd : Disjoint u (v.image (p*·)) := by
    refine disjoint_left.mpr ?_
    intro t ht htv
    obtain ⟨w,_,rfl⟩ := mem_image.mp htv
    exact hf ((dvd_mul_right p w).trans (hu _ ht))
  refine ⟨u ∪ v.image (p*·), ?_, ?_⟩
  · intro t ht
    rcases mem_union.mp ht with h1 | h2
    · exact (hu t h1).trans (dvd_mul_right _ p)
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h2
    rw [mul_comm m]
    exact Nat.mul_dvd_mul_left p (hv w hw)
  · rw [sum_union hd, sum_image (fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hp hh),
        ← mul_sum, hsu, hsv]
    ring

private def ds (r : ℕ) : List ℕ :=
  let l := [1,3,5,13,15,39,65,195]
  l ++ l.map (r*·)

-- Use a sparse bit mask to check just the needed multiples of six.
private def multiples (u : ℕ) := ((1 <<< (6*(u+1))) - 1) / 63

private lemma multiples_spec (u : ℕ) :
    64^(u+1) = 63 * multiples u + 1 := by
  unfold multiples
  rw [Nat.shiftLeft_eq,one_mul,pow_mul,show 2^6 = 64 by decide]
  induction u with
  | zero => decide
  | succ j ih =>
    rw [pow_succ _ (j+1)]
    omega

private lemma marked {t u : ℕ} (h : t ≤ u) : (multiples u).testBit (6*t) = true := by
  induction u generalizing t with
  | zero => rw [show t=0 by omega];decide
  | succ u ih =>
    have hprev := multiples_spec u
    have hnow := multiples_spec (u+1)
    rw [pow_succ _ (u+1)] at hnow
    cases t with
    | zero =>
      rw [mul_zero,Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_true_eq]
      omega
    | succ t =>
      rw [Nat.mul_succ,Nat.testBit_add,show 2^6=64 by decide,
        show multiples (u+1)/64 = multiples u by omega]
      exact ih (by omega)


private def holes : ℕ := 2^12 + 2^30

private lemma hole_bit {t : ℕ} (h2 : t ≠ 2) (h5 : t ≠ 5) : holes.testBit (6*t) = false := by
  by_cases h : t < 6
  · rcases (show t=0 ∨ t=1 ∨ t=3 ∨ t=4 by omega) with h|h|h|h <;> rw [h] <;> decide
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
    exact lt_of_lt_of_le (by decide : holes < 2^36)
      (Nat.pow_le_pow_right (by decide) (by omega : 36 ≤ 6*t)))]
  decide

set_option maxHeartbeats 1500000 in
private lemma start (r : ℕ) (hp : r.Prime) (hl : 17 ≤ r) (hu : r ≤ 37) : Dense r := by
  have ok : ∀ i : Fin 38, i.val.Prime → 17 ≤ i.val →
      (ds i.val).Nodup ∧ (∀ d ∈ ds i.val, d ∣ 195*i.val) ∧
        (subsetMask (ds i.val) ||| holes) &&& multiples (24*i.val) =
          multiples (24*i.val) := by decide +kernel
  obtain ⟨h,hd,hb⟩ := ok ⟨r,by omega⟩ hp hl
  intro t ht h2 h5
  change (subsetMask (ds r) ||| holes) &&& multiples (24*r) = multiples (24*r) at hb
  have hh := congrArg (fun b => b.testBit (6*t)) hb
  simp only [Nat.testBit_and,marked ht,Nat.testBit_or,hole_bit h2 h5,Bool.or_false,Bool.and_true] at hh
  obtain ⟨v,hv,hsv⟩ := subsetSum_of_testBit h hh
  exact ⟨v,fun d h => hd d (List.mem_toFinset.mp (hv h)),hsv⟩

private def ready (r : ℕ) : Finset ℕ := (range r).filter (fun x =>
    x ≤ 23 ∧ (subsetMask [1,3,5,13,15,39,65,195]).testBit (6*x) = true)

private lemma init195 {t r : ℕ} (ht : t ∈ ready r) : R 195 t := by
  obtain ⟨v,hv,hs⟩ := subsetSum_of_testBit (by decide : [1,3,5,13,15,39,65,195].Nodup)
    (mem_filter.mp ht).2.2
  have h : ∀ d ∈ [1,3,5,13,15,39,65,195], d ∣ (195:ℕ) := by decide
  exact ⟨v,fun d hd => h d (List.mem_toFinset.mp (hv hd)),hs⟩

private lemma digit (t : ℕ) (ht : t ≤ 4) (hne : t ≠ 2) : R 15 t := by
  have ok : [1,3,5,15].Nodup ∧ (∀ d ∈ [1,3,5,15], d ∣ (15:ℕ)) ∧
      (subsetMask [1,3,5,15]).testBit (6*t) = true := by
    have hor : t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4 := by omega
    rcases hor with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨v,hv,hs⟩ := subsetSum_of_testBit ok.1 ok.2.2
  exact ⟨v,fun d hd => ok.2.1 d (List.mem_toFinset.mp (hv hd)),hs⟩

private lemma zeroR (m : ℕ) : R m 0 :=
  ⟨∅, by simp, by simp⟩

-- A remainder can be built from divisors free of the prime being added.
private def Digits (M p : ℕ) : Prop := ∀ t : ℕ, ∃ m w : ℕ, m ∣ 195*M ∧ ¬p ∣ m ∧
    R m w ∧ w+6*p ≤ 24*M ∧ w ≡ t [MOD p]

private lemma free195 {p : ℕ} (hp : p.Prime) (hl : 17 ≤ p) : ¬p ∣ 195 := by
  rw [show 195 = 3*5*13 by decide]
  have aux (u : ℕ) (hu : u = 3 ∨ u = 5 ∨ u = 13) : ¬p ∣ u := by
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < u) hd
    omega
  simp only [hp.dvd_mul,aux 3 (by omega),aux 5 (by omega),aux 13 (by omega),or_self,not_false_eq_true]

private lemma thirteen_digits {r s M : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hl : 17 ≤ r) (hl' : 17 ≤ s) (hne : s ≠ r)
    (hm : r*s ∣ M) (hM : 0 < M) : Digits M 13 := by
  have hpr : Nat.Prime 13 := by decide
  have nr := (Nat.coprime_primes hpr hr).mpr (by omega)
  have ns := (Nat.coprime_primes hpr hs).mpr (by omega)
  have ar : 0 < r%13 := Nat.pos_of_ne_zero (by
    intro h;exact hpr.coprime_iff_not_dvd.mp nr (Nat.dvd_of_mod_eq_zero h))
  have as' : 0 < s%13 := Nat.pos_of_ne_zero (by
    intro h;exact hpr.coprime_iff_not_dvd.mp ns (Nat.dvd_of_mod_eq_zero h))
  have tab : ∀ i j : Fin 13, 0 < i.val → 0 < j.val → ∀ z : Fin 13,
      ∃ a b c : Fin 5, a.val ≠ 2 ∧ b.val ≠ 2 ∧ c.val ≠ 2 ∧
        (a.val+i.val*b.val+j.val*c.val)%13 = z.val := by decide +kernel
  intro t
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := tab ⟨r%13,by omega⟩ ⟨s%13,by omega⟩ ar as' ⟨t%13,by omega⟩
  have h15 : ¬ r ∣ 15 := fun h => free195 hr hl (h.trans (by decide))
  have h15' : ¬ s ∣ 15 := fun h => free195 hs hl' (h.trans (by decide))
  have hsr : ¬ s ∣ 15*r := by
    rw [hs.dvd_mul]
    exact not_or.mpr ⟨h15',hs.coprime_iff_not_dvd.mp ((Nat.coprime_primes hs hr).mpr hne)⟩
  have h1 := mix h15 hr.pos (digit a (by omega) ha) (digit b (by omega) hb)
  have h2 := mix hsr hs.pos h1 (show R (15*r) c from by
    have hh := mix h15 hr.pos (digit c (by omega) hc) (zeroR 15)
    simpa using hh)
  refine ⟨15*r*s, a+r*b+s*c, ?_, ?_, h2, ?_, ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_dvd_mul (by decide) hm
  · exact hpr.coprime_iff_not_dvd.mp (((by decide : Nat.Coprime 13 15).mul_right nr).mul_right ns)
  · have hx := Nat.le_of_dvd hM hm
    have ha' := Nat.mul_le_mul_left r (show b.val ≤ 4 by omega)
    have hb' := Nat.mul_le_mul_left s (show c.val ≤ 4 by omega)
    have hr' := Nat.mul_le_mul_left r hl'
    have hs' := Nat.mul_le_mul_right s hl
    omega
  · have hcon := (((Nat.mod_modEq r 13).mul_right b.val).add_left a.val).add
      ((Nat.mod_modEq s 13).mul_right c.val)
    exact hcon.symm.trans (show a.val+(r%13)*b.val+(s%13)*c.val ≡ t [MOD 13] from he)

-- More than half of the residues modulo r are available as digits.
private lemma residue {r s : ℕ} (hr : r.Prime) (hl : 17 ≤ r) (hu : r ≤ 37)
    (hc : Nat.Coprime r s) (t : ℕ) :
    ∃ a ∈ ready r, ∃ b ∈ ready r, a+s*b ≡ t [MOD r] := by
  have tab : ∀ i : Fin 38, i.val.Prime → 17 ≤ i.val →
      i.val < 2*(ready i.val).card := by decide +kernel
  have hcard : r < 2*(ready r).card := tab ⟨r,by omega⟩ hr hl
  let f (b : ℕ) := (t+23*s*r-s*b)%r
  have good (b : ℕ) (hb : b ∈ ready r) : f b + s*b ≡ t+23*s*r [MOD r] := by
    have he := (Nat.mod_modEq (t+23*s*r-s*b) r).add_right (s*b)
    rwa [Nat.sub_add_cancel (by
      have := Nat.mul_le_mul_left s (mem_filter.mp hb).2.1
      rw [mul_comm s 23] at this
      have := Nat.le_mul_of_pos_right (23*s) hr.pos
      omega)] at he
  have inj : Set.InjOn f (ready r) := by
    intro b hb d hd eq
    have he := (good b hb).trans (good d hd).symm
    rw [eq] at he
    have hev := Nat.ModEq.add_left_cancel' _ he
    exact (Nat.ModEq.cancel_left_of_coprime hc hev).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hb).1) (mem_range.mp (mem_filter.mp hd).1)
  have hit : ∃ b ∈ ready r, f b ∈ ready r := by
    by_contra! miss
    have hdis : Disjoint (ready r) ((ready r).image f) := by
      refine disjoint_left.mpr ?_
      intro x hx hx'
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx'
      exact miss b hb hx
    have hsub : ready r ∪ (ready r).image f ⊆ range r := by
      intro x hx
      rcases mem_union.mp hx with ha|ha
      · exact (mem_filter.mp ha).1
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.mod_lt _ hr.pos)
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdis,card_image_of_injOn inj,card_range] at hle
    omega
  obtain ⟨b,hb,hb'⟩ := hit
  have hd : 23*s*r ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  exact ⟨f b,hb',b,hb,(good b hb).trans (by simpa using hd.add_left t)⟩

private lemma second_digits {r s M : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hl : 17 ≤ r) (hu : r ≤ 37) (hl' : 17 ≤ s) (hne : s ≠ r)
    (hm : r*s ∣ M) (hM : 0 < M) : Digits M r := by
  have hn : ¬ r ∣ s := hr.coprime_iff_not_dvd.mp ((Nat.coprime_primes hr hs).mpr (Ne.symm hne))
  intro t
  obtain ⟨a,ha,b,hb,he⟩ := residue hr hl hu ((Nat.coprime_primes hr hs).mpr (Ne.symm hne)) t
  refine ⟨195*s, a+s*b, Nat.mul_dvd_mul_left _ ((dvd_mul_left s r).trans hm), ?_,
      mix (free195 hs hl') hs.pos (init195 ha) (init195 hb), ?_, he⟩
  · rw [hr.dvd_mul]
    exact not_or.mpr ⟨free195 hr hl,hn⟩
  · have hx := Nat.le_of_dvd hM hm
    have ha0 := (mem_filter.mp ha).2.1
    have hb' := Nat.mul_le_mul_left s (mem_filter.mp hb).2.1
    have hs' := Nat.mul_le_mul_right s hl
    omega

private lemma reattach {M k p : ℕ} (hp : 0 < p) (hk : 0 < k)
    (hd : Dense (M*k)) (dig : Digits M p) : Dense (M*k*p) := by
  intro t ht h2 h5
  by_cases he : t ≤ 24*(M*k)
  · obtain ⟨a,ha,hsa⟩ := hd t he h2 h5
    rw [← mul_assoc 195]
    exact ⟨a,fun d h => (ha d h).trans (dvd_mul_right _ p),hsa⟩
  obtain ⟨m,w,hm,hf,hw,hl,con⟩ := dig t
  have hwt : w ≤ t := by
    have := Nat.le_mul_of_pos_right M hk
    omega
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' hwt).mp con
  have ht' : w+p*y=t := by omega
  have hy' : y ≤ 24*(M*k) := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [show p*(24*(M*k)) = 24*(M*k*p) by ring]
    omega
  obtain ⟨u,hu,hsu⟩ := hw
  obtain ⟨v,hv,hsv⟩  := hd y hy' (by
    have := Nat.le_mul_of_pos_right M hk
    rintro rfl
    omega) (by
    have := Nat.le_mul_of_pos_right M hk
    rintro rfl
    omega)
  have hdis : Disjoint u (v.image (p*·)) := by
    refine disjoint_left.mpr ?_
    intro d hdu hdv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hdv
    exact hf ((dvd_mul_right p a).trans (hu _ hdu))
  refine ⟨u ∪ v.image (p*·), ?_, ?_⟩
  · intro d h
    rw [← mul_assoc 195]
    rcases mem_union.mp h with h | h
    · rw [← mul_assoc 195]
      exact (((hu _ h).trans hm).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [mul_comm _ p]
    exact Nat.mul_dvd_mul_left _ (hv _ ha)
  · rw [sum_union hdis, sum_image (fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hp hh),
        ← mul_sum,hsu,hsv, ← ht']
    ring

private lemma pointwise_bound (R p : ℕ) (hR : 0 < R) (hp : 0 < p) :
    (R+1)^(R+1) * p^R ≤ R^R * (p+1)^(R+1) := by
  let x : ℚ := R * ((p:ℚ) + 1) / (((R:ℚ)+1) * p)
  have hx : 0 < x := by unfold x; positivity
  have h := one_add_mul_le_pow (show (-2 : ℚ) ≤ x - 1 by linarith) (R+1)
  have he : 1 + ((R+1 : ℕ) : ℚ) * (x-1) = (R:ℚ) / p := by
    unfold x
    push_cast
    field_simp
    ring
  rw [he, add_sub_cancel] at h
  unfold x at h
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hc : R * ((R+1) * p)^(R+1) ≤ (R * (p+1))^(R+1) * p := by
    exact_mod_cast h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hR hp)
  rw [mul_pow, mul_pow, pow_succ p, pow_succ R] at hc
  nlinarith only [hc]

-- Multiplication of the pointwise estimates compares Y / X to (1 + 1/R)^r.
private lemma lower_bound (T : Finset ℕ) (r : ℕ) (hc : T.card = r)
    (hp : ∀ p ∈ T, 0 < p) (R : ℕ) (hR : 0 < R) (hX : (∏ p ∈ T, p) ≤ R^r) :
    (R+1)^r * (∏ p ∈ T, p) ≤ R^r * (∏ p ∈ T, (p+1)) := by
  let X := ∏ p ∈ T, p
  let Y := ∏ p ∈ T, (p+1)
  have hb : ((R+1)^(R+1))^r * X^R ≤ (R^R)^r * Y^(R+1) := by
    have h := prod_le_prod (s:=T) (f:=fun p => (R+1)^(R+1) * p^R)
      (g:=fun p => R^R * (p+1)^(R+1)) (fun _ _ => Nat.zero_le _)
      (fun p h => pointwise_bound R p hR (hp p h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc] at h
    exact h
  have hn : ((R+1)^r * X)^(R+1) ≤ (R^r * Y)^(R+1) := by
    calc
      _ = (((R+1)^(R+1))^r * X^R) * X := by
        rw [mul_pow, pow_succ X, ← pow_mul, ← pow_mul, Nat.mul_comm r]
        ring
      _ ≤ ((R^R)^r * Y^(R+1)) * R^r := Nat.mul_le_mul hb hX
      _ = _ := by
        rw [mul_pow, pow_succ (R^r), ← pow_mul, ← pow_mul, Nat.mul_comm r]
        ring
  exact le_of_not_gt (fun h => (not_lt_of_ge hn) (Nat.pow_lt_pow_left h (by omega)))




-- With a nonempty prefix, deficiency makes its product large enough
-- to adjoin the next distinct prime without gaps in the multiples of six.
private def radius : ℕ → ℕ
  | 3 => 19
  | 4 => 26
  | 5 => 33
  | _ => 17

private lemma prefix_bound (T : Finset ℕ) (hc : T.card ≤ 5)
    (hp : ∀ p ∈ T, p.Prime ∧ 17 ≤ p)
    (h : 56 * (∏ p ∈ T, (p+1)) < 65 * (∏ p ∈ T, p)) :
    (radius T.card)^T.card ≤ ∏ p ∈ T, p := by
  by_cases h1 : T.card ≤ 2
  · have he : radius T.card = 17 := by
      rcases (show T.card=0 ∨ T.card=1 ∨ T.card=2 by omega) with h|h|h <;> rw [h] <;> rfl
    rw [he,← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm => (hp p hm).2)
  by_contra! ht
  have htest : ∀ i : Fin 6, 3 ≤ i.val →
      0 < radius i.val ∧ 65 * (radius i.val)^i.val ≤ 56 * (radius i.val+1)^i.val := by decide
  have hi := htest ⟨T.card,by omega⟩ (by change 3 ≤ T.card;omega)
  let X := ∏ p ∈ T, p
  let Y := ∏ p ∈ T, (p+1)
  let A := radius T.card
  have hlow : (A+1)^T.card * X ≤ A^T.card * Y :=
    lower_bound T _ rfl (fun p hm => (hp p hm).1.pos) A hi.1 ht.le
  have hbig : 65*A^T.card ≤ 56*(A+1)^T.card := hi.2
  have hu : A^T.card * (65*X) ≤ A^T.card * (56*Y) := by
    calc
      _ = 65*A^T.card*X := by ring
      _ ≤ 56*(A+1)^T.card*X := Nat.mul_le_mul_right _ hbig
      _ = 56*((A+1)^T.card*X) := by ring
      _ ≤ 56*(A^T.card*Y) := Nat.mul_le_mul_left _ hlow
      _ = _ := by ring
  exact (not_lt_of_ge hu) (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos hi.1))

private def limit (c : ℕ) : ℕ :=
  if c=6 then 302000000000000000 else 8000000000000

private lemma fill (r : ℕ) (hr : r.Prime) (hl : 17 ≤ r) (hu : r ≤ 37)
    (c : ℕ) (hc : c=5 ∨ c=6) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p ∧ p ≠ r)
    (hs : S.card ≤ c) (hsmall : S.Nonempty → ∃ p ∈ S, p ≤ 100)
    (hdef : ∀ T ⊆ S, 56*(∏ p ∈ T, (p+1)) < 65*(∏ p ∈ T, p))
    (hlim : ∀ p ∈ S, (∏ v ∈ S, v) * p^(c-S.card) ≤ limit c) :
    Dense (r * ∏ p ∈ S, p) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let p := S.max' h
      have hpm : p ∈ S := S.max'_mem h
      let T := S.erase p
      have ht : T ⊆ S := erase_subset _ _
      have hcard : T.card+1 = S.card := card_erase_add_one hpm
      let X := ∏ v ∈ T, v
      have hx : p*X = ∏ v ∈ S, v := mul_prod_erase S (fun r => r) hpm
      have hs' : T.Nonempty → ∃ q ∈ T, q ≤ 100 := by
        intro hT
        obtain ⟨q,hq,hq'⟩ := hsmall h
        by_cases he : q = p
        · obtain ⟨u,hu⟩ := hT
          exact ⟨u,hu,(S.le_max' u (ht hu)).trans (by change p ≤ 100;omega)⟩
        exact ⟨q,mem_erase.mpr ⟨he,hq⟩,hq'⟩
      have hd : Dense (r*X) := by
        refine ih T (erase_ssubset hpm) (fun q h => hp q (ht h)) (by omega) hs'
          (fun U hU => hdef U (hU.trans ht)) ?_
        intro v hv
        rw [show c-T.card = c-S.card+1 by omega,pow_succ',← mul_assoc]
        have hg : X*v ≤ ∏ w ∈ S, w := by
          rw [← hx,mul_comm X]
          exact Nat.mul_le_mul_right _ (S.le_max' v (ht hv))
        exact (Nat.mul_le_mul_right _ hg).trans (hlim v (ht hv))
      have hstep : p ≤ 200*X := by
        by_cases ht0 : T.Nonempty
        · by_contra! hlarge
          have hlb : (radius T.card)^T.card ≤ X :=
            prefix_bound T (by omega) (fun q h => ⟨(hp q (ht h)).1,(hp q (ht h)).2.1⟩)
              (hdef T ht)
          have hhi := hlim p hpm
          rw [← hx,mul_comm p X,mul_assoc,← pow_succ',show c-S.card+1 = c-T.card by omega] at hhi
          have htst : ∀ j : Fin 7, j.val = 5 ∨ j.val = 6 →
              ∀ i : Fin 6, 0 < i.val → i.val < j.val →
              let L := (radius i.val)^i.val
              limit j.val < L * (200*L)^(j.val-i.val) := by decide +kernel
          have htn : 0 < T.card := card_pos.mpr ht0
          have bad : limit c < (radius T.card)^T.card *
              (200*((radius T.card)^T.card))^(c-T.card) :=
            htst ⟨c,by omega⟩ hc ⟨T.card,by omega⟩ htn (by change T.card < c;omega)
          exact (not_lt_of_ge ((Nat.mul_le_mul hlb (Nat.pow_le_pow_left
            (by omega : 200*((radius T.card)^T.card) ≤ p) _)).trans hhi)) bad
        have hte := not_nonempty_iff_eq_empty.mp ht0
        obtain ⟨q,hq,hq'⟩ := hsmall h
        have he : q = p := by
          by_contra hh
          exact ht0 ⟨q,mem_erase.mpr ⟨hh,hq⟩⟩
        rw [show X=1 by unfold X; rw [hte,prod_empty]]
        omega
      obtain ⟨hpp,hp17,hne⟩ := hp p hpm
      have hfree : ¬ p ∣ 195*(r*X) := by
        refine hpp.coprime_iff_not_dvd.mp ?_
        apply Nat.Coprime.mul_right (hpp.coprime_iff_not_dvd.mpr (free195 hpp hp17))
        apply Nat.Coprime.mul_right ((Nat.coprime_primes hpp hr).mpr hne)
        apply Nat.Coprime.prod_right
        exact fun v hv => (Nat.coprime_primes hpp (hp v (ht hv)).1).mpr (Ne.symm (mem_erase.mp hv).1)
      rw [← hx,show r*(p*X) = r*X*p by ring]
      intro t ht' h2 h5
      have hrx := Nat.mul_le_mul_right X hl
      have hp0 := hpp.pos
      have hx0 : 0 < X := prod_pos (fun q h => (hp q (ht h)).1.pos)
      by_cases ht0 : t ≤ 24*(r*X)
      · have hh := mix hfree hp0 (hd t ht0 h2 h5) (zeroR (195*(r*X)))
        simpa only [mul_zero,add_zero,mul_assoc] using hh
      let w := (t-6)%p+6
      let y := (t-6)/p
      have ho : 6 ≤ w ∧ w < p+6 := by
        unfold w;have := Nat.mod_lt (t-6) hp0;omega
      have he : w+p*y=t := by
        unfold w y
        have := Nat.mod_add_div (t-6) p
        omega
      have hy : y ≤ 24*(r*X) := by
        apply Nat.le_of_mul_le_mul_left _ hp0
        rw [show p*(24*(r*X)) = 24*(r*X*p) by ring]
        omega
      by_cases hg : y=2 ∨ y=5
      · have hA := hd (w+p) (by omega) (by omega) (by omega)
        have hB := hd (y-1) (by omega) (by omega) (by omega)
        have hh := mix hfree hp0 hA hB
        have heq : w+p+p*(y-1)=t := by
          rw [add_assoc, add_comm p, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ y)]
          omega
        rwa [heq,mul_assoc 195] at hh
      have hh := mix hfree hp0 (hd w (by omega) (by omega) (by omega))
        (hd y hy (by omega) (by omega))
      rwa [he,mul_assoc 195] at hh
    · rw [not_nonempty_iff_eq_empty.mp h,prod_empty,mul_one]
      exact start r hr hl hu

private lemma lift_digits {M k : ℕ} (hd : Dense M) (hk : 0 < k)
    (dig : ∀ p : ℕ, p.Prime → p ∣ k → Digits M p) : Dense (M*k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · rwa [h1,mul_one]
    let p := k.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hdv : p ∣ k := Nat.minFac_dvd k
    obtain ⟨q,hq⟩ := hdv
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos (by rw [hq];exact dvd_mul_left q p) hk
    have hqk : q < k := by rw [hq]; exact lt_mul_of_one_lt_left hq0 hp.one_lt
    have hd' := ih q hqk hq0 (fun r hr h => dig _ hr (h.trans (by rw [hq];exact dvd_mul_left q p)))
    have hres := reattach hp.pos hq0 hd' (dig p hp (Nat.minFac_dvd k))
    rwa [mul_assoc,mul_comm q p,← hq] at hres

private lemma residue6 (p t : ℕ) (hp : 0 < p) :
    ∃ a : ℕ, 6 ≤ a ∧ a < p+6 ∧ a ≡ t [MOD p] := by
  have h0 : 6 ≤ t+6*p := by omega
  refine ⟨(t+6*p-6)%p+6,by omega,by have := Nat.mod_lt (t+6*p-6) hp;omega,?_⟩
  have h := (Nat.mod_modEq (t+6*p-6) p).add_right 6
  rw [Nat.sub_add_cancel h0] at h
  have he : 6*p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  exact h.trans (by simpa using he.add_left t)

set_option maxHeartbeats 800000 in
private lemma extend (r s : ℕ) (hr : r.Prime) (hl : 17 ≤ r) (hu : r ≤ 37)
    (S : Finset ℕ) (hc : S.card = 6)
    (hp : ∀ p ∈ S, p.Prime ∧ 17 ≤ p ∧ p ≠ r)
    (hs : s ∈ S) (hsu : s ≤ 100)
    (hdef : ∀ T ⊆ S, 56*(∏ p ∈ T, (p+1)) < 65*(∏ p ∈ T, p))
    (k : ℕ) (hk : 0 < k) (hmem : ∀ p : ℕ, p.Prime → p ∣ k → p = 13 ∨ p = r ∨ p ∈ S)
    (hn : 195*(r*(∏ p ∈ S, p))*k < 10^21) :
    Dense (r*(∏ p ∈ S, p)*k) := by
  let X := ∏ p ∈ S, p
  have hx : 0 < X := prod_pos (fun p h => (hp p h).1.pos)
  have hm : 0 < r*X := Nat.mul_pos hr.pos hx
  have hu' := Nat.mul_le_mul_right X hl
  have hle := Nat.le_mul_of_pos_right (195*(r*X)) hk
  change 195*(r*X)*k < 10^21 at hn
  have hstart := fill r hr hl hu 6 (.inr rfl) S hp hc.le (fun _ => ⟨s,hs,hsu⟩) hdef (by
    intro p _
    rw [hc,Nat.sub_self,pow_zero,mul_one,show limit 6 = 302000000000000000 by decide]
    change X ≤ _
    omega)
  refine lift_digits hstart hk ?_
  intro p hpr hdv
  obtain ⟨hsp,hs17,hsr⟩ := hp s hs
  have hsx : r*s ∣ r*X := Nat.mul_dvd_mul_left _ (dvd_prod_of_mem _ hs)
  rcases hmem p hpr hdv with h | h | h
  · subst p; exact thirteen_digits hr hsp hl hs17 hsr hsx hm
  · subst p; exact second_digits hr hsp hl hu hs17 hsr hsx hm
  obtain ⟨_,hpl,hne⟩ := hp p h
  by_cases hpu : p ≤ 200
  · intro t
    obtain ⟨w,hw,hw',hc'⟩ := residue6 p t hpr.pos
    have hbound := Nat.le_of_dvd hm hsx
    have hrb := Nat.mul_le_mul_left r hs17
    refine ⟨195*r,w,Nat.mul_dvd_mul_left _ (dvd_mul_right r X),?_,start r hr hl hu _
      (by omega) (by omega) (by omega),by change _ ≤ 24*(r*X);omega,hc'⟩
    rw [hpr.dvd_mul]
    exact not_or.mpr ⟨free195 hpr hpl,hpr.coprime_iff_not_dvd.mp
      ((Nat.coprime_primes hpr hr).mpr hne)⟩
  let T := S.erase p
  have ht : T ⊆ S := erase_subset _ _
  have hcard : T.card = 5 := by have hi : T.card+1=6 := (card_erase_add_one h).trans hc;omega
  let Y := ∏ v ∈ T, v
  have hy : p*Y = X := mul_prod_erase S (fun v => v) h
  have hyt : Y ∣ X := by rw [← hy];exact dvd_mul_left Y p
  have hy0 : 0 < Y := Nat.pos_of_dvd_of_pos hyt hx
  have hbig : 195*(17*Y)*200^2 < 10^21 := by
    apply lt_of_le_of_lt _ hn
    rw [← hy,show 195*(17*Y)*200^2 = 195*(17*(200*Y))*200 by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul hl
      (Nat.mul_le_mul_right Y (by omega)))) (le_trans (by omega) (Nat.le_of_dvd hk hdv))
  have hs' : s ∈ T := mem_erase.mpr ⟨by omega,hs⟩
  have hdy := fill r hr hl hu 5 (.inl rfl) T (fun v hv => hp v (ht hv)) hcard.le
    (fun _ => ⟨s,hs',hsu⟩) (fun U hU => hdef U (hU.trans ht)) (by
      intro v _
      rw [hcard,Nat.sub_self,pow_zero,mul_one,show limit 5 = 8000000000000 by decide]
      change Y ≤ _
      omega)
  have hfree : ¬p ∣ 195*(r*Y) := by
    refine hpr.coprime_iff_not_dvd.mp ?_
    apply Nat.Coprime.mul_right (hpr.coprime_iff_not_dvd.mpr (free195 hpr hpl))
    apply Nat.Coprime.mul_right ((Nat.coprime_primes hpr hr).mpr hne)
    apply Nat.Coprime.prod_right
    exact fun v hv => (Nat.coprime_primes hpr (hp v (ht hv)).1).mpr (Ne.symm (mem_erase.mp hv).1)
  have hstep : 7*p+6 ≤ 24*(r*Y) := by
    by_contra! he
    have hlow := prefix_bound T hcard.le (fun v hv =>
      ⟨(hp v (ht hv)).1,(hp v (ht hv)).2.1⟩) (hdef T ht)
    rw [hcard,show radius 5 = 33 by rfl] at hlow
    have hyl : 33^5 ≤ Y := hlow
    have hpl := Nat.mul_le_mul_right Y hl
    rw [← hy, show r*(p*Y) = p*(r*Y) by ring] at hle hn
    have hh := Nat.mul_le_mul (by omega : 2000000000 ≤ p) (by omega : 17*33^5 ≤ r*Y)
    have hpk := Nat.le_of_dvd hk hdv
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul_left 195 hh) (by omega : 4 ≤ k)
    omega
  intro t
  obtain ⟨w,hw,hw',hc'⟩ := residue6 p t hpr.pos
  have := Nat.le_of_dvd hx hyt
  have := Nat.mul_le_mul_left r this
  exact ⟨195*(r*Y),w,Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hyt),
    hfree,hdy _ (by change _ ≤ 24*(r*Y);omega) (by omega) (by omega),
    by change _ ≤ 24*(r*X);omega,hc'⟩

-- Bound σ(n)/n with a fixed contribution at 3 and 5 and a baseline (q+1)/q.
private def upper (q p : ℕ) := (if p = 3 ∨ p = 5 then p+1 else p) * q
private def lower (q p : ℕ) := (if p = 3 ∨ p = 5 then p else p-1) * (q+1)

private lemma geom (q p a : ℕ) (hp : q+1 ≤ p) :
    q * (∑ i ∈ range (a+1), p^i) ≤ (q+1)*p^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, mul_add, add_mul, one_mul, pow_succ]
    have hh := Nat.mul_le_mul_right (p^a) hp
    rw [mul_comm p] at hh
    omega

private lemma single_power {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : p ∣ n) (he : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have hlt : ¬2 ≤ n.factorization p := fun h => he ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  have := hp.factorization_pos_of_dvd hn hd
  omega

private lemma sparse {n : ℕ} (hn : 0 < n) (ha : n.Abundant)
    (hc : n.primeFactors.card = 10)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (L : Finset ℕ) (q : ℕ)
    (pad : ∀ p ∈ L, lower q p ≤ upper q p)
    (num : (∏ p ∈ L, upper q p)*(q+1)^10 < 2*((∏ p ∈ L, lower q p)*q^10))
    (hs : ∀ p ∈ n.primeFactors, p ∉ L → q+1 ≤ p) : False := by
  have bound (p : ℕ) (h : p ∈ n.primeFactors) :
      (if p ∈ L then lower q p else 1) * (q * (∑ i ∈ range (n.factorization p + 1), p^i)) ≤
      (if p ∈ L then upper q p else 1) * ((q+1) * p^(n.factorization p)) := by
    have hp := Nat.prime_of_mem_primeFactors h
    by_cases hsmall : p ∈ L
    · rw [if_pos hsmall,if_pos hsmall,upper,lower]
      by_cases he : p = 3 ∨ p = 5
      · rw [if_pos he,if_pos he]
        rcases he with rfl | rfl
        · rw [h3, sum_range_succ, sum_range_one]; exact le_of_eq (by ring)
        · rw [h5, sum_range_succ, sum_range_one]; exact le_of_eq (by ring)
      rw [if_neg he,if_neg he]
      have hlo := hp.two_le
      have hr := geom (p-1) p (n.factorization p) (by omega)
      rw [show p-1+1 = p by omega] at hr
      calc
        _ = (q*(q+1))*((p-1)*(∑ i ∈ range (n.factorization p+1),p^i)) := by ring
        _ ≤ (q*(q+1))*(p*p^(n.factorization p)) := Nat.mul_le_mul_left _ hr
        _ = _ := by ring
    rw [if_neg hsmall,if_neg hsmall,one_mul,one_mul]
    exact geom _ _ _ (hs p h hsmall)
  have hh := prod_le_prod (s:=n.primeFactors) (fun _ _ => Nat.zero_le _) bound
  simp only [prod_mul_distrib,prod_const,hc] at hh
  have hpow : (∏ p ∈ n.primeFactors, p^(n.factorization p)) = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  rw [hpow, ← Nat.sum_divisors hn.ne', prod_ite_mem,prod_ite_mem] at hh
  have hsub : n.primeFactors ∩ L ⊆ L := inter_subset_right
  have hd : (∏ p ∈ L \ (n.primeFactors ∩ L), lower q p) ≤
      (∏ p ∈ L \ (n.primeFactors ∩ L), upper q p) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => pad p (mem_sdiff.mp hp).1)
  have hfinal := Nat.mul_le_mul hd hh
  rw [← mul_assoc, ← mul_assoc _ _ ((q+1)^10*n), prod_sdiff hsub, prod_sdiff hsub,
      ← mul_assoc, ← mul_assoc _ _ n] at hfinal
  have hsigma := Nat.abundant_iff_sum_divisors.mp ha
  have hlo := Nat.mul_le_mul_left ((∏ p ∈ L, lower q p)*q^10) hsigma.le
  have hh' := hlo.trans hfinal
  rw [← mul_assoc,mul_comm _ 2] at hh'
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right num hn)) hh'

private lemma next_primes {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card = 10)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1) (h7 : ¬7 ∣ n) (h11 : ¬11 ∣ n) :
    ∃ r ∈ n.primeFactors, 17 ≤ r ∧ r ≤ 37 ∧
      ∃ s ∈ n.primeFactors, 17 ≤ s ∧ s ≤ 100 ∧ s ≠ r := by
  have h2 := ho.not_two_dvd_nat
  have hex : ∃ r ∈ n.primeFactors, 17 ≤ r ∧ r ≤ 37 := by
    by_contra! h
    apply sparse ho.pos ha hc h3 h5 {3,5,13,41,43,47,53,59,61} 66 (by decide) (by decide)
    intro p hp he
    by_contra! hlt
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have cases : ∀ i : Fin 67, i.val.Prime → i.val ∉ ({3,5,13,41,43,47,53,59,61} : Finset ℕ) →
        i.val = 2 ∨ i.val = 7 ∨ i.val = 11 ∨ (17 ≤ i.val ∧ i.val ≤ 37) := by decide +kernel
    have hs := cases ⟨p,hlt⟩ pr he
    simp only at hs
    rcases hs with rfl | rfl | rfl | ⟨hl,hu⟩
    · exact h2 dv
    · exact h7 dv
    · exact h11 dv
    exact (not_lt_of_ge hu) (h p hp hl)
  obtain ⟨r,hr,hl,hu⟩ := hex
  refine ⟨r,hr,hl,hu,?_⟩
  by_contra! h
  have ok : ∀ t : Fin 38, 17 ≤ t.val →
      (∀ p ∈ ({3,5,13,t.val} : Finset ℕ), lower 100 p ≤ upper 100 p) ∧
      (∏ p ∈ ({3,5,13,t.val} : Finset ℕ), upper 100 p)*101^10 <
        2*((∏ p ∈ ({3,5,13,t.val} : Finset ℕ), lower 100 p)*100^10) := by decide +kernel
  obtain ⟨hp,hd⟩ := ok ⟨r,by omega⟩ hl
  apply sparse ho.pos ha hc h3 h5 {3,5,13,r} 100 hp hd
  intro p hm he
  by_contra! hlt
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hm
  have hlow : 17 ≤ p := by
    by_contra! ht
    have cases : ∀ i : Fin 17, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨
        i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide
    have hcase := cases ⟨p,ht⟩ pr
    simp only at hcase
    simp at he
    rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | omega
  have eq := h p hm hlow (by omega)
  exact he (by simp [eq])

private lemma excess (hI : H1) (hII : H2) (hIII : H3) (hIV : H4)
    {n z : ℕ} (hcap : n < 10^21) (ho : Odd n) (hc : n.primeFactors.card = 10)
    (h7 : ¬7 ∣ n) (h11 : ¬11 ∣ n) (hz : 0 < z) (hn : n = 195*z)
    (ha : n.Abundant) (h9 : ¬9 ∣ n) (h25 : ¬ 25 ∣ n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) (hd : Dense z) : n.Pseudoperfect := by
  let u := 13*z
  have hu : 0 < u := by unfold u;positivity
  have hn' : n = 15*u := by unfold u;rw [hn];ring
  have c3 : Nat.Coprime 3 u := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    apply h9
    rw [hn']
    exact Nat.mul_dvd_mul (by decide : 3 ∣ 15) h
  have c5 : Nat.Coprime 5 u := by
    apply Nat.prime_five.coprime_iff_not_dvd.mpr
    intro h
    apply h25
    rw [hn']
    exact Nat.mul_dvd_mul (by decide : 5 ∣ 15) h
  have s3 : sigma 1 3 = 4 := by
    simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) Nat.prime_three
  have s5 : sigma 1 5 = 6 := by
    simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) Nat.prime_five
  have s15 : sigma 1 15 = 24 := by
    rw [show 15 = 3*5 by decide,isMultiplicative_sigma.map_mul_of_coprime
      (by decide : Nat.Coprime 3 5),s3,s5]
    decide
  have hs : sigma 1 n = 24*sigma 1 u := by
    rw [hn', isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 15 u from c3.mul_left c5),s15]
  have hdef' := hdef (5*u) (Nat.mem_properDivisors.mpr
    ⟨by rw [hn'];exact Nat.mul_dvd_mul_right (by decide : 5 ∣ 15) _,by omega⟩)
  have hlim : 6*sigma 1 u < 2*(5*u) := by
    rw [← s5,← isMultiplicative_sigma.map_mul_of_coprime c5,sigma_one_apply,
      Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
    exact Nat.add_lt_add_right hdef' _
  have hab : 2*n < sigma 1 n := by rw [sigma_one_apply];exact Nat.abundant_iff_sum_divisors.mp ha
  let t := 4*sigma 1 u - 5*u
  have he : 6*t = sigma 1 n - 2*n := by unfold t;omega
  have hdiv : u ∣ n := by rw [hn'];exact dvd_mul_left _ _
  have huo : Odd u := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    exact fun h => ho.not_two_dvd_nat (h.trans hdiv)
  have h2 : t ≠ 2 := by obtain ⟨k,hk⟩ := huo;unfold t;omega
  have hrep : R (195*z) t := by
    by_cases eq : t = 5
    case neg => exact hd t (by omega) h2 eq
    rw [eq]
    have ha' : 4*sigma 1 u = 5*u+5 := by unfold t at eq;omega
    have hc3 := Nat.prime_three.coprime_iff_not_dvd.mp c3
    have hc5 := Nat.prime_five.coprime_iff_not_dvd.mp c5
    have hc7 : ¬ 7 ∣ u := fun h => h7 (h.trans hdiv)
    have hc11 : ¬ 11 ∣ u := fun h => h11 (h.trans hdiv)
    have hc13 : 13 ∣ u := dvd_mul_right _ _
    have hc' : u.primeFactors.card = 8 := by
      have hm3 : 3 ∉ u.primeFactors := fun h => hc3 (Nat.dvd_of_mem_primeFactors h)
      have hm5 : 5 ∉ u.primeFactors := fun h => hc5 (Nat.dvd_of_mem_primeFactors h)
      rw [hn', Nat.primeFactors_mul (by decide) hu.ne',show Nat.primeFactors 15 = {3,5} by
        rw [show 15 = 3*5 by decide,Nat.primeFactors_mul (by decide) (by decide),
            Nat.prime_three.primeFactors,Nat.prime_five.primeFactors,singleton_union],
        insert_union,singleton_union,card_insert_of_notMem (by simp [hm3]),
        card_insert_of_notMem hm5] at hc
      omega
    have hcap' : 15*u < 10^21 := hn' ▸ hcap
    by_cases h17 : 17 ∣ u
    · rw [show 195*z = 15*u by unfold u;ring]
      refine ⟨{13,17},?_,by decide⟩
      intro d hd
      simp at hd
      rcases hd with rfl|rfl
      · exact hc13.trans (dvd_mul_left _ _)
      · exact h17.trans (dvd_mul_left _ _)
    by_cases h29 : 29 ∣ u
    · rw [show 195*z = 15*u by unfold u;ring]
      refine ⟨{1,29},?_,by decide⟩
      intro d hd
      simp at hd
      rcases hd with rfl|rfl
      · exact one_dvd _
      · exact h29.trans (dvd_mul_left _ _)
    exfalso
    have core (h : 4*sigma 1 u ≠ 5*u+5) : False := h ha'
    by_cases h169 : 169 ∣ u
    · by_cases h2197 : 2197 ∣ u
      · exact core (hIV u hcap' huo hc' hc3 hc5 hc7 hc11 h17 h29 hc13 h2197)
      exact core (hIII u hcap' huo hc' hc3 hc5 hc7 hc11 h17 h29 hc13 h169 h2197)
    by_cases h19 : 19 ∣ u
    · exact core (hI u hcap' huo hc' hc3 hc5 hc7 hc11 h17 h29 hc13 h169 h19)
    exact core (hII u hcap' huo hc' hc3 hc5 hc7 hc11 h17 h29 hc13 h169 h19)
  obtain ⟨v,hv,hsv⟩ := hrep
  apply pseudoperfect_of_excess_subset (t:=v) ha _ (hsv.trans he)
  intro d hm
  have hde : d ≤ 6*t := by
    rw [← hsv]
    exact single_le_sum (f:=fun r => r) (fun _ _ => Nat.zero_le _) hm
  exact Nat.mem_properDivisors.mpr ⟨(hv d hm).trans (dvd_of_eq hn.symm),by omega⟩

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro hI hII hIII hIV n hn ho ha hdef h3 hcard h9 h5 h7 h25 h11 h13 hf5
  have hn0 := ho.pos
  have hf3 := single_power Nat.prime_three hn0.ne' h3 h9
  obtain ⟨r,hr,hr17,hr37,s,hs,hs17,hs100,hsr⟩ := next_primes ho ha hcard hf3 hf5 h7 h11
  have hpr := Nat.prime_of_mem_primeFactors hr
  let A : Finset ℕ := {3,5,13,r}
  have hA : A ⊆ n.primeFactors := by
    intro p hp
    simp [A] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide,h5,hn0.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide,h13,hn0.ne'⟩
    · exact hr
  let S := n.primeFactors \ A
  have hc : S.card = 6 := by
    have he : A.card = 4 := by
      unfold A
      rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
          card_insert_of_notMem (by simp;omega),card_singleton]
    unfold S
    rw [card_sdiff_of_subset hA,hcard,he]
  have hs' : s ∈ S := mem_sdiff.mpr ⟨hs,by simp [A];omega⟩
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 17 ≤ p ∧ p ≠ r := by
    obtain ⟨hm,he⟩ := mem_sdiff.mp h
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hm
    simp [A] at he
    refine ⟨pr,?_,by omega⟩
    by_contra! ht
    have cases : ∀ i : Fin 17, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨
        i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide
    have hcase := cases ⟨p,ht⟩ pr
    simp only at hcase
    have h2 := ho.not_two_dvd_nat
    rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | omega
  let X := ∏ p ∈ S, p
  have hx : 0 < X := prod_pos (fun p h => (hp p h).1.pos)
  have hdiv : X ∣ n := dvd_trans
    (prod_dvd_prod_of_subset S n.primeFactors _ sdiff_subset) (Nat.prod_primeFactors_dvd n)
  have h195 : 195 ∣ n := (by decide : Nat.Coprime 15 13).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5) h13
  have c195 : Nat.Coprime 195 X := by
    apply Nat.Coprime.prod_right
    exact fun p h => ((hp p h).1.coprime_iff_not_dvd.mpr
      (free195 (hp p h).1 (hp p h).2.1)).symm
  have cr : Nat.Coprime r X := by
    apply Nat.Coprime.prod_right
    exact fun p h => (Nat.coprime_primes hpr (hp p h).1).mpr (Ne.symm (hp p h).2.2)
  have hcx : Nat.Coprime 195 (r*X) :=
    ((hpr.coprime_iff_not_dvd.mpr (free195 hpr hr17)).symm).mul_right c195
  obtain ⟨k,hk⟩ := hcx.mul_dvd_of_dvd_of_dvd h195
    (cr.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hr) hdiv)
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (Dvd.intro_left _ hk.symm) hn0
  have hm (p : ℕ) (hpr : p.Prime) (hpk : p ∣ k) : p = 13 ∨ p = r ∨ p ∈ S := by
    have h3' : p ≠ 3 := by
      rintro rfl
      apply h9
      rw [hk]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 3 ∣ 195) _) hpk
    have h5' : p ≠ 5 := by
      rintro rfl
      apply h25
      rw [hk]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 5 ∣ 195) _) hpk
    by_cases h13' : p = 13
    · exact .inl h13'
    by_cases hr' : p = r
    · exact .inr (.inl hr')
    exact .inr (.inr (mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hpr,hpk.trans (by rw [hk];exact dvd_mul_left _ _),hn0.ne'⟩,by simp [A,h13',hr',h3',h5']⟩))
  have hprefix (T : Finset ℕ) (ht : T ⊆ S) :
      56*(∏ p ∈ T, (p+1)) < 65*(∏ p ∈ T, p) := by
    let Y := ∏ p ∈ T, p
    have hdv : Y ∣ X := prod_dvd_prod_of_subset T S _ ht
    have hc : Nat.Coprime 195 Y := Nat.Coprime.of_dvd_right hdv c195
    have hyx := Nat.le_of_dvd hx hdv
    have hle := Nat.le_mul_of_pos_right (195*(r*X)) hk0
    have hrl := Nat.mul_le_mul_right X hr17
    have hd : 195*Y ∣ n := Nat.mul_dvd_mul (dvd_refl 195) hdv |>.trans
      ((Nat.mul_dvd_mul_left 195 (dvd_mul_left X r)).trans ⟨k,hk⟩)
    have hd' := hdef _ (Nat.mem_properDivisors.mpr ⟨hd,by omega⟩)
    have hsig : sigma 1 (195*Y) < 2*(195*Y) := by
      rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
      exact Nat.add_lt_add_right hd' _
    have hsy : sigma 1 Y = ∏ p ∈ T, (p+1) := by
      unfold Y
      rw [isMultiplicative_sigma.map_prod_of_prime T (fun p h => (hp p (ht h)).1)]
      apply prod_congr rfl
      intro p h
      simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (hp p (ht h)).1
    have hs195 : sigma 1 195 = 336 := by
      have hprime {p : ℕ} (h : p.Prime) : sigma 1 p = p+1 := by
        simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) h
      rw [show 195 = 15*13 by decide, isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 15 13),
        show 15 = 3*5 by decide,
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 5),
        hprime Nat.prime_three,hprime Nat.prime_five,hprime (by decide : Nat.Prime 13)]
      decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,hs195,hsy] at hsig
    change _ < 65*Y
    omega
  have dens := extend r s hpr hr17 hr37 S hc hp hs' hs100 hprefix k hk0 hm
    (by rw [← hk];exact hn)
  exact excess hI hII hIII hIV hn ho hcard h7 h11 (Nat.mul_pos (Nat.mul_pos hpr.pos hx) hk0)
    (by rw [hk,mul_assoc 195]) ha h9 h25 hdef dens

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2
