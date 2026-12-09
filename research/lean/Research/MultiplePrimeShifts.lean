import Research.FixedBaseSolutionDensity
import Research.PrimorialShiftCutoffs
import Research.LeastProgressionCutoffsEightNine

/-!
# Distinct prime shifts in a single progression

Each available offset can be removed by one prescribed fresh prime. A cutoff
valid at a larger prime-factor budget consequently guarantees several
different offsets in every class at a smaller budget. Each can be the only
prime shift in the prefix on a set of starts with divergent reciprocal sum.
-/

namespace PrimeShiftCover
open Finset

/-- In a class with fewer prime factors than the tested budget, count the
distinct offsets still coprime to its modulus. -/
theorem many_available {T : Finset ℕ} {r s d a : ℕ} (hd : 0 < d)
    (budget : d.primeFactors.card + s ≤ r)
    (escape : ∀ m b : ℕ, 0 < m → m.primeFactors.card ≤ r →
      ∃ t ∈ T, (b+t).Coprime m) :
    s < (T.filter fun t => (a+t).Coprime d).card := by
  classical
  by_contra! few
  let f := fun i => Nat.nth Nat.Prime (d+i+1)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have inj : Function.Injective f := fun i j e => by
    have := mono.injective e
    omega
  let P := (range s).image f
  have size : P.card = s := by simp [P,card_image_of_injective _ inj]
  have fresh (p : ℕ) (hp : p ∈ P) : p.Prime ∧ ¬p ∣ d := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    have large : d+i+1 ≤ f i := mono.id_le _
    exact ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,Nat.not_dvd_of_pos_of_lt hd (by omega)⟩
  obtain ⟨b,_,_,blocked⟩ := extend_with_prescribed_primes T id d a hd P fresh (by simpa only [size, id_eq] using few)
  let D := ∏ p ∈ P, p
  have hD : 0 < D := prod_pos fun p hp => (fresh p hp).1.pos
  have bound : (d*D).primeFactors.card ≤ r := by
    rw [Nat.primeFactors_mul hd.ne' hD.ne',show D.primeFactors = P from Nat.primeFactors_prod (fun p hp => (fresh p hp).1)]
    exact (card_union_le _ _).trans (by simpa only [size] using budget)
  obtain ⟨t,ht,hfree⟩ := escape (d*D) b (Nat.mul_pos hd hD) bound
  exact blocked t ht hfree

-- The CRT construction and translated harmonic sum are adapted from the
-- A066818 reduction at commit ef5fea3583ec2e65eee00eae41421942aa9926b0.
/-- Choose a progression on which each listed translate has many distinct large
prime divisors, leaving the translate by t coprime to the modulus. -/
private theorem force_shift_factors (S : Finset ℕ) (t R B : ℕ) (ht : t ∉ S)
    {a d : ℕ} (hd : 0 < d) (ha : (a+t).Coprime d) :
    ∃ D c : ℕ, 0 < D ∧ (c+t).Coprime D ∧ ∀ n > 0, n ≡ c [MOD D] →
      n ≡ a [MOD d] ∧ ∀ h ∈ S, R ≤ ((n+h).primeFactors.filter (B < ·)).card := by
  classical
  have extend (m b h bound : ℕ) (hm : 0 < m) (hb : (b+t).Coprime m) (hne : h ≠ t) :
      ∃ q u : ℕ, bound < q ∧ q.Prime ∧ (u+t).Coprime (m*q) ∧
        ∀ n, n ≡ u [MOD m*q] → n ≡ b [MOD m] ∧ q ∣ n+h := by
    obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (bound+m+h+t+1)
    have hm' : m.Coprime q := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hm (by omega))).symm
    obtain ⟨u, hu, hv⟩ := Nat.chineseRemainder hm' b (q-h)
    have hz : u+h ≡ 0 [MOD q] := by
      have e := hv.add_right h
      rw [Nat.sub_add_cancel (by omega : h ≤ q)] at e
      exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q))
    have hqt : (u+t).Coprime q := by
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro dvt
      have he := (Nat.ModEq.rfl (n := q) (a := u)).add_left_cancel
        (hz.trans (Nat.modEq_zero_iff_dvd.mpr dvt).symm)
      exact hne (he.eq_of_lt_of_lt (by omega) (by omega))
    refine ⟨q, u, by omega, hp, (show (u+t).Coprime m from (hu.add_right t).gcd_eq.trans hb).mul_right hqt, ?_⟩
    intro n hn
    exact ⟨(hn.of_mul_right q).trans hu, Nat.modEq_zero_iff_dvd.mp
      (((hn.of_mul_left m).add_right h).trans hz)⟩
  have one (h : ℕ) (hne : h ≠ t) (m b : ℕ) (hm : 0 < m) (hb : (b+t).Coprime m) :
      ∃ D c : ℕ, 0 < D ∧ (c+t).Coprime D ∧ (∀ n, n ≡ c [MOD D] → n ≡ b [MOD m]) ∧
        ∃ Q : Finset ℕ, Q.card = R ∧ ∀ q ∈ Q, B < q ∧ q.Prime ∧
          ∀ n, n ≡ c [MOD D] → q ∣ n+h := by
    induction R with
    | zero => exact ⟨m,b,hm,hb,fun _ e => e,∅,rfl,by simp⟩
    | succ R ih =>
      obtain ⟨D,c,hD,hc,old,Q,hcard,hQ⟩ := ih
      obtain ⟨q,u,hq,hp,hunit,ext⟩ := extend D c h (max B (Q.sup id)) hD hc hne
      have fresh : q ∉ Q := by
        intro hmem
        have le : q ≤ Q.sup id := Finset.le_sup (f := id) hmem
        omega
      refine ⟨D*q,u,Nat.mul_pos hD hp.pos,hunit,fun n hn => old n (ext n hn).1,
        insert q Q,by simp [fresh,hcard],?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨by omega,hp,fun n hn => (ext n hn).2⟩
      · obtain ⟨hzB,hzp,hzd⟩ := hQ z hz
        exact ⟨hzB,hzp,fun n hn => hzd n (ext n hn).1⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨d,a,hd,ha,fun n _ hn => ⟨hn,by simp⟩⟩
  | @insert h S hnot ih =>
    obtain ⟨m,b,hm,hb,old⟩ := ih (fun e => ht (Finset.mem_insert_of_mem e))
    obtain ⟨D,c,hD,hc,ext,Q,hcard,hQ⟩ := one h
      (fun e => ht (e ▸ Finset.mem_insert_self h S)) m b hm hb
    refine ⟨D,c,hD,hc,?_⟩
    intro n hn he
    obtain ⟨hr,hprev⟩ := old n hn (ext n he)
    refine ⟨hr,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [← hcard]
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hB,hp,hdiv⟩ := hQ q hq
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hdiv n he,by omega⟩,hB⟩
    · exact hprev z hz


private theorem composite_of_two_factors {x B : ℕ}
    (h : 2 ≤ (x.primeFactors.filter (B < ·)).card) : ¬ x.Prime := by
  intro hp
  have le := Finset.card_le_card (Finset.filter_subset (B < ·) x.primeFactors)
  have hc : x.primeFactors.card = 1 := by rw [hp.primeFactors, Finset.card_singleton]
  omega


/-- A translated prime progression supplies a divergent reciprocal sum of starts. -/
private theorem reciprocal_starts_of_progression (U : Set ℕ) (t c D : ℕ)
    (hD : 0 < D) (hc : (c+t).Coprime D)
    (hits : ∀ n > 0, n ≡ c [MOD D] → (n+t).Prime → n ∈ U) :
    ¬ Summable (U.indicator fun n : ℕ => (1:ℝ)/n) := by
  classical
  let _ : NeZero D := ⟨hD.ne'⟩
  let g := fun p : ℕ => if p.Prime ∧ (p : ZMod D) = ((c+t : ℕ) : ZMod D) then (1:ℝ)/p else 0
  intro hs
  apply A327468.prime_reciprocals_in_progression ((c+t : ℕ) : ZMod D)
    ((ZMod.isUnit_iff_coprime _ _).mpr hc)
  apply (summable_nat_add_iff (f := g) t).mp
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  dsimp only [g]
  split_ifs with h
  · have hr := ((ZMod.natCast_eq_natCast_iff _ _ D).mp h.2).add_right_cancel' t
    rw [Set.indicator_of_mem (hits n hn hr h.1), Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by exact_mod_cast hn) (by exact_mod_cast Nat.le_add_right n t)
  · rw [norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

/-- Starts in the original residue class where just t gives a prime and
all other shifts have at least R distinct prime factors above B. -/
def isolatedStarts (T : Finset ℕ) (a d t R B : ℕ) : Set ℕ :=
  {n | n ≡ a [MOD d] ∧ (n+t).Prime ∧ ∀ h ∈ T, h ≠ t →
    ¬ (n+h).Prime ∧ R ≤ ((n+h).primeFactors.filter (B < ·)).card}

/-- Each available offset has its own set of isolated starts with divergent
reciprocal sum, even with arbitrarily many large factors at competing shifts. -/
theorem isolatedStarts_diverge (T : Finset ℕ) {a d t : ℕ} (hd : 0 < d)
    (hc : (a+t).Coprime d) (R B : ℕ) :
    ¬ Summable ((isolatedStarts T a d t R B).indicator fun n : ℕ => (1:ℝ)/n) := by
  obtain ⟨D,c,hD,hunit,force⟩ := force_shift_factors (T.erase t) t (max 2 R) B (Finset.notMem_erase t T) hd hc
  apply reciprocal_starts_of_progression _ t c D hD hunit
  intro n hn hr prime
  obtain ⟨orig,all⟩ := force n hn hr
  refine ⟨orig,prime,?_⟩
  intro h hh hne
  have lots := all h (Finset.mem_erase.mpr ⟨hne,hh⟩)
  exact ⟨composite_of_two_factors ((le_max_left _ _).trans lots),(le_max_right _ _).trans lots⟩

theorem isolatedStarts_disjoint {T : Finset ℕ} {a d t u R B : ℕ}
    (ht : t ∈ T) (hne : t ≠ u) :
    Disjoint (isolatedStarts T a d t R B) (isolatedStarts T a d u R B) := by
  apply Set.disjoint_left.mpr
  intro n left right
  exact (right.2.2 t ht hne).1 left.2.1

end PrimeShiftCover

namespace A066818
open Finset

/-- Distinct offsets among the first K positive partial sums. -/
noncomputable def offsetSet (K : ℕ) : Finset ℕ :=
  (range K).image fun i => partialSum (i+1)

/-- A uniform cutoff at budget r survives arbitrary deletions of s distinct
offsets in every class with at most r-s distinct prime factors. -/
theorem many_available_offsets {r K a d s : ℕ} (cutoff : ProgressionCutoff r K)
    (hd : 0 < d) (budget : d.primeFactors.card + s ≤ r) :
    s < ((offsetSet K).filter fun t => (a+t).Coprime d).card := by
  apply PrimeShiftCover.many_available hd budget
  intro m b hm hr
  obtain ⟨j,hj,first⟩ := cutoff m b hm hr
  obtain ⟨hpos,free,_⟩ := (firstAvailableIndex_iff hm).mp first
  refine ⟨partialSum j,mem_image.mpr ⟨j-1,mem_range.mpr (by omega),?_⟩,free⟩
  rw [Nat.sub_add_cancel hpos]

/-- By index 85 every missing prime factor from a budget of nine guarantees
an additional distinct shift attaining primes at arbitrarily large starts. -/
theorem many_recurring_through_85 {a d s : ℕ} (hd : 0 < d) (budget : d.primeFactors.card + s ≤ 9) :
    ∃ U : Finset ℕ, s < U.card ∧ U ⊆ offsetSet 85 ∧ ∀ t ∈ U, ∀ B : ℕ,
      ∃ n > B, n ≡ a [MOD d] ∧ (n+t).Prime := by
  classical
  refine ⟨(offsetSet 85).filter fun t => (a+t).Coprime d,
    many_available_offsets least_cutoff_nine.1 hd budget,filter_subset _ _,?_⟩
  intro t ht B
  obtain ⟨p,hp,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (B+t) hd.ne' (mem_filter.mp ht).2
  have eq : p-t+t=p := Nat.sub_add_cancel (by omega)
  rw [← eq] at cong
  exact ⟨p-t,by omega,cong.add_right_cancel' t,by rwa [eq]⟩

/-- At least s+1 distinct shifts within the first 85 can each be the only
prime shift in that prefix. Their pairwise disjoint sets of starts each have
divergent reciprocal sum. The other shifts can have arbitrarily many distinct
prime factors above any fixed bound. -/
theorem many_isolated_through_85 {a d s : ℕ} (hd : 0 < d) (budget : d.primeFactors.card + s ≤ 9)
    (R B : ℕ) :
    ∃ U : Finset ℕ, s < U.card ∧ U ⊆ offsetSet 85 ∧
      (∀ t ∈ U, ¬ Summable ((PrimeShiftCover.isolatedStarts (offsetSet 85) a d t R B).indicator
        fun n : ℕ => (1:ℝ)/n)) ∧
      (∀ t ∈ U, ∀ u ∈ U, t ≠ u → Disjoint
        (PrimeShiftCover.isolatedStarts (offsetSet 85) a d t R B)
        (PrimeShiftCover.isolatedStarts (offsetSet 85) a d u R B)) := by
  classical
  refine ⟨(offsetSet 85).filter fun t => (a+t).Coprime d,
    many_available_offsets least_cutoff_nine.1 hd budget,filter_subset _ _,?_,?_⟩
  · intro t ht
    exact PrimeShiftCover.isolatedStarts_diverge _ hd (mem_filter.mp ht).2 _ _
  · intro t ht u _ hne
    exact PrimeShiftCover.isolatedStarts_disjoint (mem_filter.mp ht).1 hne

/-- Decreasing the allowed number of prime factors by s lets one remove
the last s indices from any valid uniform cutoff. -/
theorem cutoff_drop {r s K : ℕ} (cutoff : ProgressionCutoff (r+s) K) :
    ProgressionCutoff r (K-s) := by
  apply progressionCutoff_of_escape
  intro d a hd hr
  have many := many_available_offsets (a := a) cutoff hd (Nat.add_le_add_right hr s)
  by_contra! none
  let last := (range s).image fun i => partialSum ((K-s)+i+1)
  have sub : ((offsetSet K).filter fun t => (a+t).Coprime d) ⊆ last := by
    intro t ht
    obtain ⟨member,good⟩ := mem_filter.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp member
    have hi' := mem_range.mp hi
    have after : K-s ≤ i := by
      by_contra! hearly
      exact none (i+1) (by omega) (by omega) good
    refine mem_image.mpr ⟨i-(K-s),mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le after]
  have few : last.card ≤ s := Finset.card_image_le.trans_eq (card_range s)
  exact (not_lt_of_ge ((card_le_card sub).trans few)) many

/-- Any finite uniform cutoff at least nine prime factors must grow by at
least one for each additional prime, starting from the sharp cutoff of 85. -/
theorem cutoff_ge_85_add {s K : ℕ} (cutoff : ProgressionCutoff (9+s) K) :
    85+s ≤ K := by
  have earlier := least_cutoff_nine.2 (cutoff_drop cutoff)
  omega

end A066818

#print axioms PrimeShiftCover.many_available
#print axioms A066818.many_available_offsets
#print axioms A066818.many_recurring_through_85

#print axioms A066818.many_isolated_through_85

#print axioms A066818.cutoff_drop
#print axioms A066818.cutoff_ge_85_add
