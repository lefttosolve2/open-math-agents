import Research.PrimorialShiftCutoffs

/-!
# A finite obstruction test for any collection of prime shifts

A prime outside the prime factors of the pairwise differences can obstruct
at most one distinct shift in a residue class. Counting these singletons
reduces the general obstruction question to a finite test.
-/

namespace PrimeShiftCover
open Finset

/-- Primes that can divide two distinct shifts simultaneously. -/
def collisionPrimes (S : Finset ℕ) : Finset ℕ :=
  S.biUnion fun x => S.biUnion fun y => (x-y).primeFactors

private theorem collision_of_eq {S : Finset ℕ} {p x y : ℕ} (hp : p.Prime)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (h : x ≡ y [MOD p]) : p ∈ collisionPrimes S := by
  have hit (u v : ℕ) (hu : u ∈ S) (hv : v ∈ S) (hlt : v < u) (heq : v ≡ u [MOD p]) :
      p ∈ collisionPrimes S :=
    mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨v,hv,Nat.mem_primeFactors.mpr
      ⟨hp,(Nat.modEq_iff_dvd' hlt.le).mp heq,Nat.sub_ne_zero_of_lt hlt⟩⟩⟩
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact hit y x hy hx hxy h
  · exact hit x y hx hy hyx h.symm

private theorem collision_prime {p : ℕ} {S : Finset ℕ} (hp : p ∈ collisionPrimes S) : p.Prime := by
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hp
  obtain ⟨y,_,hy⟩ := mem_biUnion.mp hx
  exact (Nat.mem_primeFactors.mp hy).1

/-- Search only over divisors formed from collision primes. Every surviving
offset costs one additional prime, regardless of how large those primes are. -/
def obstructionTest (S : Finset ℕ) (r : ℕ) : Bool :=
  (List.range (r+1)).any fun k => decide (∃ P ∈ (collisionPrimes S).powersetCard k,
    let D := ∏ p ∈ P, p
    ∃ a ∈ range D, P.card + (S.filter fun x => (a+x).Coprime D).card ≤ r)

private theorem extra_primes (D t : ℕ) (hd : 0 < D) :
    ∃ P : Finset ℕ, P.card = t ∧ ∀ q ∈ P, q.Prime ∧ ¬ q ∣ D := by
  let f := fun i => Nat.nth Nat.Prime (D+i+1)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have inj : Function.Injective f := fun i j h => by
    have := mono.injective h
    omega
  refine ⟨(range t).image f,by simp [card_image_of_injective _ inj],?_⟩
  intro q h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  have large : D+i+1 ≤ f i := mono.id_le (D+i+1)
  exact ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,
    Nat.not_dvd_of_pos_of_lt hd (by omega)⟩

/-- The test detects exactly the sets that can be obstructed in a progression
whose modulus has at most r distinct prime divisors. -/
theorem obstructionTest_iff (S : Finset ℕ) (r : ℕ) :
    obstructionTest S r = true ↔ ∃ d a : ℕ, 0 < d ∧ d.primeFactors.card ≤ r ∧
      ∀ x ∈ S, ¬ (a+x).Coprime d := by
  classical
  simp only [obstructionTest,List.any_eq_true,List.mem_range,mem_powersetCard,mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,P,⟨hP,_⟩,a,_,hbudget⟩
    let D := ∏ p ∈ P, p
    have pr (p : ℕ) (hp : p ∈ P) := collision_prime (hP hp)
    have hd : 0 < D := prod_pos fun p hp => (pr p hp).pos
    let U := S.filter fun x => (a+x).Coprime D
    obtain ⟨Q,hcard,hQ⟩ := extra_primes D U.card hd
    obtain ⟨b,_,_,kill⟩ := extend_with_prescribed_primes S id D a hd Q hQ (by simp [U,hcard])
    let E := ∏ q ∈ Q, q
    have he : 0 < E := prod_pos fun q hq => (hQ q hq).1.pos
    refine ⟨D*E,b,Nat.mul_pos hd he,?_,kill⟩
    rw [Nat.primeFactors_mul hd.ne' he.ne',
      show D.primeFactors = P from Nat.primeFactors_prod pr,
      show E.primeFactors = Q from Nat.primeFactors_prod (fun q hq => (hQ q hq).1)]
    exact (card_union_le _ _).trans (by simpa only [hcard,U,D] using hbudget)
  · rintro ⟨d,a,hd,hcard,kill⟩
    let P := d.primeFactors ∩ collisionPrimes S
    let D := ∏ p ∈ P, p
    have pr (p : ℕ) (hp : p ∈ P) := (Nat.mem_primeFactors.mp (mem_inter.mp hp).1).1
    have hD : 0 < D := prod_pos fun p hp => (pr p hp).pos
    let U := S.filter fun x => (a+x).Coprime D
    have witness (x : ℕ) (hx : x ∈ U) :
        ∃ p ∈ d.primeFactors \ P, p ∣ a+x := by
      obtain ⟨hs,hcop⟩ := mem_filter.mp hx
      obtain ⟨p,hp,hxdiv,hddiv⟩ := Nat.Prime.not_coprime_iff_dvd.mp (kill x hs)
      have hnp : p ∉ P := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p,hp,hxdiv,Finset.dvd_prod_of_mem id h⟩) hcop
      exact ⟨p,mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hddiv,hd.ne'⟩,hnp⟩,hxdiv⟩
    let f := fun x => if hx : x ∈ U then (witness x hx).choose else 0
    have info (x : ℕ) (hx : x ∈ U) : f x ∈ d.primeFactors \ P ∧ f x ∣ a+x := by
      simpa only [f,dif_pos hx] using (witness x hx).choose_spec
    have few : U.card ≤ (d.primeFactors \ P).card :=
      card_le_card_of_injOn f (fun x hx => (info x hx).1) (by
        intro x hx y hy h
        by_contra hne
        obtain ⟨hdf,hout⟩ := mem_sdiff.mp (info x hx).1
        have hp := (Nat.mem_primeFactors.mp hdf).1
        have eq : x ≡ y [MOD f x] := Nat.ModEq.add_left_cancel' a
          ((Nat.modEq_zero_iff_dvd.mpr (info x hx).2).trans
            (Nat.modEq_zero_iff_dvd.mpr (h ▸ (info y hy).2)).symm)
        exact hout (mem_inter.mpr ⟨hdf,collision_of_eq hp (mem_filter.mp hx).1
          (mem_filter.mp hy).1 hne eq⟩))
    rw [card_sdiff_of_subset (show P ⊆ d.primeFactors from inter_subset_left)] at few
    have hP := card_le_card (show P ⊆ d.primeFactors from inter_subset_left)
    refine ⟨P.card,by omega,P,⟨inter_subset_right,rfl⟩,a%D,Nat.mod_lt _ hD,?_⟩
    have same : (S.filter fun x => (a%D+x).Coprime D) = U := by
      apply filter_congr
      intro x _
      exact ((Nat.mod_modEq a D).add_right x).gcd_eq.congr_left
    change P.card + (S.filter fun x => (a%D+x).Coprime D).card ≤ r
    rw [same]
    omega

/-- A successful test gives a class in which all the shifts are composite at
every start larger than the modulus. Dirichlet gives the converse. -/
theorem obstructionTest_iff_composite (S : Finset ℕ) (r : ℕ) :
    obstructionTest S r = true ↔ ∃ d a : ℕ, 0 < d ∧ d.primeFactors.card ≤ r ∧
      ∀ n > d, n ≡ a [MOD d] → ∀ x ∈ S, ¬ (n+x).Prime := by
  rw [obstructionTest_iff]
  constructor
  · rintro ⟨d,a,hd,hr,hit⟩
    refine ⟨d,a,hd,hr,?_⟩
    intro n hn ha x hx hp
    have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (by omega))
    exact hit x hx ((ha.add_right x).gcd_eq.symm.trans cop)
  · rintro ⟨d,a,hd,hr,hit⟩
    refine ⟨d,a,hd,hr,?_⟩
    intro x hx hc
    obtain ⟨p,hp,hprime,hres⟩ := Nat.forall_exists_prime_gt_and_modEq (d+x) hd.ne' hc
    have eq : p-x+x = p := Nat.sub_add_cancel (by omega)
    rw [← eq] at hres
    exact hit (p-x) (by omega) (hres.add_right_cancel' x) x hx (by rwa [eq])

end PrimeShiftCover

#print axioms PrimeShiftCover.obstructionTest_iff

#print axioms PrimeShiftCover.obstructionTest_iff_composite
