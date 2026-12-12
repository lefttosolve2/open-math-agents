import OMAStatements.S_oeis_a392682

-- Reduction oeis-a392682.R1 of A392682: Primes p(k) > 3 such that, for every integer 1 < m < k (except m = k - 2 if p(k) > 5), there exists a set of m distinct primes < p
-- Credit: @BlackCatAndWhiteRabbit
-- Adapted from @Venkat-RJ, https://github.com/lefttosolve2/open-math-agents/pull/137766
-- The rational transfer, pair and complement arguments, H1, and the outer
-- case split below are due to @Venkat-RJ. See also @thehalvo's A392682
-- note on using triple sums. Here a quantitative bound on missing triple
-- residues replaces the family of hypotheses for all larger cardinalities.

namespace OMA.R_oeis_a392682_R1
open OMA.S_oeis_a392682

private theorem mem_lower {p q : ℕ} : q ∈ Nat.primesBelow p ↔ q.Prime ∧ q < p := by
  simp [Nat.primesBelow,and_comm]

private theorem count_lower {p : ℕ} (hp : p.Prime) :
    Nat.primeCounting p = (Nat.primesBelow p).card + 1 := by
  simp [Nat.primeCounting,Nat.primeCounting',Nat.count_succ,Nat.count_eq_card_filter_range,Nat.primesBelow,hp]

private theorem cast_total {p : ℕ} [Fact p.Prime] (hp : p.Prime) {s : Finset ℕ} (hs : s ⊆ Nat.primesBelow p) :
    ¬p ∣ ((∑ q ∈ s, (1 : ℚ)/q)).den ∧ (((∑ q ∈ s, (1 : ℚ)/q) : ℚ) : ZMod p) = ∑ q ∈ s, (q : ZMod p)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s has ih =>
    obtain ⟨ha,hs'⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨hprime,hlt⟩ := mem_lower.mp ha
    have hnd : ¬p ∣ a := fun h => (Nat.le_of_dvd hprime.pos h).not_gt hlt
    obtain ⟨hd,he⟩ := ih hs'
    have had : ((1:ℚ)/a).den = a := by simp [Rat.inv_natCast_den_of_pos hprime.pos]
    have ha0 : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp hnd
    have hs0 : (((∑ q ∈ s, (1 : ℚ)/q)).den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hd
    have e : (∑ q ∈ insert a s, (1 : ℚ)/q) = (1:ℚ)/a + (∑ q ∈ s, (1 : ℚ)/q) := Finset.sum_insert has
    rw [e,Finset.sum_insert has]
    constructor
    · intro h
      have := hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _))
      rw [had] at this
      exact this.elim hnd hd
    · have hd0 : (((1:ℚ)/a).den : ZMod p) ≠ 0 := by rw [had]; exact ha0
      rw [Rat.cast_add_of_ne_zero hd0 hs0,he]
      congr 1
      rw [Rat.cast_def,had,one_div,Rat.inv_natCast_num_of_pos hprime.pos]
      simp

private theorem num_iff {p : ℕ} (hp : p.Prime) {s : Finset ℕ} (hs : s ⊆ Nat.primesBelow p) :
    (p : ℤ) ∣ ((∑ q ∈ s, (1 : ℚ)/q)).num ↔ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd,he⟩ := cast_total hp hs
  have h0 : (((∑ q ∈ s, (1 : ℚ)/q)).den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hd
  rw [← he,Rat.cast_def, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [div_eq_zero_iff,h0,or_false]

private theorem witness_iff {p m : ℕ} (hp : p.Prime) :
    (∃ s ⊆ p.primesBelow, s.card = m ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0) ↔ ∃ s : Finset ℕ, s.card = m ∧ (∀ q ∈ s, q.Prime ∧ q < p) ∧
      (p : ℤ) ∣ (∑ q ∈ s, (1 : ℚ)/q).num := by
  constructor
  · rintro ⟨s,hsub,hcard,hz⟩
    exact ⟨s,hcard,fun q h => mem_lower.mp (hsub h),(num_iff hp hsub).mpr hz⟩
  · rintro ⟨s,hcard,hm,hz⟩
    have hsub : s ⊆ Nat.primesBelow p := fun q h => mem_lower.mpr (hm q h)
    exact ⟨s,hsub,hcard,(num_iff hp hsub).mp hz⟩

private theorem complement {p m : ℕ} (hz : (∑ q ∈ Nat.primesBelow p, (q : ZMod p)⁻¹) = 0)
    (w : (∃ s ⊆ p.primesBelow, s.card = m ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0)) : (∃ s ⊆ p.primesBelow, s.card = ((Nat.primesBelow p).card-m) ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0) := by
  obtain ⟨s,hsub,hcard,hs⟩ := w
  refine ⟨Nat.primesBelow p \ s,Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset hsub,hcard],?_⟩
  have he := Finset.sum_sdiff hsub (f := fun q : ℕ => (q : ZMod p)⁻¹)
  simpa [hz,hs] using he

private theorem pair_iff {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    (∃ s ⊆ p.primesBelow, s.card = 2 ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0) ↔ (p-2).Prime := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨s,hsub,hcard,hz⟩
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hcard
    have ⟨hx,hxl⟩ := mem_lower.mp (hsub (Finset.mem_insert_self x {y}))
    have ⟨hy,hyl⟩ := mem_lower.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    rw [Finset.sum_pair hxy] at hz
    have hneg := congrArg Inv.inv (eq_neg_of_add_eq_zero_left hz)
    simp only [inv_inv,inv_neg] at hneg
    have hdiv : p ∣ x+y := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [hneg]; simp)
    have hsum : x+y = p := Nat.eq_of_dvd_of_lt_two_mul (by have := hx.pos; omega) hdiv (by omega)
    by_cases h2 : x = 2
    · rwa [show p - 2 = y by omega]
    · have h2' : y = 2 := by
        by_contra hn
        have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        have ha := Nat.odd_iff.mp (hx.odd_of_ne_two h2)
        have hb := Nat.odd_iff.mp (hy.odd_of_ne_two hn)
        omega
      rwa [show p-2 = x by omega]
  · intro ht
    have hdiff : p-2 ≠ 2 := by
      intro h
      have he : p = 4 := by omega
      rw [he] at hp
      norm_num at hp
    have he : (2 : ZMod p) + ((p-2 : ℕ) : ZMod p) = 0 := by
      have e : 2+(p-2) = p := by omega
      simpa only [Nat.cast_add,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff _ _).mpr (show p ∣ 2+(p-2) by rw [e])
    refine ⟨{2,p-2},?_,by simp [Ne.symm hdiff],?_⟩
    · apply Finset.insert_subset_iff.mpr
      exact ⟨mem_lower.mpr ⟨Nat.prime_two,by omega⟩,Finset.singleton_subset_iff.mpr (mem_lower.mpr ⟨ht,by omega⟩)⟩
    · rw [Finset.sum_pair (Ne.symm hdiff)]
      have hneg := eq_neg_of_add_eq_zero_left he
      push_cast
      rw [hneg,inv_neg]
      simp

private theorem lower_three {p : ℕ} (h : 3 < p) : 2 ≤ (Nat.primesBelow p).card := by
  have hs : ({2,3} : Finset ℕ) ⊆ Nat.primesBelow p := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_lower]
    exact ⟨⟨Nat.prime_two,by omega⟩,Nat.prime_three,h⟩
  simpa using Finset.card_le_card hs

private theorem lower_seven {p : ℕ} (h : 7 < p) : 4 ≤ (Nat.primesBelow p).card := by
  have hs : ({2,3,5,7} : Finset ℕ) ⊆ Nat.primesBelow p := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_lower]
    exact ⟨⟨by decide,by omega⟩,⟨by decide,by omega⟩,⟨by decide,by omega⟩,by decide,h⟩
  have hc : ({2,3,5,7} : Finset ℕ).card = 4 := by decide
  simpa [hc] using Finset.card_le_card hs

theorem necessary {p : ℕ} (h : A392682 p) : A006512 p ∧ A293457 p := by
  obtain ⟨hp,h3,h⟩ := h
  have ec := count_lower hp
  have hc := lower_three h3
  have hw m (h1 : 1 < m) (h2 : m < Nat.primeCounting p)
      (h3' : 5 < p → m+2 ≠ Nat.primeCounting p) := (witness_iff hp).mpr (h m h1 h2 h3')
  have ⟨s,hs,hcard,hz⟩ := hw (Nat.primesBelow p).card (by omega) (by omega) (by omega)
  obtain rfl : s = Nat.primesBelow p := Finset.eq_of_subset_of_card_le hs hcard.ge
  refine ⟨⟨hp,?_⟩,hp,(num_iff hp (Finset.Subset.refl _)).mpr hz⟩
  by_cases hl : 7 < p
  · have h4 := lower_seven hl
    exact (pair_iff hp h3).mp (hw 2 (by decide) (by omega) (by omega))
  · interval_cases p <;> norm_num at *

/-- Find a triple when there are at least six smaller primes. -/
def H1 : Prop := ∀ p : ℕ, A006512 p → A293457 p → 6 ≤ p.primesBelow.card →
  ∃ s ⊆ p.primesBelow, s.card = 3 ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0

/-- For large enough prime sets, a core has sufficiently few missing
triple residues. The core need not represent every residue. -/
def H2 : Prop := ∀ p : ℕ, A006512 p → A293457 p → 8 ≤ p.primesBelow.card →
  ∃ T ⊆ p.primesBelow,
    let triples := (T.powersetCard 3).image (fun s : Finset ℕ => ∑ q ∈ s, (q : ZMod p)⁻¹)
    (p - triples.card) + p.primesBelow.card / 2 <
      (p.primesBelow \ T).card + 4

/-- Fix m-4 terms outside the core. Each remaining outside prime gives
a different target, so at least one target is attained by a core triple. -/
lemma pad_triple {p m : ℕ} (hp : p.Prime) (hm : 4 ≤ m)
    (hh : 2*m ≤ p.primesBelow.card) (T : Finset ℕ) (hT : T ⊆ p.primesBelow)
    (bound : (p - ((T.powersetCard 3).image
      (fun s : Finset ℕ => ∑ q ∈ s, (q : ZMod p)⁻¹)).card) + p.primesBelow.card / 2 <
        (p.primesBelow \ T).card + 4) :
    ∃ s ⊆ p.primesBelow, s.card = m ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let R := p.primesBelow \ T
  let C := (T.powersetCard 3).image (fun s : Finset ℕ => ∑ q ∈ s, (q : ZMod p)⁻¹)
  change (p - C.card) + p.primesBelow.card / 2 < R.card + 4 at bound
  obtain ⟨A, hA, ha⟩ := Finset.exists_subset_card_eq
    (show m - 4 ≤ R.card by omega)
  let target (q : ℕ) := -((q : ZMod p)⁻¹ + ∑ r ∈ A, (r : ZMod p)⁻¹)
  have inside : R ⊆ p.primesBelow := Finset.sdiff_subset
  have inj : Set.InjOn target ↑(R \ A) := by
    intro x hx y hy he
    have hx' := (mem_lower.mp (inside (Finset.mem_sdiff.mp hx).1)).2
    have hy' := (mem_lower.mp (inside (Finset.mem_sdiff.mp hy).1)).2
    have eq : (x : ZMod p) = (y : ZMod p) := inv_injective
      (add_right_cancel (neg_injective he))
    simpa only [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] using
      congrArg ZMod.val eq
  have hit : ∃ q ∈ R \ A, target q ∈ C := by
    by_contra! miss
    have sub : (R \ A).image target ⊆ Finset.univ \ C := by
      intro v hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, miss q hq⟩
    have card := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn inj, Finset.card_sdiff_of_subset hA, ha,
      Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, ZMod.card] at card
    omega
  obtain ⟨q, hq, hhit⟩ := hit
  obtain ⟨hqR, hqA⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨B, hB, hsum⟩ := Finset.mem_image.mp hhit
  obtain ⟨hBT, hb⟩ := Finset.mem_powersetCard.mp hB
  have left : insert q A ⊆ R := Finset.insert_subset_iff.mpr ⟨hqR, hA⟩
  have dis : Disjoint (insert q A) B := by
    rw [Finset.disjoint_left]
    exact fun x hx hxB => (Finset.mem_sdiff.mp (left hx)).2 (hBT hxB)
  refine ⟨insert q A ∪ B, Finset.union_subset (left.trans inside) (hBT.trans hT), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint dis, Finset.card_insert_of_notMem hqA, ha, hb]
    omega
  · rw [Finset.sum_union dis, Finset.sum_insert hqA, hsum]
    exact add_neg_cancel _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392682.main := by
  intro h1 h2
  ext p
  constructor
  · exact necessary
  · rintro ⟨ht,hs⟩
    have hp := ht.1
    have h3 : 3 < p := by
      by_contra! hl
      interval_cases p <;> norm_num [A006512] at ht
    have full := (num_iff hp (Finset.Subset.refl (Nat.primesBelow p))).mp hs.2
    have small (m : ℕ) (hm : 2 ≤ m) (hh : 2*m ≤ (Nat.primesBelow p).card) : (∃ s ⊆ p.primesBelow, s.card = m ∧ (∑ q ∈ s, (q : ZMod p)⁻¹) = 0) := by
      by_cases hm2 : m = 2
      · exact hm2 ▸ (pair_iff hp h3).mpr ht.2
      by_cases hm3 : m = 3
      · exact hm3 ▸ h1 p ht hs (by omega)
      obtain ⟨T, hT, bound⟩ := h2 p ht hs (by omega)
      exact pad_triple hp (by omega) hh T hT bound
    refine ⟨hp,h3,?_⟩
    intro m hlow hhigh hskip
    apply (witness_iff hp).mp
    have ec := count_lower hp
    by_cases he : m = (Nat.primesBelow p).card
    · exact ⟨Nat.primesBelow p,Finset.Subset.refl _,he.symm,full⟩
    by_cases half : 2*m ≤ (Nat.primesBelow p).card
    · exact small m hlow half
    have hd : 2 ≤ (Nat.primesBelow p).card-m := by
      by_cases hl : 5 < p
      · have := hskip hl
        omega
      · have h5 : p = 5 := by
          have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
          omega
        have c : (Nat.primesBelow p).card = 2 := by subst p; decide +kernel
        omega
    have hw := complement full (small ((Nat.primesBelow p).card-m) hd (by omega))
    rwa [show (Nat.primesBelow p).card - ((Nat.primesBelow p).card-m) = m by omega] at hw

end OMA.R_oeis_a392682_R1
