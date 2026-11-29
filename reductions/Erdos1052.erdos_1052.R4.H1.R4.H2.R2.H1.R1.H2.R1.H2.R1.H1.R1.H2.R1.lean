import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

/-! Bound the family using chains and antichains of odd parts under divisibility. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ T ⊆ S, (∏ p ∈ T, (p + 1)) ∣ 2 * n →
      Nat.Coprime (∏ p ∈ T, (p + 1)) (∏ q ∈ S, q) → 
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → ¬ (p + 1 ∣ q + 1)) →
      Set.InjOn (fun p : ℕ => (p + 1).factorization 2) (T : Set ℕ) →
      ∀ q : ℕ, (∀ p ∈ T, (fun p : ℕ => (ordCompl[2] (p + 1)).minFac) p = q) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ordCompl[2] (x + 1) ∣ ordCompl[2] (y + 1) ∨ ordCompl[2] (y + 1) ∣ ordCompl[2] (x + 1)) → T.card ≤ L

def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ T ⊆ S, (∏ p ∈ T, (p + 1)) ∣ 2 * n →
      Nat.Coprime (∏ p ∈ T, (p + 1)) (∏ q ∈ S, q) → 
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → ¬ (p + 1 ∣ q + 1)) →
      Set.InjOn (fun p : ℕ => (p + 1).factorization 2) (T : Set ℕ) →
      ∀ q : ℕ, (∀ p ∈ T, (fun p : ℕ => (ordCompl[2] (p + 1)).minFac) p = q) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (ordCompl[2] (x + 1) ∣ ordCompl[2] (y + 1))) → T.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨(a + 1) * b, ?_⟩
  intro n S hn hp hs hm T hT hd hc hi hv q hq
  let f := fun x : ℕ => ordCompl[2] (x + 1)
  let chain := fun U : Finset ℕ => ∀ x ∈ U, ∀ y ∈ U, x ≠ y → f x ∣ f y ∨ f y ∣ f x
  have bounds (U : Finset ℕ) (hu : U ⊆ T) := by
    have hprod := prod_dvd_prod_of_subset U T (fun p => p + 1) hu
    exact And.intro
      (ha n hn hp hs hm U (hu.trans hT) (hprod.trans hd) (hc.of_dvd_left hprod)
        (fun p h r k => hi p (hu h) r (hu k)) (hv.mono hu) q (fun p h => hq p (hu h)))
      (hb n hn hp hs hm U (hu.trans hT) (hprod.trans hd) (hc.of_dvd_left hprod)
        (fun p h r k => hi p (hu h) r (hu k)) (hv.mono hu) q (fun p h => hq p (hu h)))
  let below := fun x y : ℕ => f x ∣ f y ∧ (f x ≠ f y ∨ x < y)
  have asymm {x y} (h : below x y) : ¬ below y x := by
    intro k
    have e := Nat.dvd_antisymm h.1 k.1
    rcases h.2 with h | h
    · exact h e
    rcases k.2 with k | k
    · exact k e.symm
    omega
  let C := fun x => T.powerset.filter (fun U => chain U ∧ ∀ z ∈ U, below z x)
  let rank := fun x => (C x).sup Finset.card
  have bound (x : ℕ) : rank x ≤ a := by
    apply Finset.sup_le
    intro U hU
    obtain ⟨hsu, hch, _⟩ := mem_filter.mp hU
    exact (bounds U (mem_powerset.mp hsu)).1 hch
  have grow {x y} (hx : x ∈ T) (hxy : below x y) : rank x < rank y := by
    have ne : (C x).Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      by simp [chain], by simp⟩⟩
    obtain ⟨U, hU, he⟩ := Finset.exists_mem_eq_sup _ ne Finset.card
    obtain ⟨hu, hch, hbelow⟩ := mem_filter.mp hU
    have hxm : x ∉ U := fun h => asymm (hbelow x h) (hbelow x h)
    have ins : insert x U ∈ C y := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp hu)), ?_, ?_⟩
      · intro z hz w hw hne
        rcases mem_insert.mp hz with ez | hz <;> rcases mem_insert.mp hw with ew | hw
        · exact (hne (ez.trans ew.symm)).elim
        · subst z
          exact Or.inr (hbelow _ hw).1
        · subst w
          exact Or.inl (hbelow _ hz).1
        · exact hch _ hz _ hw hne
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hxy
        have hzx := hbelow z hz
        refine ⟨hzx.1.trans hxy.1, ?_⟩
        by_cases e : f z = f y
        · have e' : f z = f x := Nat.dvd_antisymm hzx.1 (e ▸ hxy.1)
          exact Or.inr (lt_trans (hzx.2.resolve_left (not_not_intro e'))
            (hxy.2.resolve_left (not_not_intro (e'.symm.trans e))))
        · exact Or.inl e
    have k := Finset.le_sup (f := Finset.card) ins
    change (C x).sup Finset.card < (C y).sup Finset.card
    rw [he]
    simpa [card_insert_of_notMem hxm] using k
  have fiber (i : ℕ) : (T.filter (fun x => rank x = i)).card ≤ b := by
    apply (bounds _ (filter_subset _ _)).2
    intro x hx y hy hne hdiv
    obtain ⟨hxt, hxi⟩ := mem_filter.mp hx
    obtain ⟨hyt, hyi⟩ := mem_filter.mp hy
    change f x ∣ f y at hdiv
    by_cases h : f x = f y
    · rcases lt_or_gt_of_ne hne with k | k
      · have := grow hxt (y := y) ⟨hdiv, Or.inr k⟩
        omega
      · have := grow hyt (y := x) ⟨dvd_of_eq h.symm, Or.inr k⟩
        omega
    · have := grow hxt (y := y) ⟨hdiv, Or.inl h⟩
      omega
  have him : T.image rank ⊆ range (a + 1) := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (bound x))
  calc
    T.card = _ := card_eq_sum_card_image rank T
    _ ≤ ∑ _i ∈ T.image rank, b := sum_le_sum fun i _ => fiber i
    _ = (T.image rank).card * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right b (by simpa using card_le_card him)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
