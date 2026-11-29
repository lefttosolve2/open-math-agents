import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1

/-! Count occupied valuations by grouping representatives by the least factor of their odd part. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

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
      Set.InjOn (fun p : ℕ => (ordCompl[2] (p + 1)).minFac) (T : Set ℕ) → T.card ≤ L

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
      ∀ q : ℕ, (∀ p ∈ T, (fun p : ℕ => (ordCompl[2] (p + 1)).minFac) p = q) → T.card ≤ L


private lemma representatives (T : Finset ℕ) (f : ℕ → ℕ) :
    ∃ U ⊆ T, Set.InjOn f (U : Set ℕ) ∧ U.image f = T.image f := by
  classical
  let g (y : ℕ) := if h : y ∈ T.image f then (mem_image.mp h).choose else 0
  have spec {y} (hy : y ∈ T.image f) : g y ∈ T ∧ f (g y) = y := by
    simpa only [g, dif_pos hy] using (mem_image.mp hy).choose_spec
  refine ⟨(T.image f).image g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact (spec hy).1
  · intro x hx z hz he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    exact congrArg g ((spec ha).2.symm.trans (he.trans (spec hb).2))
  · ext y
    constructor
    · intro hy
      obtain ⟨_, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      simpa [(spec hz).2] using hz
    · intro hy
      exact mem_image.mpr ⟨g y, mem_image_of_mem _ hy, (spec hy).2⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a * b, ?_⟩
  intro n S hn hp hs hm T hT hd hc hi
  let v := fun p : ℕ => (p + 1).factorization 2
  let f := fun p : ℕ => (ordCompl[2] (p + 1)).minFac
  obtain ⟨U, hu, hv, he⟩ := representatives T v
  obtain ⟨V, hw, hf, hg⟩ := representatives U f
  have prodsub {W : Finset ℕ} (h : W ⊆ T) := prod_dvd_prod_of_subset W T (fun p => p + 1) h
  have hV := hw.trans hu
  have hcard : V.card ≤ a := ha n hn hp hs hm V (hV.trans hT)
    ((prodsub hV).trans hd) (hc.of_dvd_left (prodsub hV))
    (fun p h q k => hi p (hV h) q (hV k)) (hv.mono hw) hf
  have fiber (q : ℕ) : (U.filter (fun p => f p = q)).card ≤ b := by
    let W := U.filter (fun p => f p = q)
    have kw : W ⊆ U := filter_subset _ _
    have kt := kw.trans hu
    exact hb n hn hp hs hm W (kt.trans hT) ((prodsub kt).trans hd)
      (hc.of_dvd_left (prodsub kt)) (fun p h r k => hi p (kt h) r (kt k))
      (hv.mono kw) q (fun p h => (mem_filter.mp h).2)
  change (T.image v).card ≤ _
  calc
    _ = U.card := by rw [← he, card_image_of_injOn hv]
    _ = _ := card_eq_sum_card_image f U
    _ ≤ ∑ _q ∈ U.image f, b := sum_le_sum fun q _ => fiber q
    _ = V.card * b := by simp [← hg, card_image_of_injOn hf]
    _ ≤ _ := Nat.mul_le_mul_right b hcard

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
