import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

/-! Bound the number of representatives by ranking increasing subsequences. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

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
      Set.InjOn (fun p : ℕ => (ordCompl[2] (p + 1)).minFac) (T : Set ℕ) → 
      (∀ x ∈ T, ∀ y ∈ T, (fun p : ℕ => (p + 1).factorization 2) x < (fun p : ℕ => (p + 1).factorization 2) y →
        (fun p : ℕ => (ordCompl[2] (p + 1)).minFac) x < (fun p : ℕ => (ordCompl[2] (p + 1)).minFac) y) → T.card ≤ L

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
      Set.InjOn (fun p : ℕ => (ordCompl[2] (p + 1)).minFac) (T : Set ℕ) → 
      (∀ x ∈ T, ∀ y ∈ T, (fun p : ℕ => (p + 1).factorization 2) x < (fun p : ℕ => (p + 1).factorization 2) y →
        (fun p : ℕ => (ordCompl[2] (p + 1)).minFac) x > (fun p : ℕ => (ordCompl[2] (p + 1)).minFac) y) → T.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨(a + 1) * b, ?_⟩
  intro n S hn hp hs hm T hT hd hc hi hv hf
  let v := fun p : ℕ => (p + 1).factorization 2
  let f := fun p : ℕ => (ordCompl[2] (p + 1)).minFac
  let inc := fun U : Finset ℕ => ∀ x ∈ U, ∀ y ∈ U, v x < v y → f x < f y
  let chains := fun p => T.powerset.filter (fun U => inc U ∧ ∀ x ∈ U, v x < v p ∧ f x < f p)
  let rank := fun p => (chains p).sup Finset.card
  have prodsub {U : Finset ℕ} (h : U ⊆ T) := prod_dvd_prod_of_subset U T (fun p => p + 1) h
  have bounded {U : Finset ℕ} (h : U ⊆ T) (hinc : inc U) : U.card ≤ a :=
    ha n hn hp hs hm U (h.trans hT) ((prodsub h).trans hd) (hc.of_dvd_left (prodsub h))
      (fun x hx y hy => hi x (h hx) y (h hy)) (hv.mono h) (hf.mono h) hinc
  have hr (p : ℕ) : rank p ≤ a := by
    apply Finset.sup_le
    intro U hU
    obtain ⟨h, hinc, _⟩ := mem_filter.mp hU
    exact bounded (mem_powerset.mp h) hinc
  have step {p q : ℕ} (ht : p ∈ T) (hvp : v p < v q) (hfp : f p < f q) :
      rank p < rank q := by
    have hne : (chains p).Nonempty := ⟨∅, by simp [chains, inc]⟩
    obtain ⟨U, hU, he⟩ := exists_mem_eq_sup (s := chains p) hne Finset.card
    obtain ⟨hsub, hinc, hlt⟩ := mem_filter.mp hU
    have hnew : insert p U ∈ chains q := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht (mem_powerset.mp hsub)), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with hxp | hxU <;> rcases mem_insert.mp hy with hyp | hyU
        · simpa [hxp, hyp] using hxy
        · subst x
          exact (lt_asymm hxy (hlt _ hyU).1).elim
        · subst y
          exact (hlt _ hxU).2
        · exact hinc _ hxU _ hyU hxy
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨hvp, hfp⟩
        · exact ⟨(hlt _ hx).1.trans hvp, (hlt _ hx).2.trans hfp⟩
    have hnot : p ∉ U := fun h => lt_irrefl _ (hlt _ h).1
    have hle := le_sup (f := Finset.card) hnew
    change (insert p U).card ≤ rank q at hle
    rw [card_insert_of_notMem hnot] at hle
    exact lt_of_lt_of_le (by change (chains p).sup Finset.card < U.card + 1; rw [he]; omega) hle
  have fiber (k : ℕ) : (T.filter (fun p => rank p = k)).card ≤ b := by
    let U := T.filter (fun p => rank p = k)
    have h : U ⊆ T := filter_subset _ _
    apply hb n hn hp hs hm U (h.trans hT) ((prodsub h).trans hd) (hc.of_dvd_left (prodsub h))
      (fun x hx y hy => hi x (h hx) y (h hy)) (hv.mono h) (hf.mono h)
    intro x hx y hy hvxy
    change f y < f x
    rcases lt_trichotomy (f x) (f y) with hlt | he | hgt
    · have hl := step (h hx) hvxy hlt
      rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2] at hl
      exact (lt_irrefl _ hl).elim
    · have heq := hf (h hx) (h hy) he
      subst y
      exact (lt_irrefl _ hvxy).elim
    · exact hgt
  have hsub : T.image rank ⊆ range (a + 1) := by
    intro k hk
    obtain ⟨p, _, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (hr p))
  calc
    T.card = _ := card_eq_sum_card_image rank T
    _ ≤ ∑ _k ∈ T.image rank, b := sum_le_sum fun k _ => fiber k
    _ = (T.image rank).card * b := by simp
    _ ≤ (a + 1) * b := Nat.mul_le_mul_right b (by simpa using card_le_card hsub)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
