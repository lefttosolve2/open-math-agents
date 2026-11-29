import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_of_no_odd_prime prod_eq_two_mul two_mul_le)

private theorem mem_simple {n p : ℕ} :
    p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) ↔
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 3 := by
  simp [and_comm, and_left_comm, and_assoc]

private theorem exponent_one {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : n.factorization p = 1 := by
  have pr := Nat.prime_of_mem_primeFactors hp
  have hpos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hlt : ¬ 2 ≤ n.factorization p := fun hh => hp3 ((hu p).mp
    ⟨pr, hp2, (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr hh⟩)
  omega

private theorem reach_terminal (S : Finset ℕ) (edge : ℕ → ℕ → Prop)
    (hdown : ∀ p r, edge p r → r ∈ S ∧ r < p) : ∀ p ∈ S,
    ∃ t ∈ S, (∀ r, ¬ edge t r) ∧ Relation.ReflTransGen edge p t := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases hx : ∃ r, edge p r
    · obtain ⟨r, hr⟩ := hx
      obtain ⟨hrS, hrp⟩ := hdown p r hr
      obtain ⟨t, ht, hend, hpath⟩ := ih r hrp hrS
      exact ⟨t, ht, hend, (Relation.ReflTransGen.single hr).trans hpath⟩
    · exact ⟨p, hp, fun r hr => hx ⟨r, hr⟩, Relation.ReflTransGen.refl⟩

private theorem terminal_cases {n t : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3)
    (ht : t ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))) :
    let S := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    (∀ r ∈ S, r ∣ t+1 → ¬ (∀ c ∈ S, c ∣ t+1 → r ≤ c)) →
    t % 3 = 2 ∨ ∃ k : ℕ, t+1 = 2^k := by
  classical
  dsimp only
  intro hend
  by_cases hm : t % 3 = 2
  · exact Or.inl hm
  right
  apply two_pow_of_no_odd_prime
  intro r hr hr2 hd
  have hr3 : r ≠ 3 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  obtain ⟨htn, ht2, ht3⟩ := mem_simple.mp ht
  have ht1 := exponent_one hn hu htn ht2 ht3
  have hfd : (1 + t ^ n.factorization t) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    first
    | exact Finset.dvd_prod_of_mem _ htn
    | exact?
  have htdiv : t+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    simpa only [ht1, pow_one, Nat.add_comm] using hfd
  have hrd : r ∣ n := (hr.dvd_mul.mp (hd.trans htdiv)).resolve_left (fun h => hr2
    ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hr.ne_one))
  let S := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have hrS : r ∈ S := mem_simple.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hrd, hn.2.ne'⟩, hr2, hr3⟩
  let D := S.filter (fun c => c ∣ t+1)
  have hD : D.Nonempty := ⟨r, mem_filter.mpr ⟨hrS, hd⟩⟩
  obtain ⟨hq, hqd⟩ := mem_filter.mp (min'_mem D hD)
  exact hend _ hq hqd (fun c hc hcd => min'_le D c (mem_filter.mpr ⟨hc, hcd⟩))

private theorem residue_two_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    let S := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    (S.filter (fun p => p % 3 = 2)).card ≤ n.factorization 3 := by
  classical
  let S := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let B := S.filter (fun p => p % 3 = 2)
  change B.card ≤ n.factorization 3
  let f : ℕ → ℕ := fun p => 1 + p ^ n.factorization p
  have hf : ∀ p ∈ B, 3 ∣ f p := by
    intro p hp
    obtain ⟨hps, hm⟩ := mem_filter.mp hp
    obtain ⟨hpn, hp2, hp3⟩ := mem_simple.mp hps
    dsimp only [f]
    rw [exponent_one hn hu hpn hp2 hp3, pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hsub : B ⊆ n.primeFactors := fun _ hp => (mem_simple.mp (mem_filter.mp hp).1).1
  have hprod : (∏ p ∈ B, f p) ∣ ∏ p ∈ n.primeFactors, f p := by
    first
    | exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    | exact Finset.prod_dvd_prod_of_subset hsub f
    | exact?
  have hd : 3 ^ B.card ∣ 2*n := by
    calc
      3 ^ B.card = ∏ _p ∈ B, (3 : ℕ) := by simp
      _ ∣ ∏ p ∈ B, f p := by
        first
        | exact Finset.prod_dvd_prod_of_dvd _ _ hf
        | exact Finset.prod_dvd_prod_of_dvd hf
        | exact?
      _ ∣ ∏ p ∈ n.primeFactors, f p := hprod
      _ = 2*n := prod_eq_two_mul hn
  have hne : 2*n ≠ 0 := mul_ne_zero (by decide) hn.2.ne'
  have hb := (Nat.prime_three.pow_dvd_iff_le_factorization hne).mp hd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at hb
  exact hb

/-- Bound only Mersenne terminals reached from a counted head. -/
def H1 : Prop := ∀ E : ℕ, ∃ M : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    let S := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    let C := n.primeFactors.filter (fun p => p % 3 = 1 ∧ ∃ j r : ℕ,
      3 ≤ j ∧ r.Prime ∧ r % 3 = 1 ∧ p + 1 = 2 ^ j * r)
    let edge : ℕ → ℕ → Prop := fun p r => p ∈ S ∧ r ∈ S ∧ r ∣ p+1 ∧
      ∀ c ∈ S, c ∣ p+1 → r ≤ c
    (S.filter (fun t => (∃ k : ℕ, t+1 = 2^k) ∧
      ∃ p ∈ C, Relation.ReflTransGen edge p t)).card ≤ M

/-- Bound the number of counted heads reaching a fixed terminal, without bounding all the
intermediate vertices along the route. -/
def H2 : Prop := ∀ E : ℕ, ∃ L : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    let S := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    let C := n.primeFactors.filter (fun p => p % 3 = 1 ∧ ∃ j r : ℕ,
      3 ≤ j ∧ r.Prime ∧ r % 3 = 1 ∧ p + 1 = 2 ^ j * r)
    let edge : ℕ → ℕ → Prop := fun p r => p ∈ S ∧ r ∈ S ∧ r ∣ p+1 ∧
      ∀ c ∈ S, c ∣ p+1 → r ≤ c
    ∀ t ∈ S, (∀ r, ¬ edge t r) →
      (C.filter (fun p => Relation.ReflTransGen edge p t)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1.H2 := by
  classical
  intro h₁ h₂ E
  obtain ⟨M, hM⟩ := h₁ E
  obtain ⟨L, hL⟩ := h₂ E
  refine ⟨(M+E)*L, ?_⟩
  intro n hn hu hc hd he
  let S := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let C := n.primeFactors.filter (fun p => p % 3 = 1 ∧ ∃ j r : ℕ,
      3 ≤ j ∧ r.Prime ∧ r % 3 = 1 ∧ p + 1 = 2 ^ j * r)
  let edge : ℕ → ℕ → Prop := fun p r => p ∈ S ∧ r ∈ S ∧ r ∣ p+1 ∧
      ∀ c ∈ S, c ∣ p+1 → r ≤ c
  let F := fun t => C.filter (fun p => Relation.ReflTransGen edge p t)
  let T := S.filter (fun t => (∀ r, ¬ edge t r) ∧ ∃ p ∈ C, Relation.ReflTransGen edge p t)
  let A := S.filter (fun t => (∃ k : ℕ, t+1 = 2^k) ∧ ∃ p ∈ C, Relation.ReflTransGen edge p t)
  let B := S.filter (fun t => t % 3 = 2)
  have hdown : ∀ p r, edge p r → r ∈ S ∧ r < p := by
    intro p r h
    obtain ⟨hp, hr, hdiv, _⟩ := h
    obtain ⟨hpn, hp2, _⟩ := mem_simple.mp hp
    obtain ⟨hrn, hr2, _⟩ := mem_simple.mp hr
    have hrp := Nat.prime_of_mem_primeFactors hrn
    have hb := two_mul_le hrp hr2 (Nat.prime_of_mem_primeFactors hpn) hp2 hdiv
    have := hrp.two_le
    exact ⟨hr, by omega⟩
  have cover : C ⊆ T.biUnion F := by
    intro p hp
    obtain ⟨hpn, hm, _⟩ := mem_filter.mp hp
    have hpS : p ∈ S := mem_simple.mpr ⟨hpn, by omega, by omega⟩
    obtain ⟨t, htS, ht, hpath⟩ := reach_terminal S edge hdown p hpS
    exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨htS, ht, p, hp, hpath⟩,
      mem_filter.mpr ⟨hp, hpath⟩⟩
  have tsub : T ⊆ A ∪ B := by
    intro t ht
    obtain ⟨htS, hend, hreach⟩ := mem_filter.mp ht
    rcases terminal_cases hn hu htS (fun r hr hdiv hmin => hend r ⟨htS, hr, hdiv, hmin⟩) with hm | hk
    · exact mem_union_right _ (mem_filter.mpr ⟨htS, hm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨htS, hk, hreach⟩)
  have ha : A.card ≤ M := hM n hn hu hc hd he
  have hb : B.card ≤ E := (residue_two_budget hn hu).trans he
  have htcard : T.card ≤ M+E := (card_le_card tsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add ha hb))
  change C.card ≤ _
  calc
    C.card ≤ (T.biUnion F).card := card_le_card cover
    _ ≤ ∑ t ∈ T, (F t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ T, L := sum_le_sum (fun t ht =>
      hL n hn hu hc hd he t (mem_filter.mp ht).1 (mem_filter.mp ht).2.1)
    _ = T.card * L := by simp
    _ ≤ (M+E)*L := Nat.mul_le_mul_right _ htcard

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H2_R1
