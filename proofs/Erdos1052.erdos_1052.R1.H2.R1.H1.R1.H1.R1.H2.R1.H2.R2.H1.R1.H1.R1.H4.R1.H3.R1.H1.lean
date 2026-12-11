import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H3_R1
/- References:
Left to Solve contributors, Erdős 1052 reduction R18, 2026, finite_finsets_prod_one_add_inv.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R18.lean
Left to Solve contributors, Erdős 1052 reduction R2.H2.R1.H2.R3.H1.R2.H3.R1.H1, 2026,
supplier_count and prime_product_valuation.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R2.H3.R1.H1.lean
-/

/-! Bounds for the ordinary prime support and all denominators in the balance equation. -/

namespace OMA.Erdos1052ShiftBounds

open Finset

private lemma finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun _ _ => by positivity) (fun q hq => ?_)
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      obtain ⟨m, hmT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q _ => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

private theorem supplier_count {r : ℕ} (hr : r.Prime) (T : Finset ℕ) :
    (T.filter (fun p => r ∣ p + 1)).card ≤ ∑ p ∈ T, (p + 1).factorization r := by
  let U := T.filter (fun p => r ∣ p + 1)
  have h : U.card ≤ ∑ p ∈ U, (p + 1).factorization r := by
    simpa using Finset.sum_le_sum (s := U) (f := fun _ => 1)
      (g := fun p => (p + 1).factorization r)
      (fun p hp => hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) (Finset.mem_filter.mp hp).2)
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _))

private theorem prime_product_valuation {r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  have hz (p : ℕ) (hp : p ∈ S) (hne : r ≠ p) : p.factorization r = 0 := by
    rw [← pow_one p, (hS p hp).factorization_pow, Finsupp.single_eq_of_ne hne]
  by_cases hr : r ∈ S
  · rw [if_pos hr, ← Finset.add_sum_erase S (fun p => p.factorization r) hr,
      Finset.sum_eq_zero (fun p hp => hz p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp).symm),
      add_zero]
    exact (hS r hr).factorization_self
  · rw [if_neg hr]
    exact Finset.sum_eq_zero fun p hp => hz p hp (fun h => hr (h ▸ hp))

private lemma shift_valuation_le {a r : ℕ} {S : Finset ℕ}
    (hr2 : r ≠ 2) (hS : ∀ p ∈ S, p.Prime)
    (hbal : (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) =
      2^(a+1) * (3^8 * 43) * (∏ p ∈ S, p)) :
    (∑ p ∈ S, (p + 1).factorization r) ≤
      (if r = 3 then 8 else 0) + (if r = 43 then 1 else 0) + (if r ∈ S then 1 else 0) := by
  have h43 : Nat.Prime 43 := by decide
  have hprod : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hfac := congrArg (fun n : ℕ => n.factorization r) hbal
  change ((2^a + 1) * 2^19 * (∏ p ∈ S, (p+1))).factorization r =
      (2^(a+1) * (3^8 * 43) * (∏ p ∈ S, p)).factorization r at hfac
  have powval {p : ℕ} (hp : p.Prime) (n : ℕ) :
      (p^n).factorization r = if r = p then n else 0 := by
    rw [hp.factorization_pow]
    split_ifs with he
    · subst r
      simp
    · exact Finsupp.single_eq_of_ne he
  have val43 : (43 : ℕ).factorization r = if r = 43 then 1 else 0 := by
    simpa only [pow_one] using powval h43 1
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity : (2^a + 1 : ℕ) ≠ 0) (by positivity),
    Nat.factorization_mul (by positivity) hprod,
    Nat.factorization_mul (by positivity : (2^(a+1) : ℕ) ≠ 0) (by positivity),
    Nat.factorization_mul (by positivity : (3^8 : ℕ) ≠ 0) (by decide : (43 : ℕ) ≠ 0)] at hfac
  simp only [Finsupp.add_apply, powval Nat.prime_two, if_neg hr2, add_zero, zero_add,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p : ∀ p ∈ S, p + 1 ≠ 0),
    powval Nat.prime_three, val43, prime_product_valuation hS] at hfac
  rw [← hfac]
  exact Nat.le_add_left _ _

private lemma support_le {a k : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 3)
    (hk : (S.filter (fun p => p % 3 = 1 ∧
      ¬(∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2))).card ≤ k)
    (hbal : (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) =
      2^(a+1) * (3^8 * 43) * (∏ p ∈ S, p)) :
    S.card ≤ k + 16 := by
  classical
  let A := S.filter (fun p => p % 3 = 2)
  let E := S.filter (fun p => p % 3 = 1 ∧
    ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2)
  let C := S.filter (fun p => p % 3 = 1 ∧
    ¬(∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2))
  have hval := fun r hr2 => shift_valuation_le (r := r) hr2 (fun p hp => (hS p hp).1) hbal
  have h3S : 3 ∉ S := fun h => (hS 3 h).2 rfl
  have hA : A.card ≤ 8 := by
    have hsub : A ⊆ S.filter (fun p => 3 ∣ p + 1) := by
      intro p hp
      obtain ⟨hpS, hmod⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpS, Nat.dvd_of_mod_eq_zero (by omega)⟩
    have h := hval 3 (by decide)
    simp only [if_neg h3S, if_neg (by decide : (3 : ℕ) ≠ 43), add_zero] at h
    exact (Finset.card_le_card hsub).trans ((supplier_count Nat.prime_three S).trans h)
  have hchoose : ∀ p ∈ E, ∃ r, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ p + 1 := by
    intro p hp
    obtain ⟨r, hr, hr2, hmod⟩ := (Finset.mem_filter.mp hp).2.2
    exact ⟨r, Nat.prime_of_mem_primeFactors hr, hr2, hmod, Nat.dvd_of_mem_primeFactors hr⟩
  choose! f hf using hchoose
  have hbudget {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hm : r % 3 = 2) :
      (S.filter fun p => r ∣ p + 1).card ≤ if r ∈ S then 1 else 0 := by
    have h := hval r hr2
    have hr3 : r ≠ 3 := by omega
    have hr43 : r ≠ 43 := by omega
    simp only [if_neg hr3, if_neg hr43, zero_add] at h
    exact (supplier_count hr S).trans h
  have hE : E.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hr, hr2, hm, hd⟩ := hf p hp
      have hmem : p ∈ S.filter (fun q => f p ∣ q + 1) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hd⟩
      have h := hbudget hr hr2 hm
      have hrS : f p ∈ S := by
        by_contra hn
        simp only [if_neg hn] at h
        have := Finset.card_pos.mpr ⟨p, hmem⟩
        omega
      exact Finset.mem_filter.mpr ⟨hrS, hm⟩
    · intro p hp q hq he
      obtain ⟨hr, hr2, hm, hd⟩ := hf p hp
      have h := hbudget hr hr2 hm
      have hle : (S.filter fun t => f p ∣ t + 1).card ≤ 1 :=
        h.trans (by split_ifs <;> omega)
      by_contra hn
      have hsub : ({p, q} : Finset ℕ) ⊆ S.filter (fun t => f p ∣ t + 1) := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hd⟩
        · have hqt := Finset.mem_singleton.mp ht
          subst t
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, he ▸ (hf q hq).2.2.2⟩
      have htwo := Finset.card_le_card hsub
      simp [hn] at htwo
      omega
  have hcover : S ⊆ A ∪ E ∪ C := by
    intro p hp
    have hp3 : ¬ (3 : ℕ) ∣ p :=
      fun hd => (hS p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS p hp).1).mp hd).symm
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
      have hz : p % 3 ≠ 0 := fun h => hp3 (Nat.dvd_of_mod_eq_zero h)
      omega
    rcases hmod with h | h
    · by_cases he : ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h, he⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h, he⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩))
  have hc : C.card ≤ k := hk
  calc
    S.card ≤ (A ∪ E ∪ C).card := Finset.card_le_card hcover
    _ ≤ (A ∪ E).card + C.card := Finset.card_union_le _ _
    _ ≤ A.card + E.card + C.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ k + 16 := by omega

private lemma bounded_denominators (k : ℕ) (r : ℝ) :
    ∃ B : ℕ, ∀ T : Finset ℕ, T.card ≤ k →
      (∀ p ∈ T, 0 < p) → (∏ p ∈ T, (1 + (p : ℝ)⁻¹)) = r →
      ∀ p ∈ T, p ≤ B := by
  let F (i : ℕ) := {T : Finset ℕ | T.card = i ∧ (∀ p ∈ T, 0 < p) ∧
    (∏ p ∈ T, (1 + (p : ℝ)⁻¹)) = r}
  have hF : (⋃ i ∈ {i : ℕ | i ≤ k}, F i).Finite :=
    Set.Finite.biUnion (Set.finite_le_nat k) (fun i _ => finite_finsets_prod_one_add_inv i r)
  have hU : (⋃ T ∈ (⋃ i ∈ {i : ℕ | i ≤ k}, F i), (T : Set ℕ)).Finite :=
    Set.Finite.biUnion hF (fun T _ => T.finite_toSet)
  obtain ⟨B, hB⟩ := hU.bddAbove
  refine ⟨B, fun T hc hp he p hm => hB ?_⟩
  exact Set.mem_iUnion₂.mpr ⟨T, Set.mem_iUnion₂.mpr ⟨T.card, hc, rfl, hp, he⟩, hm⟩

private lemma ratio_eq {x : ℕ} {S : Finset ℕ} (hx : 0 < x)
    (hS : ∀ p ∈ S, p.Prime)
    (hbal : (x + 1) * 2^19 * (∏ p ∈ S, (p+1)) =
      (x * 2) * (3^8 * 43) * (∏ p ∈ S, p)) :
    (1 + (x : ℝ)⁻¹) * (∏ p ∈ S, (1 + (p : ℝ)⁻¹)) = 3^8 * 43 / 2^18 := by
  have frac (p : ℕ) (hp : 0 < p) : 1 + (p : ℝ)⁻¹ = ((p : ℝ) + 1) / (p : ℝ) := by
    have hne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  have hprod : ∏ p ∈ S, (1 + (p : ℝ)⁻¹) =
      (∏ p ∈ S, ((p : ℝ) + 1)) / ∏ p ∈ S, (p : ℝ) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p hp => frac p (hS p hp).pos
  have hcast : ((x : ℝ) + 1) * 2^19 * (∏ p ∈ S, ((p : ℝ) + 1)) =
      ((x : ℝ) * 2) * (3^8 * 43) * (∏ p ∈ S, (p : ℝ)) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hbal
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_prod] using h
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hS0 : (∏ p ∈ S, (p : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hS p hp).ne_zero
  rw [frac x hx, hprod, div_mul_div_comm]
  apply (div_eq_iff (mul_ne_zero hx0 hS0)).mpr
  linear_combination (1 / (2 : ℝ)^19) * hcast

end OMA.Erdos1052ShiftBounds

open OMA.Erdos1052ShiftBounds

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  classical
  intro k
  let r : ℝ := 3^8 * 43 / 2^18
  obtain ⟨B, hB⟩ := bounded_denominators (k + 17) r
  obtain ⟨D, hD⟩ := bounded_denominators (k + 16) (r / (1 + (2 : ℝ)⁻¹))
  refine ⟨max B D, ?_⟩
  intro a S hS hk hbal
  have hcard := support_le hS hk hbal
  let x : ℕ := 2^a
  have hx : 0 < x := Nat.two_pow_pos a
  have hp (p : ℕ) (hm : p ∈ S) : 0 < p := (hS p hm).1.pos
  have hratio : (1 + (x : ℝ)⁻¹) * (∏ p ∈ S, (1 + (p : ℝ)⁻¹)) = r :=
    ratio_eq hx (fun p hm => (hS p hm).1) (by simpa only [x, pow_succ (2 : ℕ) a] using hbal)
  by_cases hm : x ∈ S
  · have ha : a ≠ 0 := by
      intro h
      subst a
      exact Nat.not_prime_one (hS x hm).1
    have hx2 : x = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS x hm).1).mp (dvd_pow_self 2 ha)).symm
    have he : (∏ p ∈ S, (1 + (p : ℝ)⁻¹)) = r / (1 + (2 : ℝ)⁻¹) := by
      rw [eq_div_iff (by positivity : (1 + (2 : ℝ)⁻¹) ≠ 0), mul_comm]
      simpa only [hx2, Nat.cast_ofNat] using hratio
    have hb p hpS := (hD S hcard hp he p hpS).trans (le_max_right B D)
    exact ⟨hb x hm, hb⟩
  · have hc : (insert x S).card ≤ k + 17 := by
      rw [Finset.card_insert_of_notMem hm]
      omega
    have hpos : ∀ p ∈ insert x S, 0 < p := by
      intro p hpS
      rcases Finset.mem_insert.mp hpS with rfl | h
      · exact hx
      · exact hp p h
    have he : (∏ p ∈ insert x S, (1 + (p : ℝ)⁻¹)) = r := by
      rw [Finset.prod_insert hm]
      exact hratio
    have hb p hpS := (hB (insert x S) hc hpos he p hpS).trans (le_max_left B D)
    exact ⟨hb x (Finset.mem_insert_self x S), fun p h => hb p (Finset.mem_insert_of_mem h)⟩
