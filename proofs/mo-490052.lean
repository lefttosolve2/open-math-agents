import OMAStatements.S_mo_490052

namespace OMA.S_mo_490052

open scoped Pointwise

private theorem choose_ip (r : ℕ) {T B : Set ℚ} (hT : Thick T) (hB : B.Finite)
    (hB₀ : 0 ∉ B) :
    ∃ S : Set ℚ, S.Finite ∧ 0 ∉ S ∧ AdditiveIP r S ∧ S * B ⊆ T := by
  let A := (fun a : ℕ => (a : ℚ)) '' Set.Icc 1 r
  have hA : A.Finite := (Set.finite_Icc 1 r).image _
  have hA₀ : 0 ∉ A := by
    rintro ⟨a, ha, ha₀⟩
    have ha' : 1 ≤ a := ha.1
    exact (Nat.cast_ne_zero.mpr (by omega)) ha₀
  have hAB₀ : 0 ∉ A * B := by
    rintro ⟨a, ha, b, hb, h⟩
    exact mul_ne_zero (fun e => hA₀ (e ▸ ha)) (fun e => hB₀ (e ▸ hb)) h
  obtain ⟨q, hq, hqT⟩ := hT.2 (A * B) (hA.mul hB) hAB₀
  let S := (fun a : ℚ => a * q) '' A
  refine ⟨S, hA.image _, ?_, ?_, ?_⟩
  · rintro ⟨a, ha, hz⟩
    exact mul_ne_zero (fun e => hA₀ (e ▸ ha)) hq hz
  · refine ⟨fun _ => q, fun J hJ => ?_⟩
    have hlo : 1 ≤ J.card := Finset.card_pos.mpr hJ
    have hhi : J.card ≤ r := by simpa using (Finset.card_le_univ J)
    refine ⟨(J.card : ℚ), ⟨J.card, ⟨hlo, hhi⟩, rfl⟩, ?_⟩
    simp [Finset.sum_const, nsmul_eq_mul]
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    have ht := hqT (a * b) (Set.mul_mem_mul ha hb)
    convert ht using 1
    ring

private theorem construct (k r N : ℕ) (T : Fin k → Set ℚ) (hT : ∀ l, Thick (T l)) :
    ∃ S : Fin k → ℕ → Set ℚ,
      (∀ l j, j < N → S l j ⊆ T l ∧ AdditiveIP r (S l j)) ∧
      ∀ i j, i ≤ j → j < N → ∀ l : ℕ → Fin k,
        (∏ t ∈ Finset.Icc i j, S (l t) t) ⊆ T (l i) := by
  classical
  let Good (i : ℕ) : Prop :=
    ∃ S : Fin k → ℕ → Set ℚ,
      (∀ l j, i ≤ j → j < N → (S l j).Finite ∧ 0 ∉ S l j ∧ AdditiveIP r (S l j)) ∧
      ∀ a j, i ≤ a → a ≤ j → j < N → ∀ l : ℕ → Fin k,
        (∏ t ∈ Finset.Icc a j, S (l t) t) ⊆ T (l a)
  have hgood : Good 0 := by
    refine Nat.decreasingInduction' (P := Good) ?_ (Nat.zero_le N) ?_
    · rintro i hi _ ⟨S, hS, hprod⟩
      let U (t : ℕ) : Set ℚ := ⋃ l, S l t
      let B : Set ℚ := ⋃ j ∈ Set.Ico i N, ∏ t ∈ Finset.Icc (i + 1) j, U t
      have hB : B.Finite := by
        apply (Set.finite_Ico i N).biUnion
        intro j hj
        refine Finset.prod_induction U (fun A : Set ℚ => A.Finite)
          (fun _ _ ha hb => ha.mul hb) (by change ({1} : Set ℚ).Finite; exact Set.finite_singleton _) ?_
        intro t ht
        have ht' := Finset.mem_Icc.mp ht
        apply Set.finite_iUnion
        intro l
        exact (hS l t ht'.1 (lt_of_le_of_lt ht'.2 hj.2)).1
      have hB₀ : 0 ∉ B := by
        intro hz
        simp only [B, Set.mem_iUnion] at hz
        obtain ⟨j, hj, hz⟩ := hz
        obtain ⟨g, hg, hg₀⟩ := (Set.mem_finsetProd _ _ _).mp hz
        apply (Finset.prod_ne_zero_iff.mpr ?_) hg₀
        intro t ht h
        have ht' := Finset.mem_Icc.mp ht
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (hg ht)
        exact (hS l t ht'.1 (lt_of_le_of_lt ht'.2 hj.2)).2.1 (h ▸ hl)
      choose C hCfin hC₀ hCip hC using fun l => choose_ip r (hT l) hB hB₀
      let S' (l : Fin k) (t : ℕ) : Set ℚ := if t = i then C l else S l t
      have same (l : Fin k) (t : ℕ) (ht : i + 1 ≤ t) : S' l t = S l t := by
        simp [S', show t ≠ i by omega]
      refine ⟨S', ?_, ?_⟩
      · intro l j hij hj
        rcases hij.eq_or_lt with rfl | hij
        · simpa [S'] using And.intro (hCfin l) (And.intro (hC₀ l) (hCip l))
        · rw [same l j hij]
          exact hS l j hij hj
      · intro a j hia haj hj l
        rcases hia.eq_or_lt with rfl | hia
        · have hcut : Finset.Icc i j = insert i (Finset.Icc (i + 1) j) := by
            ext t
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hcut, Finset.prod_insert (by simp), show S' (l i) i = C (l i) by simp [S']]
          have htail : (∏ t ∈ Finset.Icc (i + 1) j, S' (l t) t) ⊆ B := by
            intro b hb
            refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨⟨haj, hj⟩, ?_⟩⟩
            refine Set.finsetProd_subset_finsetProd _ _ _ ?_ hb
            intro t ht
            rw [same _ _ (Finset.mem_Icc.mp ht).1]
            exact Set.subset_iUnion (fun m : Fin k => S m t) (l t)
          exact (Set.mul_subset_mul Set.Subset.rfl htail).trans (hC (l i))
        · have he :
              (∏ t ∈ Finset.Icc a j, S' (l t) t) = ∏ t ∈ Finset.Icc a j, S (l t) t := by
            refine Finset.prod_congr rfl fun t ht => same _ _ ?_
            exact le_trans hia (Finset.mem_Icc.mp ht).1
          rw [he]
          exact hprod a j hia haj hj l
    · refine ⟨fun _ _ => ∅, ?_, ?_⟩
      · intro _ j hj hj'
        omega
      · intro a j ha haj hj
        omega
  obtain ⟨S, hS, hprod⟩ := hgood
  refine ⟨S, ?_, fun i j hij hj l => hprod i j (Nat.zero_le i) hij hj l⟩
  intro l j hj
  have hsub := hprod j j (Nat.zero_le j) le_rfl hj (fun _ => l)
  exact ⟨by simpa using hsub, (hS l j (Nat.zero_le j) hj).2.2⟩

end OMA.S_mo_490052

open OMA.S_mo_490052 in
theorem OMA.solution : type_of% @OMA.S_mo_490052.main := construct
