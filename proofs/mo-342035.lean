import OMAStatements.S_mo_342035

namespace OMA.P_mo_342035

open OMA.S_mo_342035

theorem solution : type_of% @OMA.S_mo_342035.main := by
  intro G _ _ H _ _
  classical
  let _ : Fintype G := Fintype.ofFinite G
  -- Build a generating finset S with 2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G))!
  have hex : ∀ (k : ℕ) (S : Finset G),
      2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G)) →
      Nat.card G - Nat.card (Subgroup.closure (S : Set G)) ≤ k →
      ∃ T : Finset G, 2 ^ T.card ≤ Nat.card G ∧ Subgroup.closure (T : Set G) = ⊤ := by
    intro k
    induction k with
    | zero =>
      intro S hpow hdiff
      have hcard_le : Nat.card (Subgroup.closure (S : Set G)) ≤ Nat.card G :=
        Subgroup.card_le_card_group _
      have hcard_eq : Nat.card (Subgroup.closure (S : Set G)) = Nat.card G := by omega
      have htop : Subgroup.closure (S : Set G) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hfin_eq : (Subgroup.closure (S : Set G) : Set G) = Set.univ := by
          refine Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) (Set.subset_univ _) ?_
          rw [Nat.card_coe_set_eq, Set.ncard_univ]
          exact hcard_eq.ge
        have : x ∈ (Subgroup.closure (S : Set G) : Set G) := hfin_eq ▸ Set.mem_univ x
        exact this
      exact ⟨S, hpow.trans hcard_le, htop⟩
    | succ k ih =>
      intro S hpow hdiff
      by_cases htop : Subgroup.closure (S : Set G) = ⊤
      · exact ⟨S, hpow.trans (Subgroup.card_le_card_group _), htop⟩
      · have hex_g : ∃ g : G, g ∉ Subgroup.closure (S : Set G) := by
          by_contra hall
          push Not at hall
          exact htop (eq_top_iff.mpr fun g _ => hall g)
        obtain ⟨g, hg⟩ := hex_g
        have hgS : g ∉ S := fun h => hg (Subgroup.subset_closure h)
        let S' : Finset G := insert g S
        let K := Subgroup.closure (S : Set G)
        let K' := Subgroup.closure (S' : Set G)
        have hKK' : K < K' := by
          refine lt_of_le_of_ne (Subgroup.closure_mono (by simp [S'])) ?_
          intro heq
          have hgK' : g ∈ K' := Subgroup.subset_closure (by simp [S'])
          rw [← heq] at hgK'
          exact hg hgK'
        -- |K'| ≥ 2 * |K| since K < K' and |K| ∣ |K'|!
        have hdvd : Nat.card K ∣ Nat.card K' := Subgroup.card_dvd_of_le hKK'.le
        have hlt_card : Nat.card K < Nat.card K' := by
          by_contra hge
          push Not at hge
          have heq : (K : Set G) = (K' : Set G) :=
            Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hKK'.le (by
              simpa [Nat.card_coe_set_eq] using hge)
          exact hKK'.ne (SetLike.coe_injective heq)
        have h2K : 2 * Nat.card K ≤ Nat.card K' := by
          obtain ⟨q, hq⟩ := hdvd
          have hq2 : 2 ≤ q := by
            rcases eq_or_ne q 0 with rfl | hq0
            · have : 0 < Nat.card K' := Nat.card_pos; omega
            · rcases eq_or_ne q 1 with rfl | hq1
              · omega
              · omega
          nlinarith
        have hpow' : 2 ^ S'.card ≤ Nat.card K' := by
          rw [Finset.card_insert_of_notMem hgS, pow_succ']
          exact (Nat.mul_le_mul_left 2 hpow).trans h2K
        have hK_pos : 0 < Nat.card K := Nat.card_pos
        have hK'_le : Nat.card K' ≤ Nat.card G := Subgroup.card_le_card_group K'
        dsimp only [K, K'] at hlt_card hK'_le
        exact ih S' hpow' (by omega)
  obtain ⟨S, hpow, htop⟩ := hex (Nat.card G) ∅ (by simp) (by omega)
  have hcard_log : S.card ≤ Nat.log 2 (Nat.card G) :=
    Nat.le_log_of_pow_le (by norm_num) hpow
  refine ⟨S, hcard_log, fun f => ?_⟩
  constructor
  · intro hf
    exact ⟨by
      have h1 := hf 1 1
      rw [mul_one] at h1
      exact mul_left_cancel (by rw [mul_one]; exact h1.symm),
      fun x s _ => hf x s⟩
  · rintro ⟨hf1, hfs⟩
    -- Every y ∈ G is a product of elements of S (since G is finite and S generates G)!
    -- First show closure under right-multiplication by any s ∈ S, and by induction by s^k, hence s⁻¹!
    have hmul_S : ∀ s ∈ S, ∀ x : G, f (x * s) = f x * f s := fun s hs x => hfs x s hs
    -- The set P = {y : G | ∀ x : G, f (x * y) = f x * f y} is a subgroup of G containing S!
    let P : Subgroup G :=
      { carrier := {y : G | ∀ x : G, f (x * y) = f x * f y}
        one_mem' := fun x => by simp [hf1]
        mul_mem' := fun {a b} ha hb x => by
          rw [← mul_assoc, hb (x * a), ha x, mul_assoc, ← hb a]
        inv_mem' := fun {a} ha x => by
          have hord : 0 < orderOf a := orderOf_pos a
          have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
            have h1 : a * a ^ (orderOf a - 1) = 1 := by
              rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
            exact (eq_inv_of_mul_eq_one_right h1).symm
          -- Prove by induction on k that a^k ∈ P
          have hpow_mem : ∀ k : ℕ, ∀ z : G, f (z * a ^ k) = f z * f (a ^ k) := by
            intro k
            induction k with
            | zero => intro z; simp [hf1]
            | succ k ih =>
              intro z
              rw [pow_succ, ← mul_assoc, ha (z * a ^ k), ih z, mul_assoc, ← ha (a ^ k)]
          rw [hinv]
          exact hpow_mem (orderOf a - 1) x }
    have hSP : (S : Set G) ⊆ P := fun s hs => hmul_S s hs
    have hP_top : P = ⊤ := eq_top_iff.mpr (htop ▸ (Subgroup.closure_le P).mpr hSP)
    intro x y
    have hyP : y ∈ P := hP_top ▸ Subgroup.mem_top y
    exact hyP x

end OMA.P_mo_342035

theorem OMA.solution : type_of% @OMA.S_mo_342035.main :=
  OMA.P_mo_342035.solution
