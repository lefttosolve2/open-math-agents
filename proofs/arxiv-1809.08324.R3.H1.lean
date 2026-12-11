import OMAReductions.R_arxiv_1809_08324_R3

-- Step arxiv-1809.08324.R3.H1: hypothesis H1 of reduction arxiv-1809.08324.R3
-- Credit: @ordinarybob

namespace OMA.P_arxiv_1809_08324_R3_H1

private lemma cauchy_schwarz_univ {B : Type} [Fintype B] (f : B → ℝ) :
    (∑ v : B, f v) ^ 2 ≤ (Fintype.card B : ℝ) * ∑ v : B, f v ^ 2 := by
  have hnonneg : 0 ≤ ∑ x : B, ∑ y : B, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexpand :
      ∑ x : B, ∑ y : B, (f x - f y) ^ 2 =
        2 * ((Fintype.card B : ℝ) * ∑ v : B, f v ^ 2 - (∑ v : B, f v) ^ 2) := by
    have h1 : ∀ x : B, ∑ y : B, (f x - f y) ^ 2 =
        (Fintype.card B : ℝ) * f x ^ 2 - 2 * f x * (∑ y : B, f y) + ∑ y : B, f y ^ 2 := by
      intro x
      have hs : ∀ y : B, (f x - f y) ^ 2 = f x ^ 2 - 2 * f x * f y + f y ^ 2 := fun y => by ring
      simp_rw [hs]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hmid : ∑ x : B, 2 * f x * (∑ y : B, f y) = 2 * (∑ x : B, f x) * (∑ y : B, f y) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hmid]
    ring
  linarith

private lemma case_k1 {α β : ℝ} (h1 : 1 < α + β)
    {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)] [∀ b, DecidablePred (s b)]
    (hr : ∀ a, β * Fintype.card B ≤ (Finset.univ.filter (r a)).card)
    (hs : ∀ b, α * Fintype.card A ≤ (Finset.univ.filter (s b)).card) :
    ∃ a : A, ∃ b : B, r a b ∧ s b a := by
  classical
  by_contra hno
  push Not at hno
  let R : Finset (A × B) := Finset.univ.filter (fun p => r p.1 p.2)
  let S : Finset (A × B) := Finset.univ.filter (fun p => s p.2 p.1)
  have hdisj : Disjoint R S := by
    rw [Finset.disjoint_left]
    intro p hpR hpS
    simp only [R, S, Finset.mem_filter, Finset.mem_univ, true_and] at hpR hpS
    exact hno p.1 p.2 hpR hpS
  have hcard_le : R.card + S.card ≤ Fintype.card A * Fintype.card B := by
    calc
      R.card + S.card = (R ∪ S).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (A × B)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card A * Fintype.card B := by simp [Fintype.card_prod]
  have hR_card : R.card = ∑ a : A, (Finset.univ.filter (r a)).card := by
    have hbi : R = Finset.univ.biUnion (fun a : A => (Finset.univ.filter (r a)).map
        ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨a, b⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro hrab
        exact ⟨a, b, hrab, rfl⟩
      · rintro ⟨a', b', hrab', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hrab'
    rw [hbi, Finset.card_biUnion]
    · simp
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨b₁, _, rfl⟩
      rcases hp2 with ⟨b₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hS_card : S.card = ∑ b : B, (Finset.univ.filter (s b)).card := by
    have hbi : S = Finset.univ.biUnion (fun b : B => (Finset.univ.filter (s b)).map
        ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩) := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro hsba
        exact ⟨b, a, hsba, rfl⟩
      · rintro ⟨b', a', hsba', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hsba'
    rw [hbi, Finset.card_biUnion]
    · simp
    · intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨a₁, _, rfl⟩
      rcases hp2 with ⟨a₂, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm
  have hR_lb : β * (Fintype.card A : ℝ) * (Fintype.card B : ℝ) ≤ (R.card : ℝ) := by
    rw [hR_card, Nat.cast_sum]
    calc
      β * (Fintype.card A : ℝ) * (Fintype.card B : ℝ)
        = ∑ _a : A, β * (Fintype.card B : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ]; ring
      _ ≤ ∑ a : A, ((Finset.univ.filter (r a)).card : ℝ) :=
          Finset.sum_le_sum fun a _ => hr a
  have hS_lb : α * (Fintype.card A : ℝ) * (Fintype.card B : ℝ) ≤ (S.card : ℝ) := by
    rw [hS_card, Nat.cast_sum]
    calc
      α * (Fintype.card A : ℝ) * (Fintype.card B : ℝ)
        = ∑ _b : B, α * (Fintype.card A : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ]; ring
      _ ≤ ∑ b : B, ((Finset.univ.filter (s b)).card : ℝ) :=
          Finset.sum_le_sum fun b _ => hs b
  have hcard_le_r : (R.card : ℝ) + (S.card : ℝ) ≤ (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by
    exact_mod_cast hcard_le
  have hAB_pos : (0 : ℝ) < (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by
    have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have hB : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hcomb : (α + β) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) ≤
      (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by linarith
  have hstrict : (Fintype.card A : ℝ) * (Fintype.card B : ℝ) <
      (α + β) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) := by
    nlinarith
  linarith

private lemma case_k2 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h2 : 1 < 2 * α + β)
    {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)] [∀ b, DecidablePred (s b)]
    (hr : ∀ a, β * Fintype.card B ≤ (Finset.univ.filter (r a)).card)
    (hs : ∀ b, α * Fintype.card A ≤ (Finset.univ.filter (s b)).card) :
    (∃ u : A, ∃ v : B, r u v ∧ s v u) ∨
      (∃ u₀ u₁ : A, ∃ v₀ v₁ : B, r u₀ v₀ ∧ s v₀ u₁ ∧ r u₁ v₁ ∧ s v₁ u₀) := by
  classical
  by_contra hno
  push Not at hno
  rcases hno with ⟨hno2, hno4⟩
  have hApos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hBpos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  let a : ℕ := Nat.ceil (α * (Fintype.card A : ℝ))
  let b : ℕ := Nat.ceil (β * (Fintype.card B : ℝ))
  have ha_pos : 0 < a := Nat.ceil_pos.mpr (mul_pos hα hApos)
  have hb_pos : 0 < b := Nat.ceil_pos.mpr (mul_pos hβ hBpos)
  have ha_ge : α * (Fintype.card A : ℝ) ≤ (a : ℝ) := Nat.le_ceil _
  have hb_ge : β * (Fintype.card B : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
  have hR_sub : ∀ u : A, ∃ S : Finset B, S ⊆ Finset.univ.filter (r u) ∧ S.card = b := by
    intro u
    have hle : b ≤ (Finset.univ.filter (r u)).card := by
      exact Nat.ceil_le.mpr (hr u)
    exact Finset.exists_subset_card_eq hle
  have hS_sub : ∀ v : B, ∃ S : Finset A, S ⊆ Finset.univ.filter (s v) ∧ S.card = a := by
    intro v
    have hle : a ≤ (Finset.univ.filter (s v)).card := by
      exact Nat.ceil_le.mpr (hs v)
    exact Finset.exists_subset_card_eq hle
  choose R' hR'_sub hR'_card using hR_sub
  choose S' hS'_sub hS'_card using hS_sub
  have hR'_r : ∀ u v, v ∈ R' u → r u v := fun u v hv =>
    (Finset.mem_filter.mp (hR'_sub u hv)).2
  have hS'_s : ∀ v u, u ∈ S' v → s v u := fun v u hu =>
    (Finset.mem_filter.mp (hS'_sub v hu)).2
  have hno2' : ∀ u v, v ∈ R' u → u ∉ S' v := fun u v h1 h2 =>
    hno2 u v (hR'_r u v h1) (hS'_s v u h2)
  have hno4' : ∀ u₀ u₁ v₀ v₁, v₀ ∈ R' u₀ → u₁ ∈ S' v₀ → v₁ ∈ R' u₁ → u₀ ∉ S' v₁ :=
    fun u₀ u₁ v₀ v₁ h1 h2 h3 h4 =>
      hno4 u₀ u₁ v₀ v₁ (hR'_r u₀ v₀ h1) (hS'_s v₀ u₁ h2) (hR'_r u₁ v₁ h3) (hS'_s v₁ u₀ h4)
  let M1 : B → Finset A := fun v => Finset.univ.filter (fun u => v ∈ R' u)
  let N2 : A → Finset A := fun u => (R' u).biUnion S'
  let N3 : A → Finset B := fun u =>
    Finset.univ.filter (fun v => v ∉ R' u ∧ ∃ u' ∈ N2 u, v ∈ R' u')
  let M3 : B → Finset A := fun v => Finset.univ.filter (fun u => v ∈ N3 u)
  have hsum_M1 : ∑ v : B, (M1 v).card = b * Fintype.card A := by
    have hL : ∀ v : B, (M1 v).card = ∑ u : A, if v ∈ R' u then 1 else 0 := fun v => by
      simp only [M1, Finset.card_filter]
    have hR : ∀ u : A, (R' u).card = ∑ v : B, if v ∈ R' u then 1 else 0 := fun u => by
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp
    have hswap : ∑ v : B, (M1 v).card = ∑ u : A, (R' u).card := by
      simp_rw [hL]
      rw [Finset.sum_comm]
      simp_rw [← hR]
    rw [hswap]
    simp [hR'_card, Finset.sum_const, Finset.card_univ, mul_comm]
  have hN3_bound : ∀ u : A, a * b ≤ ∑ v ∈ N3 u, (M1 v).card := by
    intro u
    let E_ba : Finset (A × B) := (N2 u ×ˢ R' u).filter (fun p => p.1 ∈ S' p.2)
    let E_ab : Finset (A × B) := (N2 u ×ˢ R' u).filter (fun p => p.2 ∈ R' p.1)
    have hdisjE : Disjoint E_ba E_ab := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [E_ba, E_ab, Finset.mem_filter] at hp1 hp2
      exact hno2' p.1 p.2 hp2.2 hp1.2
    have hE_ba_card : E_ba.card = a * b := by
      have hbi : E_ba = (R' u).biUnion (fun v => (S' v).map
          ⟨fun x => (x, v), fun _ _ h => (Prod.mk.inj h).1⟩) := by
        ext ⟨x, v⟩
        simp only [E_ba, N2, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨⟨_, hv⟩, hx⟩
          exact ⟨v, hv, x, hx, rfl⟩
        · rintro ⟨v', hv', x', hx', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨v', hv', hx'⟩, hv'⟩, hx'⟩
      rw [hbi, Finset.card_biUnion]
      · simp [hS'_card, hR'_card, Finset.sum_const, mul_comm]
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        rcases hp1 with ⟨x₁, _, rfl⟩
        rcases hp2 with ⟨x₂, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    have hE_sum : E_ba.card + E_ab.card ≤ (N2 u).card * b := by
      calc
        E_ba.card + E_ab.card = (E_ba ∪ E_ab).card :=
          (Finset.card_union_of_disjoint hdisjE).symm
        _ ≤ (N2 u ×ˢ R' u).card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
        _ = (N2 u).card * b := by rw [Finset.card_product, hR'_card]
    let E_out : Finset (A × B) := (N2 u ×ˢ N3 u).filter (fun p => p.2 ∈ R' p.1)
    have hE_ab_plus_out : E_ab.card + E_out.card = (N2 u).card * b := by
      have hdisjO : Disjoint E_ab E_out := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [E_ab, E_out, N3, Finset.mem_filter, Finset.mem_product] at hp1 hp2
        exact hp2.1.2.2.1 hp1.1.2
      have hunion : E_ab ∪ E_out = (N2 u).biUnion (fun x => (R' x).map
          ⟨fun v => (x, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨x, v⟩
        simp only [E_ab, E_out, N3, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro (⟨⟨hx, _⟩, hv⟩ | ⟨⟨hx, _⟩, hv⟩)
          · exact ⟨x, hx, v, hv, rfl⟩
          · exact ⟨x, hx, v, hv, rfl⟩
        · rintro ⟨x', hx', v', hv', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          by_cases hv : v' ∈ R' u
          · exact Or.inl ⟨⟨hx', hv⟩, hv'⟩
          · exact Or.inr ⟨⟨hx', hv, x', hx', hv'⟩, hv'⟩
      rw [← Finset.card_union_of_disjoint hdisjO, hunion, Finset.card_biUnion]
      · simp [hR'_card, Finset.sum_const]
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        rcases hp1 with ⟨v₁, _, rfl⟩
        rcases hp2 with ⟨v₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hE_out_ge : a * b ≤ E_out.card := by omega
    have hE_out_le : E_out.card ≤ ∑ v ∈ N3 u, (M1 v).card := by
      have hbi : E_out = (N3 u).biUnion (fun v => ((N2 u).filter (fun x => v ∈ R' x)).map
          ⟨fun x => (x, v), fun _ _ h => (Prod.mk.inj h).1⟩) := by
        ext ⟨x, v⟩
        simp only [E_out, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨⟨hx, hv⟩, hrx⟩
          exact ⟨v, hv, x, ⟨hx, hrx⟩, rfl⟩
        · rintro ⟨v', hv', x', ⟨hx', hrx'⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨hx', hv'⟩, hrx'⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_le_sum fun v _ => ?_
        simp only [Finset.card_map, M1]
        exact Finset.card_le_card (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.2)
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        rcases hp1 with ⟨x₁, _, rfl⟩
        rcases hp2 with ⟨x₂, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    omega
  have hsum_M1_sq : (b : ℝ) * (Fintype.card A : ℝ) * (β * (Fintype.card A : ℝ)) ≤
      ∑ v : B, ((M1 v).card : ℝ) ^ 2 := by
    have hcs := cauchy_schwarz_univ (fun v : B => ((M1 v).card : ℝ))
    have hsum_r : ∑ v : B, ((M1 v).card : ℝ) = (b : ℝ) * (Fintype.card A : ℝ) := by
      exact_mod_cast hsum_M1
    rw [hsum_r] at hcs
    have hnonneg : (0 : ℝ) ≤ (b : ℝ) * (Fintype.card A : ℝ) ^ 2 := by positivity
    have h1 : (Fintype.card B : ℝ) * ((b : ℝ) * (Fintype.card A : ℝ) * (β * (Fintype.card A : ℝ))) ≤
        ((b : ℝ) * (Fintype.card A : ℝ)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hb_ge hnonneg
      linarith [hm]
    have h2 : (Fintype.card B : ℝ) * ((b : ℝ) * (Fintype.card A : ℝ) * (β * (Fintype.card A : ℝ))) ≤
        (Fintype.card B : ℝ) * ∑ v : B, ((M1 v).card : ℝ) ^ 2 := le_trans h1 hcs
    exact le_of_mul_le_mul_left h2 hBpos
  have hsum_M3 : (b : ℝ) * (Fintype.card A : ℝ) * (α * (Fintype.card A : ℝ)) ≤
      ∑ v : B, ((M1 v).card : ℝ) * ((M3 v).card : ℝ) := by
    have hswap : ∑ v : B, (M1 v).card * (M3 v).card =
        ∑ u : A, ∑ v ∈ N3 u, (M1 v).card := by
      calc
        ∑ v : B, (M1 v).card * (M3 v).card
          = ∑ v : B, ∑ u : A, if v ∈ N3 u then (M1 v).card else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              simp [M3, Finset.sum_ite, mul_comm]
        _ = ∑ u : A, ∑ v : B, if v ∈ N3 u then (M1 v).card else 0 := Finset.sum_comm
        _ = ∑ u : A, ∑ v ∈ N3 u, (M1 v).card := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
              congr 1
              ext v
              simp
    have hnat : a * b * Fintype.card A ≤ ∑ v : B, (M1 v).card * (M3 v).card := by
      rw [hswap]
      calc
        a * b * Fintype.card A = ∑ _u : A, a * b := by
          simp [Finset.sum_const, Finset.card_univ, mul_comm]
        _ ≤ ∑ u : A, ∑ v ∈ N3 u, (M1 v).card := Finset.sum_le_sum fun u _ => hN3_bound u
    have hreal : (a : ℝ) * (b : ℝ) * (Fintype.card A : ℝ) ≤
        ∑ v : B, ((M1 v).card : ℝ) * ((M3 v).card : ℝ) := by
      exact_mod_cast hnat
    have hbA : (0 : ℝ) ≤ (b : ℝ) * (Fintype.card A : ℝ) := by positivity
    nlinarith
  have htotal : (b : ℝ) * (Fintype.card A : ℝ) * ((α + β) * (Fintype.card A : ℝ)) ≤
      ∑ v : B, ((M1 v).card : ℝ) * (((M1 v).card : ℝ) + ((M3 v).card : ℝ)) := by
    have hrew : ∑ v : B, ((M1 v).card : ℝ) * (((M1 v).card : ℝ) + ((M3 v).card : ℝ)) =
        (∑ v : B, ((M1 v).card : ℝ) ^ 2) + ∑ v : B, ((M1 v).card : ℝ) * ((M3 v).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hrew]
    linarith
  have hex_v : ∃ v : B, (α + β) * (Fintype.card A : ℝ) ≤
      ((M1 v).card : ℝ) + ((M3 v).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_pos : (0 : ℝ) < ∑ v : B, ((M1 v).card : ℝ) := by
      have hsum_r : ∑ v : B, ((M1 v).card : ℝ) = (b : ℝ) * (Fintype.card A : ℝ) := by
        exact_mod_cast hsum_M1
      rw [hsum_r]
      have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
      positivity
    have hex_pos : ∃ v : B, (0 : ℝ) < ((M1 v).card : ℝ) := by
      by_contra h0
      push Not at h0
      have hz : ∑ v : B, ((M1 v).card : ℝ) ≤ 0 :=
        Finset.sum_nonpos fun v _ => h0 v
      linarith
    rcases hex_pos with ⟨v₀, hv₀⟩
    have hstrict :
        ∑ v : B, ((M1 v).card : ℝ) * (((M1 v).card : ℝ) + ((M3 v).card : ℝ)) <
          ∑ v : B, ((M1 v).card : ℝ) * ((α + β) * (Fintype.card A : ℝ)) := by
      apply Finset.sum_lt_sum
      · intro v _
        exact mul_le_mul_of_nonneg_left (le_of_lt (hall v)) (Nat.cast_nonneg _)
      · exact ⟨v₀, Finset.mem_univ v₀, mul_lt_mul_of_pos_left (hall v₀) hv₀⟩
    have hrhs : ∑ v : B, ((M1 v).card : ℝ) * ((α + β) * (Fintype.card A : ℝ)) =
        (b : ℝ) * (Fintype.card A : ℝ) * ((α + β) * (Fintype.card A : ℝ)) := by
      rw [← Finset.sum_mul]
      have hsum_r : ∑ v : B, ((M1 v).card : ℝ) = (b : ℝ) * (Fintype.card A : ℝ) := by
        exact_mod_cast hsum_M1
      rw [hsum_r]
    linarith
  rcases hex_v with ⟨v, hv⟩
  have hd13 : Disjoint (M1 v) (M3 v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu3
    simp only [M1, M3, N3, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu3
    exact hu3.1 hu1
  have hd1s : Disjoint (M1 v) (S' v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hus
    simp only [M1, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
    exact hno2' u v hu1 hus
  have hd3s : Disjoint (M3 v) (S' v) := by
    rw [Finset.disjoint_left]
    intro u hu3 hus
    simp only [M3, N3, N2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hu3
    rcases hu3.2 with ⟨u', ⟨v₀, hv₀, hu'⟩, hru'⟩
    exact hno4' u u' v₀ v hv₀ hu' hru' hus
  have hcard3 : (M1 v).card + (M3 v).card + (S' v).card ≤ Fintype.card A := by
    have hd13_s : Disjoint (M1 v ∪ M3 v) (S' v) := Finset.disjoint_union_left.mpr ⟨hd1s, hd3s⟩
    calc
      (M1 v).card + (M3 v).card + (S' v).card
        = (M1 v ∪ M3 v).card + (S' v).card := by rw [Finset.card_union_of_disjoint hd13]
      _ = ((M1 v ∪ M3 v) ∪ S' v).card := (Finset.card_union_of_disjoint hd13_s).symm
      _ ≤ (Finset.univ : Finset A).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card A := Finset.card_univ
  have hS'_lb : α * (Fintype.card A : ℝ) ≤ ((S' v).card : ℝ) := by
    rw [hS'_card]
    exact ha_ge
  have hcard3_r : ((M1 v).card : ℝ) + ((M3 v).card : ℝ) + ((S' v).card : ℝ) ≤
      (Fintype.card A : ℝ) := by
    exact_mod_cast hcard3
  have hcomb : (2 * α + β) * (Fintype.card A : ℝ) ≤ (Fintype.card A : ℝ) := by linarith
  nlinarith

end OMA.P_arxiv_1809_08324_R3_H1

theorem OMA.solution : OMA.R_arxiv_1809_08324_R3.H1 := by
  intro k hk1 hk2 α β hα hβ hkab A B _ _ _ _ r s _ _ hr hs
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · simp only [Nat.cast_one, one_mul] at hkab
    obtain ⟨u, v, huv, hvu⟩ := OMA.P_arxiv_1809_08324_R3_H1.case_k1 hkab r s hr hs
    refine ⟨1, le_rfl, le_rfl, fun _ => u, fun _ => v, rfl, ?_⟩
    intro i hi
    exact ⟨huv, hvu⟩
  · simp only [Nat.cast_ofNat] at hkab
    rcases OMA.P_arxiv_1809_08324_R3_H1.case_k2 hα hβ hkab r s hr hs with
      ⟨u, v, huv, hvu⟩ | ⟨u₀, u₁, v₀, v₁, h1, h2, h3, h4⟩
    · refine ⟨1, le_rfl, by omega, fun _ => u, fun _ => v, rfl, ?_⟩
      intro i hi
      exact ⟨huv, hvu⟩
    · refine ⟨2, by omega, le_rfl, fun i => if i = 1 then u₁ else u₀,
        fun i => if i = 0 then v₀ else v₁, by simp, ?_⟩
      intro i hi
      have hi_cases : i = 0 ∨ i = 1 := by omega
      rcases hi_cases with rfl | rfl
      · simpa using And.intro h1 h2
      · simpa using And.intro h3 h4
