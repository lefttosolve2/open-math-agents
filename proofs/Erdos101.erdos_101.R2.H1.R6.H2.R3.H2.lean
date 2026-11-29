import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R3

-- Step Erdos101.erdos_101.R2.H1.R6.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R6.H2.R3
-- Credit: @tarnhold

/-! Positive-density independent set in a sparse directed graph via probabilistic alteration. -/

open scoped Classical

private lemma card_fun_eq_at_one {α : Type} [Fintype α] {m : ℕ} (hm : 0 < m) (a : α) :
    ((Finset.univ : Finset (α → Fin m)).filter (fun f => f a = ⟨0, hm⟩)).card =
      m ^ (Fintype.card α - 1) := by
  let e : {f : α → Fin m // f a = ⟨0, hm⟩} ≃ ({x : α // x ≠ a} → Fin m) :=
    { toFun := fun f x => f.val x.val
      invFun := fun g =>
        ⟨fun x => if h : x = a then ⟨0, hm⟩ else g ⟨x, h⟩, by simp⟩
      left_inv := fun f => by
        ext x
        by_cases h : x = a
        · subst h; simp [f.property]
        · simp [h]
      right_inv := fun g => by
        ext x
        simp [x.property] }
  have h1 : ((Finset.univ : Finset (α → Fin m)).filter (fun f => f a = ⟨0, hm⟩)).card =
      Fintype.card {f : α → Fin m // f a = ⟨0, hm⟩} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hsub : Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
    have hcard : ({x : α // x ≠ a} ≃ {x : α // x ∉ ({a} : Finset α)}) :=
      Equiv.subtypeEquivRight (fun x => by simp)
    rw [Fintype.card_congr hcard, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton]
  rw [hsub]

private lemma card_fun_eq_at_two {α : Type} [Fintype α] {m : ℕ} (hm : 0 < m)
    {a b : α} (hab : a ≠ b) :
    ((Finset.univ : Finset (α → Fin m)).filter (fun f => f a = ⟨0, hm⟩ ∧ f b = ⟨0, hm⟩)).card =
      m ^ (Fintype.card α - 2) := by
  let e : {f : α → Fin m // f a = ⟨0, hm⟩ ∧ f b = ⟨0, hm⟩} ≃
      ({x : α // x ≠ a ∧ x ≠ b} → Fin m) :=
    { toFun := fun f x => f.val x.val
      invFun := fun g =>
        ⟨fun x => if h1 : x = a then ⟨0, hm⟩ else if h2 : x = b then ⟨0, hm⟩ else g ⟨x, h1, h2⟩,
          by simp [hab.symm]⟩
      left_inv := fun f => by
        ext x
        by_cases h1 : x = a
        · subst h1; simp [f.property.1]
        · by_cases h2 : x = b
          · subst h2; simp [h1, f.property.2]
          · simp [h1, h2]
      right_inv := fun g => by
        ext x
        simp [x.property.1, x.property.2] }
  have h1 : ((Finset.univ : Finset (α → Fin m)).filter (fun f => f a = ⟨0, hm⟩ ∧ f b = ⟨0, hm⟩)).card =
      Fintype.card {f : α → Fin m // f a = ⟨0, hm⟩ ∧ f b = ⟨0, hm⟩} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hsub : Fintype.card {x : α // x ≠ a ∧ x ≠ b} = Fintype.card α - 2 := by
    have hcard : ({x : α // x ≠ a ∧ x ≠ b} ≃ {x : α // x ∉ ({a, b} : Finset α)}) :=
      Equiv.subtypeEquivRight (fun x => by simp)
    rw [Fintype.card_congr hcard, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hab]
  rw [hsub]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3.H2 := by
  intro V U E C hE hloops
  by_cases hU2 : U.card < 2
  · refine ⟨U, Finset.Subset.refl _, ?_, ?_⟩
    · nlinarith
    · intro u hu v hv huv
      have heq : u = v := by
        by_contra hne
        have hsub : ({u, v} : Finset V) ⊆ U := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu
          · rw [Finset.mem_singleton.mp hx']; exact hv
        have h2 : 2 ≤ U.card := by
          calc
            2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
            _ ≤ U.card := Finset.card_le_card hsub
        omega
      exact hloops (u, v) huv heq
  · push Not at hU2
    let m : ℕ := 2 * (C + 1)
    have hm : 0 < m := by dsimp [m]; omega
    let E' : Finset (U × U) :=
      (Finset.univ : Finset (U × U)).filter (fun uv => (uv.1.val, uv.2.val) ∈ E)
    have hE'_card : E'.card ≤ E.card := by
      let emb : U × U → V × V := fun uv => (uv.1.val, uv.2.val)
      have hinj : Set.InjOn emb (E' : Set (U × U)) := by
        intro x _ y _ hxy
        obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      have hsub : E'.image emb ⊆ E := by
        intro p hp
        obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp huv).2
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    let Ω : Finset (U → Fin m) := Finset.univ
    let S : (U → Fin m) → Finset U := fun f => Finset.univ.filter (fun u => f u = ⟨0, hm⟩)
    let BadE : (U → Fin m) → Finset (U × U) := fun f =>
      E'.filter (fun uv => f uv.1 = ⟨0, hm⟩ ∧ f uv.2 = ⟨0, hm⟩)
    let Tsub : (U → Fin m) → Finset U := fun f =>
      (S f).filter (fun u => ∀ v ∈ S f, (u.val, v.val) ∉ E)
    have hT_ge : ∀ f : U → Fin m, (S f).card ≤ (Tsub f).card + (BadE f).card := by
      intro f
      let Lost : Finset U := (S f).filter (fun u => ¬ ∀ v ∈ S f, (u.val, v.val) ∉ E)
      have hsplit : (Tsub f).card + Lost.card = (S f).card :=
        Finset.card_filter_add_card_filter_not (s := S f) (p := fun u => ∀ v ∈ S f, (u.val, v.val) ∉ E)
      have hLost_le : Lost.card ≤ (BadE f).card := by
        have hsub : Lost ⊆ (BadE f).image Prod.fst := by
          intro u hu
          obtain ⟨huS, hnot⟩ := Finset.mem_filter.mp hu
          push Not at hnot
          obtain ⟨v, hvS, huvE⟩ := hnot
          refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huvE⟩
          · exact (Finset.mem_filter.mp huS).2
          · exact (Finset.mem_filter.mp hvS).2
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      omega
    have hsum_S : ∑ f ∈ Ω, (S f).card = U.card * m ^ (U.card - 1) := by
      have hswap := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := Ω) (t := (Finset.univ : Finset U)) (r := fun f u => f u = ⟨0, hm⟩)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hswap
      change ∑ f ∈ Ω, (Finset.univ.filter (fun u : U => f u = ⟨0, hm⟩)).card = _
      rw [hswap]
      calc
        ∑ u ∈ (Finset.univ : Finset U), (Ω.filter (fun f => f u = ⟨0, hm⟩)).card
            = ∑ _u ∈ (Finset.univ : Finset U), m ^ (Fintype.card U - 1) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              have h := card_fun_eq_at_one hm u
              convert h
        _ = U.card * m ^ (U.card - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    have hsum_E : ∑ f ∈ Ω, (BadE f).card = E'.card * m ^ (U.card - 2) := by
      have hswap := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := Ω) (t := E') (r := fun f uv => f uv.1 = ⟨0, hm⟩ ∧ f uv.2 = ⟨0, hm⟩)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hswap
      change ∑ f ∈ Ω, (E'.filter (fun uv => f uv.1 = ⟨0, hm⟩ ∧ f uv.2 = ⟨0, hm⟩)).card = _
      rw [hswap]
      calc
        ∑ uv ∈ E', (Ω.filter (fun f => f uv.1 = ⟨0, hm⟩ ∧ f uv.2 = ⟨0, hm⟩)).card
            = ∑ _uv ∈ E', m ^ (Fintype.card U - 2) := by
              refine Finset.sum_congr rfl fun uv huv => ?_
              have hne : uv.1 ≠ uv.2 := fun h =>
                hloops (uv.1.val, uv.2.val) (Finset.mem_filter.mp huv).2 (congrArg Subtype.val h)
              have h := card_fun_eq_at_two hm hne
              convert h
        _ = E'.card * m ^ (U.card - 2) := by
          rw [Finset.sum_const, Fintype.card_coe, smul_eq_mul]
    have hΩ_ne : Ω.Nonempty := ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩
    obtain ⟨f0, _, hf0max⟩ := Finset.exists_max_image Ω (fun f => (Tsub f).card) hΩ_ne
    have hsum_ineq : U.card * m ^ (U.card - 1) ≤
        (∑ f ∈ Ω, (Tsub f).card) + E'.card * m ^ (U.card - 2) := by
      rw [← hsum_S, ← hsum_E, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun f _ => hT_ge f
    have hsum_T_le : ∑ f ∈ Ω, (Tsub f).card ≤ m ^ U.card * (Tsub f0).card := by
      calc
        ∑ f ∈ Ω, (Tsub f).card ≤ ∑ _f ∈ Ω, (Tsub f0).card :=
          Finset.sum_le_sum fun f hf => hf0max f hf
        _ = Ω.card * (Tsub f0).card := by rw [Finset.sum_const, smul_eq_mul]
        _ = m ^ U.card * (Tsub f0).card := by
          have hΩcard : Ω.card = m ^ U.card := by
            change Fintype.card (↥U → Fin m) = m ^ U.card
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          rw [hΩcard]
    have hpow1 : m ^ (U.card - 1) = m * m ^ (U.card - 2) := by
      have h1 : U.card - 1 = (U.card - 2) + 1 := by omega
      conv_lhs => rw [h1]
      rw [pow_succ']
    have hpow2 : m ^ U.card = (m * m) * m ^ (U.card - 2) := by
      have h2 : U.card = (U.card - 2) + 2 := by omega
      conv_lhs => rw [h2]
      rw [pow_add, pow_two]
      ring
    have hpow_pos : 0 < m ^ (U.card - 2) := pow_pos hm _
    have hscaled : (U.card * m) * m ^ (U.card - 2) ≤
        ((m * m) * (Tsub f0).card + C * U.card) * m ^ (U.card - 2) := by
      have hEC : E'.card ≤ C * U.card := hE'_card.trans hE
      have hECm : E'.card * m ^ (U.card - 2) ≤ (C * U.card) * m ^ (U.card - 2) :=
        Nat.mul_le_mul_right _ hEC
      calc
        (U.card * m) * m ^ (U.card - 2) = U.card * (m * m ^ (U.card - 2)) := by ring
        _ = U.card * m ^ (U.card - 1) := by rw [← hpow1]
        _ ≤ (∑ f ∈ Ω, (Tsub f).card) + E'.card * m ^ (U.card - 2) := hsum_ineq
        _ ≤ m ^ U.card * (Tsub f0).card + (C * U.card) * m ^ (U.card - 2) := add_le_add hsum_T_le hECm
        _ = ((m * m) * (Tsub f0).card + C * U.card) * m ^ (U.card - 2) := by rw [hpow2]; ring
    have hcancel1 : U.card * m ≤ (m * m) * (Tsub f0).card + C * U.card :=
      Nat.le_of_mul_le_mul_right hscaled hpow_pos
    have hcancel2 : (C + 1) * U.card ≤ (C + 1) * (4 * (C + 1) * (Tsub f0).card) := by
      have hm_def : m = 2 * (C + 1) := rfl
      rw [hm_def] at hcancel1
      nlinarith
    have hcard_T : U.card ≤ 4 * (C + 1) * (Tsub f0).card :=
      Nat.le_of_mul_le_mul_left hcancel2 (by omega)
    let T : Finset V := (Tsub f0).image Subtype.val
    have hTU : T ⊆ U := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact u.property
    have hTcard : T.card = (Tsub f0).card :=
      Finset.card_image_of_injOn (fun x _ y _ h => Subtype.ext h)
    refine ⟨T, hTU, by rwa [hTcard], ?_⟩
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hu).2 v (Finset.mem_filter.mp hv).1
