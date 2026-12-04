import OMAStatements.S_mo_79646

open Set
open scoped BigOperators

namespace OMA.S_mo_79646

private lemma isClosed_polytope {ι : Type} [Fintype ι] [PartialOrder ι] :
    IsClosed (polytope ι) := by
  have heq : polytope ι =
      (⋂ i : ι, (fun x : ι → ℝ => x i) ⁻¹' Icc 0 1) ∩
      (⋂ p : {p : ι × ι // p.1 ≤ p.2}, {x : ι → ℝ | x p.val.1 ≤ x p.val.2}) := by
    ext x
    simp [polytope]
  rw [heq]
  refine (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)).inter ?_
  exact isClosed_iInter fun p => isClosed_le (continuous_apply p.val.1) (continuous_apply p.val.2)

private lemma openPolytope_subset_interior {ι : Type} [Fintype ι] [PartialOrder ι] :
    {x : ι → ℝ | (∀ i, 0 < x i ∧ x i < 1) ∧ ∀ i j, i < j → x i < x j} ⊆
      interior (polytope ι) := by
  refine interior_maximal ?_ ?_
  · rintro x ⟨h01, hlt⟩
    refine ⟨fun i => ⟨(h01 i).1.le, (h01 i).2.le⟩, fun i j hij => ?_⟩
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact (hlt i j h).le
  · have heq : {x : ι → ℝ | (∀ i, 0 < x i ∧ x i < 1) ∧ ∀ i j, i < j → x i < x j} =
        (⋂ i : ι, (fun x : ι → ℝ => x i) ⁻¹' Ioo 0 1) ∩
        (⋂ p : {p : ι × ι // p.1 < p.2}, {x : ι → ℝ | x p.val.1 < x p.val.2}) := by
      ext x
      simp [Set.mem_Ioo]
    rw [heq]
    refine (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)).inter ?_
    exact isOpen_iInter_of_finite fun p =>
      isOpen_lt (continuous_apply p.val.1) (continuous_apply p.val.2)

private lemma card_finset_of_fixed_coord {ι : Type} [Fintype ι] [DecidableEq ι]
    {d k : ℕ} (hcard : Fintype.card ι = d + 1)
    (j : ι) (S : Finset (ι → Fin k))
    (hinj : ∀ a ∈ S, ∀ b ∈ S, (∀ r ≠ j, a r = b r) → a = b) :
    S.card ≤ k ^ d := by
  let f : S → ({r : ι // r ≠ j} → Fin k) := fun a r => a.1 r.1
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    refine hinj a.1 a.2 b.1 b.2 fun r hr => ?_
    exact congrFun hab ⟨r, hr⟩
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hle
  have hsub : Fintype.card {r : ι // r ≠ j} = d := by
    change Fintype.card {r : ι // ¬ r = j} = d
    rw [Fintype.card_subtype_compl (fun r : ι => r = j), hcard, Fintype.card_unique]
    omega
  rwa [hsub] at hle

private lemma exists_linear_extension :
    ∀ (n : ℕ) (α : Type) [Fintype α] [PartialOrder α], Fintype.card α = n →
      ∃ e : α ≃ Fin n, ∀ x y : α, x ≤ y → e x ≤ e y := by
  intro n
  induction n with
  | zero =>
    intro α _ _ hcard
    refine ⟨Fintype.equivFinOfCardEq hcard, fun x => ?_⟩
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    exact (IsEmpty.false x).elim
  | succ n ih =>
    intro α _ _ hcard
    classical
    have hne : (Finset.univ : Finset α).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
    obtain ⟨m, _, hm_min⟩ := Finset.exists_minimal hne
    have hcard' : Fintype.card {x : α // x ≠ m} = n := by
      change Fintype.card {x : α // ¬ x = m} = n
      rw [Fintype.card_subtype_compl (fun x : α => x = m), hcard, Fintype.card_unique]
      omega
    obtain ⟨e', he'_mono⟩ := ih {x : α // x ≠ m} hcard'
    let toFun : α → Fin (n + 1) := fun x =>
      if h : x = m then 0 else (e' ⟨x, h⟩).succ
    let invFun : Fin (n + 1) → α :=
      Fin.cases m (fun j => (e'.symm j).1)
    have hleft : Function.LeftInverse invFun toFun := by
      intro x
      dsimp only [toFun, invFun]
      split_ifs with h
      · subst h; simp
      · simp
    have hright : Function.RightInverse invFun toFun := by
      intro j
      refine Fin.cases ?_ ?_ j
      · simp [toFun, invFun]
      · intro i
        simp only [invFun, Fin.cases_succ, toFun]
        have hne' : (e'.symm i).1 ≠ m := (e'.symm i).2
        simp [hne']
    refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
    intro x y hxy
    dsimp only [Equiv.coe_fn_mk, toFun]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Fin.zero_le _
    · exfalso
      rw [hy] at hxy
      have hle_m : m ≤ x := hm_min (Finset.mem_univ x) hxy
      exact hx (le_antisymm hxy hle_m)
    · exact Fin.succ_le_succ_iff.mpr (he'_mono ⟨x, hx⟩ ⟨y, hy⟩ hxy)

private lemma solution_proof :
    ∀ (ι : Type) [Fintype ι] [PartialOrder ι] (d k : ℕ),
      Fintype.card ι = d + 1 → 0 < k →
      ({a : ι → Fin k | (cell a ∩ frontier (polytope ι)).Nonempty}).ncard
          ≤ (2 * (d + 1) + 3 * (d + 1) ^ 2) * k ^ d ∧
        (k / (d + 1)) ^ (d + 1) ≤
          ({a : ι → Fin k | cell a ⊆ polytope ι}).ncard := by
  intro ι _ _ d k hcard hk
  classical
  constructor
  · let B : Finset (ι → Fin k) :=
      Finset.univ.filter fun a => (cell a ∩ frontier (polytope ι)).Nonempty
    have hncard : ({a : ι → Fin k | (cell a ∩ frontier (polytope ι)).Nonempty}).ncard = B.card := by
      have heq : {a : ι → Fin k | (cell a ∩ frontier (polytope ι)).Nonempty} = (B : Set (ι → Fin k)) := by
        ext a; simp [B]
      rw [heq, Set.ncard_coe_finset]
    rw [hncard]
    let S0 : ι → Finset (ι → Fin k) := fun i => Finset.univ.filter fun a => (a i : ℕ) = 0
    let S1 : ι → Finset (ι → Fin k) := fun i => Finset.univ.filter fun a => (a i : ℕ) = k - 1
    let E0 : ι × ι → Finset (ι → Fin k) := fun p =>
      if p.1 = p.2 then ∅ else Finset.univ.filter fun a => (a p.2 : ℕ) = (a p.1 : ℕ)
    let E1 : ι × ι → Finset (ι → Fin k) := fun p =>
      if p.1 = p.2 then ∅ else Finset.univ.filter fun a => (a p.2 : ℕ) = (a p.1 : ℕ) + 1
    let E2 : ι × ι → Finset (ι → Fin k) := fun p =>
      if p.1 = p.2 then ∅ else Finset.univ.filter fun a => (a p.2 : ℕ) + 1 = (a p.1 : ℕ)
    have hB_sub : B ⊆ (Finset.univ.biUnion S0) ∪ (Finset.univ.biUnion S1) ∪
        ((Finset.univ.biUnion E0) ∪ (Finset.univ.biUnion E1) ∪ (Finset.univ.biUnion E2)) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rcases ha.2 with ⟨x, hxcell, hxfront⟩
      have hxpoly : x ∈ polytope ι := by
        simpa [isClosed_polytope.closure_eq] using hxfront.1
      have hxnotopen : x ∉ {y : ι → ℝ | (∀ i, 0 < y i ∧ y i < 1) ∧ ∀ i j, i < j → y i < y j} :=
        fun h => hxfront.2 (openPolytope_subset_interior h)
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      by_cases h0 : ∃ i : ι, x i = 0
      · rcases h0 with ⟨i, hi⟩
        have hle : ((a i : ℕ) : ℝ) / (k : ℝ) ≤ 0 := hi ▸ (hxcell i).1
        have hnat0 : (a i : ℕ) = 0 := by
          have h1 : ((a i : ℕ) : ℝ) ≤ 0 := by
            have := (div_le_iff₀ hkpos).mp hle
            linarith
          have h2 : (a i : ℕ) ≤ 0 := by exact_mod_cast h1
          omega
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hnat0⟩⟩))
      · by_cases h1 : ∃ i : ι, x i = 1
        · rcases h1 with ⟨i, hi⟩
          have hge : (1 : ℝ) ≤ (((a i : ℕ) + 1 : ℝ)) / (k : ℝ) := hi ▸ (hxcell i).2
          have hnat1 : (a i : ℕ) = k - 1 := by
            have h2 : (k : ℝ) ≤ (a i : ℕ) + 1 := by
              have := (le_div_iff₀ hkpos).mp hge
              linarith
            have h3 : k ≤ (a i : ℕ) + 1 := by exact_mod_cast h2
            have h4 : (a i : ℕ) < k := (a i).2
            omega
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hnat1⟩⟩))
        · push Not at h0 h1
          have h01 : ∀ i : ι, 0 < x i ∧ x i < 1 := fun i =>
            ⟨lt_of_le_of_ne (hxpoly.1 i).1 (Ne.symm (h0 i)),
             lt_of_le_of_ne (hxpoly.1 i).2 (h1 i)⟩
          have hex : ∃ i j : ι, i < j ∧ x i = x j := by
            by_contra hall
            push Not at hall
            apply hxnotopen
            refine ⟨h01, fun i j hij => lt_of_le_of_ne (hxpoly.2 i j hij.le) (hall i j hij)⟩
          rcases hex with ⟨i, j, hij, hxij⟩
          have hne : i ≠ j := ne_of_lt hij
          have hle1 : ((a i : ℕ) : ℝ) / (k : ℝ) ≤ (((a j : ℕ) + 1 : ℝ)) / (k : ℝ) :=
            (hxcell i).1.trans (hxij ▸ (hxcell j).2)
          have hle2 : ((a j : ℕ) : ℝ) / (k : ℝ) ≤ (((a i : ℕ) + 1 : ℝ)) / (k : ℝ) :=
            (hxcell j).1.trans (hxij.symm ▸ (hxcell i).2)
          have hn1 : (a i : ℕ) ≤ (a j : ℕ) + 1 := by
            have h' : ((a i : ℕ) : ℝ) ≤ (a j : ℕ) + 1 := by
              have := (div_le_div_iff_of_pos_right hkpos).mp hle1
              linarith
            exact_mod_cast h'
          have hn2 : (a j : ℕ) ≤ (a i : ℕ) + 1 := by
            have h' : ((a j : ℕ) : ℝ) ≤ (a i : ℕ) + 1 := by
              have := (div_le_div_iff_of_pos_right hkpos).mp hle2
              linarith
            exact_mod_cast h'
          refine Finset.mem_union_right _ ?_
          have hcases : (a j : ℕ) = (a i : ℕ) ∨ (a j : ℕ) = (a i : ℕ) + 1 ∨
              (a j : ℕ) + 1 = (a i : ℕ) := by omega
          rcases hcases with hc | hc | hc
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, by
                simp [E0, hne, hc]⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, by
                simp [E1, hne, hc]⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, by
                simp [E2, hne, hc]⟩)
    have hS0 : ∀ i : ι, (S0 i).card ≤ k ^ d := fun i =>
      card_finset_of_fixed_coord hcard i (S0 i) fun a ha b hb hrest => by
        funext r
        by_cases hr : r = i
        · subst hr
          exact Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        · exact hrest r hr
    have hS1 : ∀ i : ι, (S1 i).card ≤ k ^ d := fun i =>
      card_finset_of_fixed_coord hcard i (S1 i) fun a ha b hb hrest => by
        funext r
        by_cases hr : r = i
        · subst hr
          exact Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        · exact hrest r hr
    have hE0 : ∀ p : ι × ι, (E0 p).card ≤ k ^ d := fun p => by
      dsimp only [E0]
      split_ifs with hp
      · simp
      · refine card_finset_of_fixed_coord hcard p.2 _ fun a ha b hb hrest => by
          funext r
          by_cases hr : r = p.2
          · subst hr
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hp1 : a p.1 = b p.1 := hrest p.1 hp
            exact Fin.ext (by rw [ha', hb', hp1])
          · exact hrest r hr
    have hE1 : ∀ p : ι × ι, (E1 p).card ≤ k ^ d := fun p => by
      dsimp only [E1]
      split_ifs with hp
      · simp
      · refine card_finset_of_fixed_coord hcard p.2 _ fun a ha b hb hrest => by
          funext r
          by_cases hr : r = p.2
          · subst hr
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hp1 : a p.1 = b p.1 := hrest p.1 hp
            exact Fin.ext (by rw [ha', hb', hp1])
          · exact hrest r hr
    have hE2 : ∀ p : ι × ι, (E2 p).card ≤ k ^ d := fun p => by
      dsimp only [E2]
      split_ifs with hp
      · simp
      · refine card_finset_of_fixed_coord hcard p.2 _ fun a ha b hb hrest => by
          funext r
          by_cases hr : r = p.2
          · subst hr
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hp1 : a p.1 = b p.1 := hrest p.1 hp
            have hval : (a p.2 : ℕ) = (b p.2 : ℕ) := by
              have h1 : (a p.1 : ℕ) = (b p.1 : ℕ) := congrArg Fin.val hp1
              omega
            exact Fin.ext hval
          · exact hrest r hr
    have hcard_S0 : (Finset.univ.biUnion S0).card ≤ (d + 1) * k ^ d :=
      Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun i _ => hS0 i).trans (by simp [hcard])
    have hcard_S1 : (Finset.univ.biUnion S1).card ≤ (d + 1) * k ^ d :=
      Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun i _ => hS1 i).trans (by simp [hcard])
    have hcard_E0 : (Finset.univ.biUnion E0).card ≤ (d + 1) ^ 2 * k ^ d :=
      Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun p _ => hE0 p).trans (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcard, smul_eq_mul, sq]
          exact le_rfl)
    have hcard_E1 : (Finset.univ.biUnion E1).card ≤ (d + 1) ^ 2 * k ^ d :=
      Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun p _ => hE1 p).trans (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcard, smul_eq_mul, sq]
          exact le_rfl)
    have hcard_E2 : (Finset.univ.biUnion E2).card ≤ (d + 1) ^ 2 * k ^ d :=
      Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun p _ => hE2 p).trans (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcard, smul_eq_mul, sq]
          exact le_rfl)
    have hB_le : B.card ≤ (Finset.univ.biUnion S0).card + (Finset.univ.biUnion S1).card +
        ((Finset.univ.biUnion E0).card + (Finset.univ.biUnion E1).card + (Finset.univ.biUnion E2).card) := by
      have h1 := Finset.card_le_card hB_sub
      have h2 := Finset.card_union_le ((Finset.univ.biUnion S0) ∪ (Finset.univ.biUnion S1))
        ((Finset.univ.biUnion E0) ∪ (Finset.univ.biUnion E1) ∪ (Finset.univ.biUnion E2))
      have h3 := Finset.card_union_le (Finset.univ.biUnion S0) (Finset.univ.biUnion S1)
      have h4 := Finset.card_union_le ((Finset.univ.biUnion E0) ∪ (Finset.univ.biUnion E1))
        (Finset.univ.biUnion E2)
      have h5 := Finset.card_union_le (Finset.univ.biUnion E0) (Finset.univ.biUnion E1)
      omega
    have hlin : (d + 1) * k ^ d + (d + 1) * k ^ d +
        ((d + 1) ^ 2 * k ^ d + (d + 1) ^ 2 * k ^ d + (d + 1) ^ 2 * k ^ d) =
        (2 * (d + 1) + 3 * (d + 1) ^ 2) * k ^ d := by ring
    omega
  · obtain ⟨e, he_mono⟩ := exists_linear_extension (d + 1) ι hcard
    let q : ℕ := k / (d + 1)
    have hq_mul : (d + 1) * q ≤ k := by
      dsimp only [q]
      rw [mul_comm]
      exact Nat.div_mul_le_self k (d + 1)
    let Φ : (ι → Fin q) → (ι → Fin k) := fun b i =>
      ⟨(e i).1 * q + (b i).1, by
        have hei : (e i).1 + 1 ≤ d + 1 := (e i).2
        have hbi : (b i).1 < q := (b i).2
        have h1 : (e i).1 * q + (b i).1 < ((e i).1 + 1) * q := by
          rw [add_mul, one_mul]; omega
        have h2 : ((e i).1 + 1) * q ≤ (d + 1) * q := Nat.mul_le_mul_right q hei
        omega⟩
    have hΦ_inj : Function.Injective Φ := by
      intro b₁ b₂ h
      funext i
      have hi : (e i).1 * q + (b₁ i).1 = (e i).1 * q + (b₂ i).1 :=
        congrArg Fin.val (congrFun h i)
      exact Fin.ext (by omega)
    have hΦ_mem : ∀ b : ι → Fin q, cell (Φ b) ⊆ polytope ι := by
      intro b x hx
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      refine ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
      · exact (div_nonneg (Nat.cast_nonneg _) hkpos.le).trans (hx i).1
      · refine (hx i).2.trans ?_
        rw [div_le_one hkpos]
        have hlt : (Φ b i).1 < k := (Φ b i).2
        have hle : (Φ b i).1 + 1 ≤ k := hlt
        exact_mod_cast hle
      · rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · have he_lt : e i < e j := lt_of_le_of_ne (he_mono i j hij)
            (fun heq => hlt.ne (e.injective heq))
          have hstep : (Φ b i).1 + 1 ≤ (Φ b j).1 := by
            dsimp only [Φ]
            have hei : (e i).1 + 1 ≤ (e j).1 := he_lt
            have hbi : (b i).1 + 1 ≤ q := (b i).2
            have h1 : (e i).1 * q + (b i).1 + 1 ≤ ((e i).1 + 1) * q := by
              rw [add_mul, one_mul]; omega
            have h2 : ((e i).1 + 1) * q ≤ (e j).1 * q := Nat.mul_le_mul_right q hei
            omega
          have hreal : (((Φ b i).1 : ℝ) + 1) / (k : ℝ) ≤ ((Φ b j).1 : ℝ) / (k : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hkpos.le
            exact_mod_cast hstep
          exact (hx i).2.trans (hreal.trans (hx j).1)
    let C : Finset (ι → Fin k) := Finset.univ.filter fun a => cell a ⊆ polytope ι
    have hncard : ({a : ι → Fin k | cell a ⊆ polytope ι}).ncard = C.card := by
      have heq : {a : ι → Fin k | cell a ⊆ polytope ι} = (C : Set (ι → Fin k)) := by
        ext a; simp [C]
      rw [heq, Set.ncard_coe_finset]
    rw [hncard]
    let Ψ : (ι → Fin q) → C := fun b => ⟨Φ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦ_mem b⟩⟩
    have hΨ_inj : Function.Injective Ψ := fun b₁ b₂ h => hΦ_inj (congrArg Subtype.val h)
    have hle := Fintype.card_le_of_injective Ψ hΨ_inj
    rw [Fintype.card_fun, Fintype.card_fin, hcard, Fintype.card_coe] at hle
    exact hle

end OMA.S_mo_79646

theorem OMA.solution : type_of% @OMA.S_mo_79646.main :=
  OMA.S_mo_79646.solution_proof
