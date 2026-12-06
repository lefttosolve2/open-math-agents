import OMAStatements.S_mo_253876

/-!
A Jordan curve has empty interior, so each open complementary component contains a point
whose antipode misses the curve. If neither such pair crosses between components, each
component contains a path joining antipodes. Extend each path by antipodal symmetry and
cone it radially to obtain an odd map from the plane into three-space. Borsuk–Ulam on
the boundary of the four-cube makes the two cones agree at a common positive radius.
Their directions give points on the two paths that coincide or are antipodal.
-/

namespace OMA.P_mo_253876

noncomputable section

open scoped Classical

/- The cubical Borsuk–Ulam proof below is from the repository's accepted proof of
VCDimConvex.exists_exponential_bound_hasAddVCNDimAtMost_n_of_convex_rn_add_one. -/
section BorsukUlam

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private def posSign (t : ℕ) (x : ℤ) : Prop :=
  if Even t then 0 < x else x < 0

private def IsPosAlt (r : ℕ) (S : Finset ℤ) : Prop :=
  S.card = r ∧ ∀ x ∈ S, posSign (S.filter (fun y => y.natAbs < x.natAbs)).card x

private def IsNegAlt (r : ℕ) (S : Finset ℤ) : Prop :=
  IsPosAlt r (S.image (fun x => -x))

private lemma neg_inj_int : Function.Injective (fun x : ℤ => -x) := neg_injective

private lemma isNegAlt_iff (r : ℕ) (S : Finset ℤ) :
    IsNegAlt r S ↔
      S.card = r ∧ ∀ x ∈ S, posSign ((S.filter (fun y => y.natAbs < x.natAbs)).card + 1) x := by
  unfold IsNegAlt IsPosAlt
  rw [Finset.card_image_of_injective _ neg_inj_int]
  have hfilt_eq : ∀ x : ℤ,
      ((S.image (fun y => -y)).filter (fun y => y.natAbs < (-x).natAbs)).card =
      (S.filter (fun y => y.natAbs < x.natAbs)).card := by
    intro x
    have heq : (S.image (fun y => -y)).filter (fun y => y.natAbs < (-x).natAbs) =
        (S.filter (fun y => y.natAbs < x.natAbs)).image (fun y => -y) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, Int.natAbs_neg]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hlt⟩
        exact ⟨y, ⟨hy, by simpa using hlt⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, by simpa using hlt⟩
    rw [heq, Finset.card_image_of_injective _ neg_inj_int]
  constructor
  · rintro ⟨hcard, h⟩
    refine ⟨hcard, fun x hx => ?_⟩
    have hx' := h (-x) (Finset.mem_image_of_mem _ hx)
    rw [hfilt_eq x] at hx'
    unfold posSign at hx' ⊢
    by_cases hev : Even (S.filter (fun y => y.natAbs < x.natAbs)).card
    · have hodd : ¬ Even ((S.filter (fun y => y.natAbs < x.natAbs)).card + 1) := by
        rw [Nat.even_add_one]; exact not_not.mpr hev
      rw [if_pos hev] at hx'
      rw [if_neg hodd]
      omega
    · have hev' : Even ((S.filter (fun y => y.natAbs < x.natAbs)).card + 1) := by
        rw [Nat.even_add_one]; exact hev
      rw [if_neg hev] at hx'
      rw [if_pos hev']
      omega
  · rintro ⟨hcard, h⟩
    refine ⟨hcard, fun z hz => ?_⟩
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    have hx' := h x hx
    rw [hfilt_eq x]
    unfold posSign at hx' ⊢
    by_cases hev : Even (S.filter (fun y => y.natAbs < x.natAbs)).card
    · have hodd : ¬ Even ((S.filter (fun y => y.natAbs < x.natAbs)).card + 1) := by
        rw [Nat.even_add_one]; exact not_not.mpr hev
      rw [if_neg hodd] at hx'
      rw [if_pos hev]
      omega
    · have hev' : Even ((S.filter (fun y => y.natAbs < x.natAbs)).card + 1) := by
        rw [Nat.even_add_one]; exact hev
      rw [if_pos hev'] at hx'
      rw [if_neg hev]
      omega

private lemma natAbs_inj_of_nocomp {S : Finset ℤ}
    (hnocomp : ∀ x ∈ S, -x ∉ S) {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S)
    (habs : x.natAbs = y.natAbs) : x = y := by
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact h
  · exfalso
    exact hnocomp y hy (h ▸ hx)

private lemma kyFan_finset_parity : ∀ (k : ℕ) (S : Finset ℤ),
    S.card = k + 1 →
    (∀ x ∈ S, x ≠ 0) →
    (∀ x ∈ S, -x ∉ S) →
    (∑ x ∈ S, (if IsPosAlt k (S.erase x) then (1 : ZMod 2) else 0)) =
      (if IsPosAlt (k + 1) S ∨ IsNegAlt (k + 1) S then 1 else 0)
  | 0, S, hcard, hnz, _ => by
    rcases Finset.card_eq_one.mp hcard with ⟨m, rfl⟩
    have hm : m ≠ 0 := hnz m (Finset.mem_singleton_self m)
    have h0 : IsPosAlt 0 (({m} : Finset ℤ).erase m) := by simp [IsPosAlt]
    have h1 : IsPosAlt 1 {m} ∨ IsNegAlt 1 {m} := by
      rw [isNegAlt_iff]
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · right
        refine ⟨Finset.card_singleton m, fun x hx => ?_⟩
        rcases Finset.mem_singleton.mp hx with rfl
        have hfilt : (({x} : Finset ℤ).filter (fun y => y.natAbs < x.natAbs)).card = 0 := by simp
        rw [hfilt]; simp [posSign, hlt]
      · left
        refine ⟨Finset.card_singleton m, fun x hx => ?_⟩
        rcases Finset.mem_singleton.mp hx with rfl
        have hfilt : (({x} : Finset ℤ).filter (fun y => y.natAbs < x.natAbs)).card = 0 := by simp
        rw [hfilt]; simp [posSign, hgt]
    rw [Finset.sum_singleton, if_pos h0, if_pos h1]
  | k + 1, S, hcard, hnz, hnocomp => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image S Int.natAbs hne
    let T := S.erase m
    have hTcard : T.card = k + 1 := by rw [Finset.card_erase_of_mem hmS, hcard]; omega
    have hTnz : ∀ x ∈ T, x ≠ 0 := fun x hx => hnz x (Finset.mem_of_mem_erase hx)
    have hTnocomp : ∀ x ∈ T, -x ∉ T := fun x hx hneg =>
      hnocomp x (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hneg)
    have hlt_m : ∀ y ∈ T, y.natAbs < m.natAbs := by
      intro y hy
      have hyS := Finset.mem_of_mem_erase hy
      have hne_ym := Finset.ne_of_mem_erase hy
      exact lt_of_le_of_ne (hm_max y hyS) (fun heq => hne_ym (natAbs_inj_of_nocomp hnocomp hyS hmS heq))
    have hfilt_T_eq : ∀ y ∈ T,
        S.filter (fun z => z.natAbs < y.natAbs) = T.filter (fun z => z.natAbs < y.natAbs) := by
      intro y hy
      ext z
      simp only [Finset.mem_filter, T, Finset.mem_erase]
      constructor
      · rintro ⟨hzS, hlt⟩
        exact ⟨⟨by rintro rfl; have := hlt_m y hy; omega, hzS⟩, hlt⟩
      · rintro ⟨⟨_, hzS⟩, hlt⟩
        exact ⟨hzS, hlt⟩
    have hfilt_m : S.filter (fun z => z.natAbs < m.natAbs) = T := by
      ext z
      simp only [Finset.mem_filter, T, Finset.mem_erase]
      constructor
      · rintro ⟨hzS, hlt⟩; exact ⟨by rintro rfl; omega, hzS⟩
      · rintro ⟨hzm, hzS⟩; exact ⟨hzS, hlt_m z (Finset.mem_erase.mpr ⟨hzm, hzS⟩)⟩
    have hPos_iff : IsPosAlt (k + 2) S ↔ IsPosAlt (k + 1) T ∧ posSign (k + 1) m := by
      constructor
      · rintro ⟨_, hS⟩
        refine ⟨⟨hTcard, fun y hy => ?_⟩, ?_⟩
        · rw [← hfilt_T_eq y hy]; exact hS y (Finset.mem_of_mem_erase hy)
        · have hm' := hS m hmS; rwa [hfilt_m, hTcard] at hm'
      · rintro ⟨⟨_, hT⟩, hm'⟩
        refine ⟨hcard, fun y hy => ?_⟩
        by_cases hym : y = m
        · subst hym; rwa [hfilt_m, hTcard]
        · have hyT : y ∈ T := Finset.mem_erase.mpr ⟨hym, hy⟩
          rw [hfilt_T_eq y hyT]; exact hT y hyT
    have hNeg_iff : IsNegAlt (k + 2) S ↔ IsNegAlt (k + 1) T ∧ posSign k m := by
      rw [isNegAlt_iff, isNegAlt_iff]
      have hpar : posSign (k + 2) m ↔ posSign k m := by
        unfold posSign
        have : Even (k + 2) ↔ Even k := by rw [Nat.even_add]; simp
        simp [this]
      constructor
      · rintro ⟨_, hS⟩
        refine ⟨⟨hTcard, fun y hy => ?_⟩, ?_⟩
        · rw [← hfilt_T_eq y hy]; exact hS y (Finset.mem_of_mem_erase hy)
        · have hm' := hS m hmS; rw [hfilt_m, hTcard] at hm'; exact hpar.mp hm'
      · rintro ⟨⟨_, hT⟩, hm'⟩
        refine ⟨hcard, fun y hy => ?_⟩
        by_cases hym : y = m
        · subst hym; rw [hfilt_m, hTcard]; exact hpar.mpr hm'
        · have hyT : y ∈ T := Finset.mem_erase.mpr ⟨hym, hy⟩
          rw [hfilt_T_eq y hyT]; exact hT y hyT
    have hErase_iff : ∀ x ∈ T,
        IsPosAlt (k + 1) (S.erase x) ↔ IsPosAlt k (T.erase x) ∧ posSign k m := by
      intro x hxT
      have hxS := Finset.mem_of_mem_erase hxT
      have hxm := Finset.ne_of_mem_erase hxT
      have hSx_card : (S.erase x).card = k + 1 := by rw [Finset.card_erase_of_mem hxS, hcard]; omega
      have hTx_card : (T.erase x).card = k := by rw [Finset.card_erase_of_mem hxT, hTcard]; omega
      have hmSx : m ∈ S.erase x := Finset.mem_erase.mpr ⟨hxm.symm, hmS⟩
      have hfilt_m_x : (S.erase x).filter (fun z => z.natAbs < m.natAbs) = T.erase x := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, T]
        constructor
        · rintro ⟨⟨hzx, hzS⟩, hlt⟩; exact ⟨hzx, by rintro rfl; omega, hzS⟩
        · rintro ⟨hzx, hzm, hzS⟩; exact ⟨⟨hzx, hzS⟩, hlt_m z (Finset.mem_erase.mpr ⟨hzm, hzS⟩)⟩
      have hfilt_y_x : ∀ y ∈ T.erase x,
          (S.erase x).filter (fun z => z.natAbs < y.natAbs) =
          (T.erase x).filter (fun z => z.natAbs < y.natAbs) := by
        intro y hy
        have hyT := Finset.mem_of_mem_erase hy
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, T]
        constructor
        · rintro ⟨⟨hzx, hzS⟩, hlt⟩
          exact ⟨⟨hzx, by rintro rfl; have := hlt_m y hyT; omega, hzS⟩, hlt⟩
        · rintro ⟨⟨hzx, _, hzS⟩, hlt⟩; exact ⟨⟨hzx, hzS⟩, hlt⟩
      constructor
      · rintro ⟨_, hSx⟩
        refine ⟨⟨hTx_card, fun y hy => ?_⟩, ?_⟩
        · rw [← hfilt_y_x y hy]
          exact hSx y (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hy,
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)⟩)
        · have hm' := hSx m hmSx; rwa [hfilt_m_x, hTx_card] at hm'
      · rintro ⟨⟨_, hTx⟩, hm'⟩
        refine ⟨hSx_card, fun y hy => ?_⟩
        by_cases hym : y = m
        · subst hym; rwa [hfilt_m_x, hTx_card]
        · have hyTx : y ∈ T.erase x := Finset.mem_erase.mpr
            ⟨Finset.ne_of_mem_erase hy, Finset.mem_erase.mpr ⟨hym, Finset.mem_of_mem_erase hy⟩⟩
          rw [hfilt_y_x y hyTx]; exact hTx y hyTx
    have hsum_split :
        (∑ x ∈ S, (if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0)) =
        (if IsPosAlt (k + 1) T then (1 : ZMod 2) else 0) +
        ∑ x ∈ T, (if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0) :=
      (Finset.add_sum_erase S
        (fun x => if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0) hmS).symm
    have hm_nz : m ≠ 0 := hnz m hmS
    have hpos_xor : posSign (k + 1) m ↔ ¬ posSign k m := by
      unfold posSign
      have hev : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
      by_cases h : Even k <;> simp [h, hev] <;> omega
    have hdisj_T : ¬ (IsPosAlt (k + 1) T ∧ IsNegAlt (k + 1) T) := by
      rintro ⟨hP, hN⟩
      rw [isNegAlt_iff] at hN
      obtain ⟨y, hyT⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      have hp1 := hP.2 y hyT
      have hp2 := hN.2 y hyT
      unfold posSign at hp1 hp2
      by_cases hev : Even (T.filter (fun z => z.natAbs < y.natAbs)).card
      · have hodd : ¬ Even ((T.filter (fun z => z.natAbs < y.natAbs)).card + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr hev
        rw [if_pos hev] at hp1; rw [if_neg hodd] at hp2; omega
      · have hev' : Even ((T.filter (fun z => z.natAbs < y.natAbs)).card + 1) := by
          rw [Nat.even_add_one]; exact hev
        rw [if_neg hev] at hp1; rw [if_pos hev'] at hp2; omega
    rw [hsum_split, hPos_iff, hNeg_iff]
    by_cases hmk : posSign k m
    · have hmk1 : ¬ posSign (k + 1) m := fun h => hpos_xor.mp h hmk
      have hTsum : (∑ x ∈ T, (if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0)) =
          ∑ x ∈ T, (if IsPosAlt k (T.erase x) then (1 : ZMod 2) else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [hErase_iff x hx, hmk]
      rw [hTsum, kyFan_finset_parity k T hTcard hTnz hTnocomp]
      by_cases hPT : IsPosAlt (k + 1) T
      · have hNT : ¬ IsNegAlt (k + 1) T := fun h => hdisj_T ⟨hPT, h⟩
        simp [hPT, hNT, hmk, hmk1, zmod2_add_self]
      · by_cases hNT : IsNegAlt (k + 1) T <;> simp [hPT, hNT, hmk, hmk1]
    · have hmk1 : posSign (k + 1) m := hpos_xor.mpr hmk
      have hTsum : (∑ x ∈ T, (if IsPosAlt (k + 1) (S.erase x) then (1 : ZMod 2) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp [hErase_iff x hx, hmk]
      rw [hTsum, add_zero]
      simp [hmk, hmk1]

private lemma kyFan_simplex_parity {k : ℕ} (f : Fin (k + 1) → ℤ)
    (hnz : ∀ i, f i ≠ 0) (hnocomp : ∀ i j, f i + f j ≠ 0) :
    (∑ r : Fin (k + 1),
      (if IsPosAlt k ((Finset.univ.erase r).image f) then (1 : ZMod 2) else 0)) =
      (if IsPosAlt (k + 1) (Finset.univ.image f) ∨ IsNegAlt (k + 1) (Finset.univ.image f)
       then 1 else 0) := by
  let S := Finset.univ.image f
  have hSnz : ∀ x ∈ S, x ≠ 0 := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hnz i
  have hSnocomp : ∀ x ∈ S, -x ∉ S := by
    intro x hx hnx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hnx with ⟨j, _, hj⟩
    exact hnocomp i j (by omega)
  by_cases hinj : Function.Injective f
  · have hScard : S.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsum :
        (∑ r : Fin (k + 1),
          (if IsPosAlt k ((Finset.univ.erase r).image f) then (1 : ZMod 2) else 0)) =
        ∑ x ∈ S, (if IsPosAlt k (S.erase x) then (1 : ZMod 2) else 0) := by
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have heq : (Finset.univ.erase r).image f = S.erase (f r) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and, S]
        constructor
        · rintro ⟨i, hir, rfl⟩; exact ⟨fun h => hir (hinj h), ⟨i, rfl⟩⟩
        · rintro ⟨hy, ⟨i, rfl⟩⟩; exact ⟨i, fun h => hy (congr_arg f h), rfl⟩
      rw [heq]
    rw [hsum]
    exact kyFan_finset_parity k S hScard hSnz hSnocomp
  · have hScard_lt : S.card < k + 1 := by
      by_contra hge
      have hle : S.card ≤ k + 1 := Finset.card_image_le.trans (by simp)
      have heq : S.card = (Finset.univ : Finset (Fin (k + 1))).card := by simp; omega
      have hbij : Set.InjOn f (Finset.univ : Finset (Fin (k + 1))) :=
        Finset.injOn_of_card_image_eq heq
      exact hinj (fun a b h => hbij (Finset.mem_univ a) (Finset.mem_univ b) h)
    have hRHS : ¬ (IsPosAlt (k + 1) S ∨ IsNegAlt (k + 1) S) := by
      rintro (h | h)
      · exact absurd h.1 (by omega)
      · rw [isNegAlt_iff] at h; exact absurd h.1 (by omega)
    rw [if_neg hRHS]
    by_cases hSk : S.card < k
    · refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      intro hPA
      have hle : ((Finset.univ.erase r).image f).card ≤ S.card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
      have := hPA.1; omega
    · have hScard : S.card = k := by omega
      have hnotinj : ∃ i j : Fin (k + 1), i ≠ j ∧ f i = f j := by
        unfold Function.Injective at hinj; push Not at hinj
        rcases hinj with ⟨i, j, hij, hne⟩; exact ⟨i, j, hne, hij⟩
      rcases hnotinj with ⟨i₁, i₂, hi12, hfi⟩
      have huniq : ∀ r : Fin (k + 1), r ≠ i₁ → r ≠ i₂ →
          ((Finset.univ.erase r).image f).card < k := by
        intro r hr1 hr2
        have hfr_not : f r ∉ (Finset.univ.erase r).image f := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j, hj, hfj⟩
          have hjr : j ≠ r := Finset.ne_of_mem_erase hj
          have hsub : S ⊆ ((Finset.univ.erase i₁).erase r).image f := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
            by_cases ht1 : t = i₁
            · subst ht1
              exact Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr
                ⟨hr2.symm, Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩⟩, hfi.symm⟩
            · by_cases htr : t = r
              · subst htr
                by_cases hj1 : j = i₁
                · subst hj1
                  exact Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr
                    ⟨hr2.symm, Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩⟩, hfi.symm.trans hfj⟩
                · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr
                    ⟨hjr, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ _⟩⟩, hfj⟩
              · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr
                  ⟨htr, Finset.mem_erase.mpr ⟨ht1, Finset.mem_univ _⟩⟩, rfl⟩
          have hcard_le : S.card ≤ ((Finset.univ.erase i₁).erase r).card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          have hr_in : r ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hr1, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ i₁),
            Finset.card_univ, Fintype.card_fin] at hcard_le
          omega
        have hss : (Finset.univ.erase r).image f ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_subset_image (Finset.erase_subset _ _),
            fun heq => hfr_not (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ r))⟩
        have := Finset.card_lt_card hss; omega
      have himg1 : (Finset.univ.erase i₁).image f = S := by
        apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _))
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
        by_cases ht : t = i₁
        · subst ht
          exact Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩, hfi.symm⟩
        · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩, rfl⟩
      have himg2 : (Finset.univ.erase i₂).image f = S := by
        apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _))
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
        by_cases ht : t = i₂
        · subst ht
          exact Finset.mem_image.mpr ⟨i₁, Finset.mem_erase.mpr ⟨hi12, Finset.mem_univ _⟩, hfi⟩
        · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩, rfl⟩
      let term : Fin (k + 1) → ZMod 2 :=
        fun r => if IsPosAlt k ((Finset.univ.erase r).image f) then (1 : ZMod 2) else 0
      have hsum_pair : ∑ r : Fin (k + 1), term r = term i₁ + term i₂ := by
        rw [← Finset.sum_pair hi12]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp only [term]
        rw [if_neg]
        intro hPA
        have := huniq r hr.1 hr.2; have := hPA.1; omega
      change ∑ r : Fin (k + 1), term r = 0
      rw [hsum_pair]
      simp only [term, himg1, himg2, zmod2_add_self]

private structure CubeSimplex (k N : ℕ) where
  a : Fin (k + 1)
  v : Fin (k + 1) → Fin (N + 1)
  s : Fin (k + 1) → Bool
  pi : Fin k → Fin (k + 1)
  hv_a : (v a).val = N
  hv_lt : ∀ i, i ≠ a → (v i).val < N
  hpi_inj : Function.Injective pi
  hpi_ne : ∀ j, pi j ≠ a

private def CubeSimplex.toRaw {k N : ℕ} (σ : CubeSimplex k N) :=
  (σ.a, σ.v, σ.s, σ.pi)

private lemma CubeSimplex.toRaw_inj {k N : ℕ} : Function.Injective (@CubeSimplex.toRaw k N) := by
  rintro ⟨a1, v1, s1, pi1, _, _, _, _⟩ ⟨a2, v2, s2, pi2, _, _, _, _⟩ h
  simp only [CubeSimplex.toRaw, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private instance (k N : ℕ) : Fintype (CubeSimplex k N) := by
  haveI : Finite (CubeSimplex k N) := Finite.of_injective CubeSimplex.toRaw CubeSimplex.toRaw_inj
  exact Fintype.ofFinite (CubeSimplex k N)

private lemma CubeSimplex.ext_raw {k N : ℕ} {σ₁ σ₂ : CubeSimplex k N}
    (ha : σ₁.a = σ₂.a) (hv : σ₁.v = σ₂.v) (hs : σ₁.s = σ₂.s) (hpi : σ₁.pi = σ₂.pi) :
    σ₁ = σ₂ :=
  CubeSimplex.toRaw_inj (by simp [CubeSimplex.toRaw, ha, hv, hs, hpi])

private def boolSign (b : Bool) : ℤ := if b then 1 else -1

private lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by cases b <;> rfl

private def vert {k N : ℕ} (σ : CubeSimplex k N) (j : Fin (k + 1)) (i : Fin (k + 1)) : ℤ :=
  boolSign (σ.s i) * ((σ.v i).val + if ∃ t : Fin k, t.val < j.val ∧ σ.pi t = i then 1 else 0)

private def CubeSimplex.neg {k N : ℕ} (σ : CubeSimplex k N) : CubeSimplex k N where
  a := σ.a
  v := σ.v
  s := fun i => !σ.s i
  pi := σ.pi
  hv_a := σ.hv_a
  hv_lt := σ.hv_lt
  hpi_inj := σ.hpi_inj
  hpi_ne := σ.hpi_ne

private lemma CubeSimplex.neg_involutive {k N : ℕ} (σ : CubeSimplex k N) : σ.neg.neg = σ :=
  CubeSimplex.ext_raw rfl rfl (by funext i; simp [CubeSimplex.neg]) rfl

private lemma vert_neg {k N : ℕ} (σ : CubeSimplex k N) (j : Fin (k + 1)) :
    vert σ.neg j = -vert σ j := by
  funext i; simp only [vert, CubeSimplex.neg, Pi.neg_apply, boolSign_not, neg_mul]
  rfl

private lemma vert_abs_le {k N : ℕ} (σ : CubeSimplex k N) (j i : Fin (k + 1)) :
    |vert σ j i| ≤ N := by
  unfold vert
  have hs : |boolSign (σ.s i)| = 1 := by cases σ.s i <;> simp [boolSign]
  rw [abs_mul, hs, one_mul]
  by_cases hi : i = σ.a
  · subst hi
    have hno : ¬ ∃ t : Fin k, t.val < j.val ∧ σ.pi t = σ.a := by
      rintro ⟨t, _, ht⟩; exact σ.hpi_ne t ht
    rw [if_neg hno, add_zero, σ.hv_a]; simp
  · have hlt := σ.hv_lt i hi
    split_ifs <;> rw [abs_of_nonneg (by omega)] <;> omega

private lemma vert_abs_a {k N : ℕ} (σ : CubeSimplex k N) (j : Fin (k + 1)) :
    |vert σ j σ.a| = N := by
  unfold vert
  have hs : |boolSign (σ.s σ.a)| = 1 := by cases σ.s σ.a <;> simp [boolSign]
  have hno : ¬ ∃ t : Fin k, t.val < j.val ∧ σ.pi t = σ.a := by
    rintro ⟨t, _, ht⟩; exact σ.hpi_ne t ht
  rw [abs_mul, hs, one_mul, if_neg hno, add_zero, σ.hv_a]; simp

private lemma vert_diff_le_one {k N : ℕ} (σ : CubeSimplex k N) (j₁ j₂ i : Fin (k + 1)) :
    |vert σ j₁ i - vert σ j₂ i| ≤ 1 := by
  unfold vert
  rw [← mul_sub]
  have hs : |boolSign (σ.s i)| = 1 := by cases σ.s i <;> simp [boolSign]
  rw [abs_mul, hs, one_mul]
  split_ifs <;> simp

private abbrev UpperSimplex (k N : ℕ) :=
  {σ : CubeSimplex (k + 1) N // σ.s (Fin.last (k + 1)) = true}

private abbrev FacePair (k N : ℕ) := UpperSimplex k N × Fin (k + 2)

private def isEquator {k N : ℕ} (p : FacePair k N) : Prop :=
  p.2 = Fin.last (k + 1) ∧
  p.1.1.pi (Fin.last k) = Fin.last (k + 1) ∧
  (p.1.1.v (Fin.last (k + 1))).val = 0

private def pairSwapMid {k N : ℕ} (σ : UpperSimplex k N) (r : Fin (k + 2))
    (hr0 : 0 < r.val) (hrk : r.val < k + 1) : FacePair k N :=
  let t1 : Fin (k + 1) := ⟨r.val - 1, by omega⟩
  let t2 : Fin (k + 1) := ⟨r.val, hrk⟩
  let e := Equiv.swap t1 t2
  (⟨{ a := σ.1.a
      v := σ.1.v
      s := σ.1.s
      pi := σ.1.pi ∘ e
      hv_a := σ.1.hv_a
      hv_lt := σ.1.hv_lt
      hpi_inj := σ.1.hpi_inj.comp e.injective
      hpi_ne := fun j => σ.1.hpi_ne (e j) }, σ.2⟩, r)

private def pairZeroStep {k N : ℕ} (σ : UpperSimplex k N)
    (hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N) : FacePair k N :=
  let b := σ.1.pi 0
  let v' : Fin (k + 2) → Fin (N + 1) := fun i =>
    if i = b then ⟨(σ.1.v b).val + 1, by dsimp [b]; omega⟩ else σ.1.v i
  let pi' : Fin (k + 1) → Fin (k + 2) := fun t =>
    if ht : t.val + 1 < k + 1 then σ.1.pi ⟨t.val + 1, ht⟩ else b
  (⟨{ a := σ.1.a
      v := v'
      s := σ.1.s
      pi := pi'
      hv_a := by
        have hba : σ.1.a ≠ b := (σ.1.hpi_ne 0).symm
        simp [v', hba, σ.1.hv_a]
      hv_lt := by
        intro i hi
        by_cases hib : i = b
        · rw [hib]; simpa [v', b] using hvb
        · simp [v', hib, σ.1.hv_lt i hi]
      hpi_inj := by
        intro t1 t2 h
        simp only [pi'] at h
        split_ifs at h with h1 h2 h2
        · have := σ.1.hpi_inj h; ext; have := congr_arg Fin.val this; dsimp at this; omega
        · have := σ.1.hpi_inj h; have := congr_arg Fin.val this; dsimp at this; omega
        · have := σ.1.hpi_inj h.symm; have := congr_arg Fin.val this; dsimp at this; omega
        · ext; omega
      hpi_ne := by
        intro t; simp only [pi']
        split_ifs with ht
        · exact σ.1.hpi_ne _
        · exact σ.1.hpi_ne 0 }, σ.2⟩, Fin.last (k + 1))

private def pairZeroCorner {k N : ℕ} (hN : 1 ≤ N) (σ : UpperSimplex k N)
    (hvb : (σ.1.v (σ.1.pi 0)).val + 1 = N) : FacePair k N :=
  let b := σ.1.pi 0
  let a0 := σ.1.a
  let v' : Fin (k + 2) → Fin (N + 1) := fun i =>
    if i = b then ⟨N, by omega⟩
    else if i = a0 then ⟨N - 1, by omega⟩
    else σ.1.v i
  let pi' : Fin (k + 1) → Fin (k + 2) := fun t =>
    if t.val = 0 then a0 else σ.1.pi t
  (⟨{ a := b
      v := v'
      s := σ.1.s
      pi := pi'
      hv_a := by simp [v']
      hv_lt := by
        intro i hi
        by_cases hia : i = a0
        · subst hia; simp [v', hi]; omega
        · simp [v', hi, hia, σ.1.hv_lt i hia]
      hpi_inj := by
        intro t1 t2 h
        simp only [pi'] at h
        split_ifs at h with h1 h2 h2
        · ext; omega
        · exact absurd h.symm (σ.1.hpi_ne t2)
        · exact absurd h (σ.1.hpi_ne t1)
        · exact σ.1.hpi_inj h
      hpi_ne := by
        intro t; simp only [pi']
        split_ifs with ht
        · exact (σ.1.hpi_ne 0).symm
        · intro heq
          have := σ.1.hpi_inj heq
          have := congr_arg Fin.val this; dsimp at this; omega }, σ.2⟩, 0)

private def pairLastStep {k N : ℕ} (σ : UpperSimplex k N)
    (hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val) : FacePair k N :=
  let b := σ.1.pi (Fin.last k)
  let v' : Fin (k + 2) → Fin (N + 1) := fun i =>
    if i = b then ⟨(σ.1.v b).val - 1, by have := (σ.1.v b).isLt; omega⟩ else σ.1.v i
  let pi' : Fin (k + 1) → Fin (k + 2) := fun t =>
    if ht : t.val = 0 then b else σ.1.pi ⟨t.val - 1, by omega⟩
  (⟨{ a := σ.1.a
      v := v'
      s := σ.1.s
      pi := pi'
      hv_a := by
        have hba : σ.1.a ≠ b := (σ.1.hpi_ne (Fin.last k)).symm
        simp [v', hba, σ.1.hv_a]
      hv_lt := by
        intro i hi
        by_cases hib : i = b
        · subst hib
          have hlt := σ.1.hv_lt b (σ.1.hpi_ne (Fin.last k))
          simp [v']; omega
        · simp [v', hib, σ.1.hv_lt i hi]
      hpi_inj := by
        intro t1 t2 h
        simp only [pi'] at h
        split_ifs at h with h1 h2 h2
        · ext; omega
        · have := σ.1.hpi_inj h.symm
          have := congr_arg Fin.val this; dsimp [Fin.last] at this; omega
        · have := σ.1.hpi_inj h
          have := congr_arg Fin.val this; dsimp [Fin.last] at this; omega
        · have := σ.1.hpi_inj h; ext; have := congr_arg Fin.val this; dsimp at this; omega
      hpi_ne := by
        intro t; simp only [pi']
        split_ifs with ht
        · exact σ.1.hpi_ne (Fin.last k)
        · exact σ.1.hpi_ne _ }, σ.2⟩, 0)

private def pairLastFlip {k N : ℕ} (σ : UpperSimplex k N)
    (hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1)) : FacePair k N :=
  let b := σ.1.pi (Fin.last k)
  (⟨{ a := σ.1.a
      v := σ.1.v
      s := fun i => if i = b then !σ.1.s i else σ.1.s i
      pi := σ.1.pi
      hv_a := σ.1.hv_a
      hv_lt := σ.1.hv_lt
      hpi_inj := σ.1.hpi_inj
      hpi_ne := σ.1.hpi_ne }, by simp [b, hbne.symm, σ.2]⟩, Fin.last (k + 1))

private def pairStep {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) : FacePair k N :=
  let σ := p.1
  let r := p.2
  if hr0 : r.val = 0 then
    if hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N then
      pairZeroStep σ hvb
    else
      pairZeroCorner hN σ (by have := σ.1.hv_lt (σ.1.pi 0) (σ.1.hpi_ne 0); omega)
  else if hrk : r.val < k + 1 then
    pairSwapMid σ r (by omega) hrk
  else
    if hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val then
      pairLastStep σ hvb
    else if hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1) then
      pairLastFlip σ hbne
    else
      p

private lemma pairStep_zeroStep {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val = 0) (hvb : (p.1.1.v (p.1.1.pi 0)).val + 1 < N) :
    pairStep hN p = pairZeroStep p.1 hvb := by
  unfold pairStep; rw [dif_pos hr0, dif_pos hvb]

private lemma pairStep_zeroCorner {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val = 0) (hvb : ¬ (p.1.1.v (p.1.1.pi 0)).val + 1 < N) :
    pairStep hN p = pairZeroCorner hN p.1 (by have := p.1.1.hv_lt (p.1.1.pi 0) (p.1.1.hpi_ne 0); omega) := by
  unfold pairStep; rw [dif_pos hr0, dif_neg hvb]

private lemma pairStep_swapMid {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val ≠ 0) (hrk : p.2.val < k + 1) :
    pairStep hN p = pairSwapMid p.1 p.2 (by omega) hrk := by
  unfold pairStep; rw [dif_neg hr0, dif_pos hrk]

private lemma pairStep_lastStep {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val ≠ 0) (hrk : ¬ p.2.val < k + 1)
    (hvb : 0 < (p.1.1.v (p.1.1.pi (Fin.last k))).val) :
    pairStep hN p = pairLastStep p.1 hvb := by
  unfold pairStep; rw [dif_neg hr0, dif_neg hrk, dif_pos hvb]

private lemma pairStep_lastFlip {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hr0 : p.2.val ≠ 0) (hrk : ¬ p.2.val < k + 1)
    (hvb : ¬ 0 < (p.1.1.v (p.1.1.pi (Fin.last k))).val)
    (hbne : p.1.1.pi (Fin.last k) ≠ Fin.last (k + 1)) :
    pairStep hN p = pairLastFlip p.1 hbne := by
  unfold pairStep; rw [dif_neg hr0, dif_neg hrk, dif_neg hvb, dif_pos hbne]

private lemma pairStep_equator {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) (hp : isEquator p) :
    pairStep hN p = p := by
  rcases hp with ⟨hr, hpi, hv⟩
  have hr0 : p.2.val ≠ 0 := by rw [hr]; simp
  have hrk : ¬ p.2.val < k + 1 := by rw [hr]; simp
  have hvb : ¬ 0 < (p.1.1.v (p.1.1.pi (Fin.last k))).val := by rw [hpi]; omega
  have hbne : ¬ p.1.1.pi (Fin.last k) ≠ Fin.last (k + 1) := not_not.mpr hpi
  unfold pairStep; rw [dif_neg hr0, dif_neg hrk, dif_neg hvb, dif_neg hbne]

private lemma pairStep_involutive {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) :
    pairStep hN (pairStep hN p) = p := by
  rcases p with ⟨σ, r⟩
  by_cases hr0 : r.val = 0
  · have hr_eq : r = 0 := Fin.ext hr0
    by_cases hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N
    · rw [pairStep_zeroStep hN (σ, r) hr0 hvb]
      set q := pairZeroStep σ hvb
      have hq_r : q.2.val ≠ 0 := by simp [q, pairZeroStep]
      have hq_rk : ¬ q.2.val < k + 1 := by simp [q, pairZeroStep]
      have hq_pilast : q.1.1.pi (Fin.last k) = σ.1.pi 0 := by simp [q, pairZeroStep]
      have hq_vb : 0 < (q.1.1.v (q.1.1.pi (Fin.last k))).val := by
        rw [hq_pilast]; simp [q, pairZeroStep]
      rw [pairStep_lastStep hN q hq_r hq_rk hq_vb]
      ext1
      · apply Subtype.ext
        refine CubeSimplex.ext_raw rfl ?_ rfl ?_
        · funext i; apply Fin.ext; dsimp only [pairLastStep]
          by_cases hib : i = σ.1.pi 0
          · rw [if_pos (by rw [hq_pilast]; exact hib)]
            dsimp only; rw [hq_pilast]; simp [q, pairZeroStep, hib]
          · rw [if_neg (by rw [hq_pilast]; exact hib)]
            simp [q, pairZeroStep, hib]
        · funext t
          dsimp only [pairLastStep]; rw [hq_pilast]
          split_ifs with ht
          · have : t = 0 := Fin.ext ht; subst this; rfl
          · simp only [q, pairZeroStep]
            have hlt : t.val - 1 + 1 < k + 1 := by omega
            simp only [hlt, ↓reduceDIte]
            congr 1; ext; dsimp; omega
      · exact hr_eq.symm
    · rw [pairStep_zeroCorner hN (σ, r) hr0 hvb]
      have hvb_eq : (σ.1.v (σ.1.pi 0)).val + 1 = N := by
        have := σ.1.hv_lt (σ.1.pi 0) (σ.1.hpi_ne 0); omega
      set q := pairZeroCorner hN σ hvb_eq
      have hq_r : q.2.val = 0 := by simp [q, pairZeroCorner]
      have hq_pi0 : q.1.1.pi 0 = σ.1.a := by simp [q, pairZeroCorner]
      have hq_a : q.1.1.a = σ.1.pi 0 := rfl
      have hq_vb : ¬ (q.1.1.v (q.1.1.pi 0)).val + 1 < N := by
        rw [hq_pi0]
        have hab : σ.1.a ≠ σ.1.pi 0 := (σ.1.hpi_ne 0).symm
        simp [q, pairZeroCorner, hab]; omega
      rw [pairStep_zeroCorner hN q hq_r hq_vb]
      ext1
      · apply Subtype.ext
        refine CubeSimplex.ext_raw (by simp [pairZeroCorner, hq_pi0]) ?_ rfl ?_
        · funext i; apply Fin.ext
          unfold pairZeroCorner; dsimp only
          by_cases hia : i = σ.1.a
          · rw [if_pos (by rw [hq_pi0]; exact hia)]
            dsimp only; simp [hia, σ.1.hv_a]
          · rw [if_neg (by rw [hq_pi0]; exact hia)]
            by_cases hib : i = σ.1.pi 0
            · rw [if_pos (by rw [hq_a]; exact hib)]
              dsimp only; rw [hib]; omega
            · rw [if_neg (by rw [hq_a]; exact hib)]
              simp [q, pairZeroCorner, hia, hib]
        · funext t
          unfold pairZeroCorner; dsimp only
          rw [hq_a]
          by_cases ht : t.val = 0
          · have ht0 : t = 0 := Fin.ext ht; subst ht0; simp
          · rw [if_neg ht]; dsimp only [q, pairZeroCorner]; rw [if_neg ht]
      · exact hr_eq.symm
  · by_cases hrk : r.val < k + 1
    · rw [pairStep_swapMid hN (σ, r) hr0 hrk]
      set q := pairSwapMid σ r (by omega) hrk
      have hq_r : q.2 = r := rfl
      rw [pairStep_swapMid hN q (by rwa [hq_r]) (by rwa [hq_r])]
      ext1
      · apply Subtype.ext
        dsimp only [pairSwapMid, q]
        refine CubeSimplex.ext_raw rfl rfl rfl ?_
        funext t; simp [Function.comp_apply]
      · rfl
    · have hr_last : r = Fin.last (k + 1) := by ext; simp [Fin.last]; omega
      by_cases hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val
      · rw [pairStep_lastStep hN (σ, r) hr0 hrk hvb]
        set q := pairLastStep σ hvb
        have hq_r : q.2.val = 0 := by simp [q, pairLastStep]
        have hq_pi0 : q.1.1.pi 0 = σ.1.pi (Fin.last k) := by simp [q, pairLastStep]
        have hq_vb : (q.1.1.v (q.1.1.pi 0)).val + 1 < N := by
          rw [hq_pi0]
          have hlt := σ.1.hv_lt (σ.1.pi (Fin.last k)) (σ.1.hpi_ne (Fin.last k))
          simp [q, pairLastStep]; omega
        rw [pairStep_zeroStep hN q hq_r hq_vb]
        ext1
        · apply Subtype.ext
          refine CubeSimplex.ext_raw rfl ?_ rfl ?_
          · funext i; apply Fin.ext; dsimp only [pairZeroStep]
            by_cases hib : i = σ.1.pi (Fin.last k)
            · rw [if_pos (by rw [hq_pi0]; exact hib)]
              dsimp only; rw [hq_pi0]; simp [q, pairLastStep, hib]; omega
            · rw [if_neg (by rw [hq_pi0]; exact hib)]
              simp [q, pairLastStep, hib]
          · funext t
            dsimp only [pairZeroStep]; rw [hq_pi0]
            split_ifs with ht
            · simp only [q, pairLastStep]
              have hne0 : (t.val + 1) ≠ 0 := by omega
              simp only [hne0, ↓reduceDIte]
              rfl
            · have : t = Fin.last k := by ext; simp [Fin.last]; omega
              rw [this]
        · exact hr_last.symm
      · by_cases hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1)
        · rw [pairStep_lastFlip hN (σ, r) hr0 hrk hvb hbne]
          set q := pairLastFlip σ hbne
          have hq_r : q.2.val ≠ 0 := by simp [q, pairLastFlip]
          have hq_rk : ¬ q.2.val < k + 1 := by simp [q, pairLastFlip]
          have hq_vb : ¬ 0 < (q.1.1.v (q.1.1.pi (Fin.last k))).val := hvb
          have hq_bne : q.1.1.pi (Fin.last k) ≠ Fin.last (k + 1) := hbne
          rw [pairStep_lastFlip hN q hq_r hq_rk hq_vb hq_bne]
          ext1
          · apply Subtype.ext
            refine CubeSimplex.ext_raw rfl rfl ?_ rfl
            funext i; simp only [pairLastFlip, q]; split_ifs <;> simp
          · exact hr_last.symm
        · push Not at hbne
          have heq : isEquator (σ, r) := ⟨hr_last, hbne, by dsimp only; rw [hbne] at hvb; omega⟩
          rw [pairStep_equator hN (σ, r) heq, pairStep_equator hN (σ, r) heq]

private lemma pairStep_ne_of_not_equator {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N)
    (hneq : ¬ isEquator p) : pairStep hN p ≠ p := by
  rcases p with ⟨σ, r⟩
  intro heq
  by_cases hr0 : r.val = 0
  · by_cases hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N
    · rw [pairStep_zeroStep hN (σ, r) hr0 hvb] at heq
      have hr2 := congr_arg (fun q : FacePair k N => q.2.val) heq
      simp [pairZeroStep] at hr2; omega
    · rw [pairStep_zeroCorner hN (σ, r) hr0 hvb] at heq
      have ha := congr_arg (fun q : FacePair k N => q.1.1.a) heq
      simp [pairZeroCorner] at ha
      exact σ.1.hpi_ne 0 ha
  · by_cases hrk : r.val < k + 1
    · rw [pairStep_swapMid hN (σ, r) hr0 hrk] at heq
      have hpi := congr_arg (fun q : FacePair k N => q.1.1.pi ⟨r.val, hrk⟩) heq
      simp [pairSwapMid] at hpi
      have := congr_arg Fin.val (σ.1.hpi_inj hpi); dsimp at this; omega
    · by_cases hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val
      · rw [pairStep_lastStep hN (σ, r) hr0 hrk hvb] at heq
        have hr2 := congr_arg (fun q : FacePair k N => q.2.val) heq
        simp [pairLastStep] at hr2; omega
      · by_cases hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1)
        · rw [pairStep_lastFlip hN (σ, r) hr0 hrk hvb hbne] at heq
          have hs := congr_arg (fun q : FacePair k N => q.1.1.s (σ.1.pi (Fin.last k))) heq
          simp [pairLastFlip] at hs
        · push Not at hbne
          apply hneq
          refine ⟨by ext; simp [Fin.last]; omega, hbne, ?_⟩
          dsimp only; rw [hbne] at hvb; omega

private def faceVerts {k N : ℕ} (p : FacePair k N) : Finset (Fin (k + 2) → ℤ) :=
  (Finset.univ.erase p.2).image (vert p.1.1)

private lemma pairStep_preserves_faceVerts {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) :
    faceVerts (pairStep hN p) = faceVerts p := by
  have hZeroStep : ∀ (σ : UpperSimplex k N) (hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N),
      faceVerts (pairZeroStep σ hvb) = faceVerts (σ, 0) := by
    intro σ hvb
    set q := pairZeroStep σ hvb
    have hvert_shift : ∀ j : Fin (k + 1), vert q.1.1 j.castSucc = vert σ.1 j.succ := by
      intro j; funext i; unfold vert
      have hs : q.1.1.s i = σ.1.s i := rfl
      rw [hs]; congr 1
      by_cases hib : i = σ.1.pi 0
      · subst hib
        have hno : ¬ ∃ t : Fin (k + 1), t.val < j.castSucc.val ∧ q.1.1.pi t = σ.1.pi 0 := by
          rintro ⟨t, htj, ht⟩
          have hlt : t.val + 1 < k + 1 := by have := j.isLt; simp at htj; omega
          simp only [q, pairZeroStep, hlt, ↓reduceDIte] at ht
          have := congr_arg Fin.val (σ.1.hpi_inj ht); dsimp at this; omega
        have hyes : ∃ t : Fin (k + 1), t.val < j.succ.val ∧ σ.1.pi t = σ.1.pi 0 :=
          ⟨0, by simp, rfl⟩
        rw [if_neg hno, if_pos hyes]; simp [q, pairZeroStep]
      · have hv : (q.1.1.v i).val = (σ.1.v i).val := by simp [q, pairZeroStep, hib]
        rw [hv]; congr 1
        have heq : (∃ t : Fin (k + 1), t.val < j.castSucc.val ∧ q.1.1.pi t = i) ↔
            (∃ t : Fin (k + 1), t.val < j.succ.val ∧ σ.1.pi t = i) := by
          constructor
          · rintro ⟨t, htj, ht⟩
            have hlt : t.val + 1 < k + 1 := by have := j.isLt; simp at htj; omega
            simp only [q, pairZeroStep, hlt, ↓reduceDIte] at ht
            exact ⟨⟨t.val + 1, hlt⟩, by simp at htj ⊢; omega, ht⟩
          · rintro ⟨t, htj, ht⟩
            have ht0 : t.val ≠ 0 := by
              intro h0; have : t = 0 := Fin.ext h0; rw [this] at ht; exact hib ht.symm
            refine ⟨⟨t.val - 1, by omega⟩, by simp at htj ⊢; omega, ?_⟩
            have hlt : t.val - 1 + 1 < k + 1 := by have := t.isLt; omega
            simp only [q, pairZeroStep, hlt, ↓reduceDIte]
            convert ht using 2; ext; dsimp; omega
        rw [if_congr heq rfl rfl]
    ext x
    simp only [faceVerts, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjlt : j.val < k + 1 := by
        have := j.isLt
        have hne : j.val ≠ k + 1 := fun h => hj (by ext; simp [q, pairZeroStep, Fin.last, h])
        omega
      let j0 : Fin (k + 1) := ⟨j.val, hjlt⟩
      exact ⟨j0.succ, Fin.succ_ne_zero _, (hvert_shift j0).symm⟩
    · rintro ⟨j, hj, rfl⟩
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      let j0 : Fin (k + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
      refine ⟨j0.castSucc, ?_, ?_⟩
      · intro heq; have := congr_arg Fin.val heq; simp [q, pairZeroStep, Fin.last, j0] at this; omega
      · have hj_eq : j0.succ = j := by ext; simp [j0]; omega
        rw [hvert_shift j0, hj_eq]
  rcases p with ⟨σ, r⟩
  by_cases hr0 : r.val = 0
  · have hr_eq : r = 0 := Fin.ext hr0; subst hr_eq
    by_cases hvb : (σ.1.v (σ.1.pi 0)).val + 1 < N
    · rw [pairStep_zeroStep hN (σ, 0) rfl hvb]; exact hZeroStep σ hvb
    · rw [pairStep_zeroCorner hN (σ, 0) rfl hvb]
      have hvb_eq : (σ.1.v (σ.1.pi 0)).val + 1 = N := by
        have := σ.1.hv_lt (σ.1.pi 0) (σ.1.hpi_ne 0); omega
      set q := pairZeroCorner hN σ hvb_eq
      have hq_r : q.2 = 0 := rfl
      suffices h : ∀ j : Fin (k + 2), j ≠ 0 → vert q.1.1 j = vert σ.1 j by
        ext x
        simp only [faceVerts, hq_r, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ (h j hj).symm⟩,
               fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ h j hj⟩⟩
      intro j hj
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0))
      funext i; unfold vert
      have hs : q.1.1.s i = σ.1.s i := rfl
      rw [hs]; congr 1
      by_cases hib : i = σ.1.pi 0
      · subst hib
        have hno : ¬ ∃ t : Fin (k + 1), t.val < j.val ∧ q.1.1.pi t = σ.1.pi 0 := by
          rintro ⟨t, _, ht⟩; exact q.1.1.hpi_ne t ht
        have hyes : ∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = σ.1.pi 0 := ⟨0, hjpos, rfl⟩
        rw [if_neg hno, if_pos hyes]; simp [q, pairZeroCorner]; omega
      · by_cases hia : i = σ.1.a
        · subst hia
          have hyes : ∃ t : Fin (k + 1), t.val < j.val ∧ q.1.1.pi t = σ.1.a :=
            ⟨0, hjpos, by simp [q, pairZeroCorner]⟩
          have hno : ¬ ∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = σ.1.a := by
            rintro ⟨t, _, ht⟩; exact σ.1.hpi_ne t ht
          rw [if_pos hyes, if_neg hno]; simp [q, pairZeroCorner, hib, σ.1.hv_a]; omega
        · have hv : (q.1.1.v i).val = (σ.1.v i).val := by simp [q, pairZeroCorner, hib, hia]
          rw [hv]; congr 1
          have heq : (∃ t : Fin (k + 1), t.val < j.val ∧ q.1.1.pi t = i) ↔
              (∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = i) := by
            constructor
            · rintro ⟨t, htj, ht⟩
              simp only [q, pairZeroCorner] at ht
              split_ifs at ht with ht0
              · exact absurd ht.symm hia
              · exact ⟨t, htj, ht⟩
            · rintro ⟨t, htj, ht⟩
              have ht0 : t ≠ 0 := fun h0 => hib (h0 ▸ ht).symm
              exact ⟨t, htj, by simp [q, pairZeroCorner, ht0, ht]⟩
          rw [if_congr heq rfl rfl]
  · by_cases hrk : r.val < k + 1
    · rw [pairStep_swapMid hN (σ, r) hr0 hrk]
      set q := pairSwapMid σ r (by omega) hrk
      have hq_r : q.2 = r := rfl
      suffices h : ∀ j : Fin (k + 2), j ≠ r → vert q.1.1 j = vert σ.1 j by
        ext x
        simp only [faceVerts, hq_r, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ (h j hj).symm⟩,
               fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ h j hj⟩⟩
      intro j hj
      have hjr : j.val ≠ r.val := fun h => hj (Fin.ext h)
      let t1 : Fin (k + 1) := ⟨r.val - 1, by omega⟩
      let t2 : Fin (k + 1) := ⟨r.val, hrk⟩
      let e := Equiv.swap t1 t2
      funext i; unfold vert
      have hs : q.1.1.s i = σ.1.s i := rfl
      have hv : q.1.1.v i = σ.1.v i := rfl
      rw [hs, hv]; congr 2
      have heq : (∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi (e t) = i) ↔
          (∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = i) := by
        have hlt_inv : ∀ t : Fin (k + 1), (e t).val < j.val ↔ t.val < j.val := by
          intro t
          by_cases h1 : t = t1
          · subst h1; simp [e, t1, t2]; omega
          · by_cases h2 : t = t2
            · subst h2; simp [e, t1, t2]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact ⟨fun ⟨t, htj, ht⟩ => ⟨e t, (hlt_inv t).mpr htj, ht⟩,
               fun ⟨t, htj, ht⟩ => ⟨e t, (hlt_inv t).mpr htj, by simpa [e] using ht⟩⟩
      simp only [q, pairSwapMid, Function.comp_apply]
      rw [if_congr heq rfl rfl]
    · have hr_last : r = Fin.last (k + 1) := by ext; simp [Fin.last]; omega
      subst hr_last
      by_cases hvb : 0 < (σ.1.v (σ.1.pi (Fin.last k))).val
      · rw [pairStep_lastStep hN (σ, Fin.last (k + 1)) hr0 hrk hvb]
        set q := pairLastStep σ hvb
        have hq_vb : (q.1.1.v (q.1.1.pi 0)).val + 1 < N := by
          have hlt := σ.1.hv_lt (σ.1.pi (Fin.last k)) (σ.1.hpi_ne (Fin.last k))
          simp [q, pairLastStep]; omega
        have hback : pairZeroStep q.1 hq_vb = (σ, Fin.last (k + 1)) := by
          have hinv := pairStep_involutive hN (σ, Fin.last (k + 1))
          have h1 : pairStep hN (σ, Fin.last (k + 1)) = q :=
            pairStep_lastStep hN (σ, Fin.last (k + 1)) hr0 hrk hvb
          rw [h1] at hinv
          have h2 : pairStep hN q = pairZeroStep q.1 hq_vb :=
            pairStep_zeroStep hN q rfl hq_vb
          rw [← h2]; exact hinv
        have hq0 : q = (q.1, 0) := rfl
        rw [hq0, ← hZeroStep q.1 hq_vb, hback]
      · by_cases hbne : σ.1.pi (Fin.last k) ≠ Fin.last (k + 1)
        · rw [pairStep_lastFlip hN (σ, Fin.last (k + 1)) hr0 hrk hvb hbne]
          set q := pairLastFlip σ hbne
          have hq_r : q.2 = Fin.last (k + 1) := rfl
          suffices h : ∀ j : Fin (k + 2), j ≠ Fin.last (k + 1) → vert q.1.1 j = vert σ.1 j by
            ext x
            simp only [faceVerts, hq_r, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ (h j hj).symm⟩,
                   fun ⟨j, hj, hx⟩ => ⟨j, hj, hx ▸ h j hj⟩⟩
          intro j hj
          have hjlt : j.val < k + 1 := by
            have := j.isLt; have : j.val ≠ k + 1 := fun h => hj (by ext; simp [Fin.last, h]); omega
          funext i; unfold vert
          by_cases hib : i = σ.1.pi (Fin.last k)
          · subst hib
            have hno : ¬ ∃ t : Fin (k + 1), t.val < j.val ∧ σ.1.pi t = σ.1.pi (Fin.last k) := by
              rintro ⟨t, htj, ht⟩
              have := congr_arg Fin.val (σ.1.hpi_inj ht); simp [Fin.last] at this; omega
            have hv0 : (σ.1.v (σ.1.pi (Fin.last k))).val = 0 := by omega
            simp [q, pairLastFlip, hno, hv0]
          · simp [q, pairLastFlip, hib]
        · push Not at hbne
          have heq : isEquator (σ, Fin.last (k + 1)) := ⟨rfl, hbne, by dsimp only; rw [hbne] at hvb; omega⟩
          rw [pairStep_equator hN (σ, Fin.last (k + 1)) heq]

private def embedEquator {k N : ℕ} (hN : 1 ≤ N) (τ : CubeSimplex k N) : FacePair k N :=
  (⟨{ a := τ.a.castSucc
      v := Fin.snoc τ.v ⟨0, by omega⟩
      s := Fin.snoc τ.s true
      pi := Fin.snoc (fun t => (τ.pi t).castSucc) (Fin.last (k + 1))
      hv_a := by simp [Fin.snoc_castSucc, τ.hv_a]
      hv_lt := by
        intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro _; simp [Fin.snoc_last]; omega
        · intro hi; simp only [Fin.snoc_castSucc]
          exact τ.hv_lt i' (fun h => hi (congr_arg Fin.castSucc h))
      hpi_inj := by
        intro t1 t2
        refine Fin.lastCases ?_ (fun t1' => ?_) t1 <;> refine Fin.lastCases ?_ (fun t2' => ?_) t2
        · intro _; rfl
        · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd h.symm (Fin.castSucc_ne_last _)
        · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd h (Fin.castSucc_ne_last _)
        · intro h; simp only [Fin.snoc_castSucc] at h
          exact congr_arg Fin.castSucc (τ.hpi_inj (Fin.castSucc_injective _ h))
      hpi_ne := by
        intro t
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [Fin.snoc_last]; exact (Fin.castSucc_ne_last _).symm
        · simp only [Fin.snoc_castSucc]
          exact fun h => τ.hpi_ne t' (Fin.castSucc_injective _ h) }, by simp⟩, Fin.last (k + 1))

private lemma embedEquator_isEquator {k N : ℕ} (hN : 1 ≤ N) (τ : CubeSimplex k N) :
    isEquator (embedEquator hN τ) := ⟨rfl, by simp [embedEquator], by simp [embedEquator]⟩

private lemma embedEquator_inj {k N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (@embedEquator k N hN) := by
  intro τ₁ τ₂ h
  have ha : τ₁.a = τ₂.a :=
    Fin.castSucc_injective _ (congr_arg (fun p : FacePair k N => p.1.1.a) h)
  have hv : τ₁.v = τ₂.v := by
    funext i; simpa [embedEquator] using congr_arg (fun p : FacePair k N => p.1.1.v i.castSucc) h
  have hs : τ₁.s = τ₂.s := by
    funext i; simpa [embedEquator] using congr_arg (fun p : FacePair k N => p.1.1.s i.castSucc) h
  have hpi : τ₁.pi = τ₂.pi := by
    funext t
    have ht := congr_arg (fun p : FacePair k N => p.1.1.pi t.castSucc) h
    simp only [embedEquator, Fin.snoc_castSucc] at ht
    exact Fin.castSucc_injective _ ht
  exact CubeSimplex.ext_raw ha hv hs hpi

private lemma embedEquator_surj {k N : ℕ} (hN : 1 ≤ N) (p : FacePair k N) (hp : isEquator p) :
    ∃ τ : CubeSimplex k N, embedEquator hN τ = p := by
  rcases p with ⟨⟨σ, hs_last⟩, r⟩
  rcases hp with ⟨rfl, hpi_last, hv_last⟩
  have ha_lt : σ.a.val < k + 1 := by
    have hne : σ.a ≠ Fin.last (k + 1) := by rw [← hpi_last]; exact (σ.hpi_ne (Fin.last k)).symm
    have := σ.a.isLt; have : σ.a.val ≠ k + 1 := fun h => hne (by ext; simp [Fin.last, h]); omega
  have hpi_lt : ∀ t : Fin k, (σ.pi t.castSucc).val < k + 1 := by
    intro t
    have hne : σ.pi t.castSucc ≠ Fin.last (k + 1) := by
      rw [← hpi_last]; intro h; exact Fin.castSucc_ne_last t (σ.hpi_inj h)
    have := (σ.pi t.castSucc).isLt
    have : (σ.pi t.castSucc).val ≠ k + 1 := fun h => hne (by ext; simp [Fin.last, h]); omega
  let τ : CubeSimplex k N :=
    { a := ⟨σ.a.val, ha_lt⟩
      v := fun i => σ.v i.castSucc
      s := fun i => σ.s i.castSucc
      pi := fun t => ⟨(σ.pi t.castSucc).val, hpi_lt t⟩
      hv_a := by
        have : (⟨σ.a.val, ha_lt⟩ : Fin (k + 1)).castSucc = σ.a := by ext; rfl
        rw [this]; exact σ.hv_a
      hv_lt := fun i hi => σ.hv_lt i.castSucc (fun h => hi (Fin.ext (by simpa using congr_arg Fin.val h)))
      hpi_inj := fun t1 t2 h => by
        have h1 : σ.pi t1.castSucc = σ.pi t2.castSucc := Fin.ext (by simpa using congr_arg Fin.val h)
        exact Fin.castSucc_injective _ (σ.hpi_inj h1)
      hpi_ne := fun t h => σ.hpi_ne t.castSucc (Fin.ext (by simpa using congr_arg Fin.val h)) }
  dsimp at hpi_last hv_last
  refine ⟨τ, ?_⟩
  ext1
  · apply Subtype.ext
    apply CubeSimplex.ext_raw (by ext; rfl)
    · funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · ext; simp [embedEquator, hv_last]
      · simp [embedEquator, τ]
    · funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [embedEquator, hs_last]
      · simp [embedEquator, τ]
    · funext t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp [embedEquator, hpi_last]
      · ext; simp [embedEquator, τ]
  · rfl

private lemma embedEquator_faceVerts {k N : ℕ} (hN : 1 ≤ N) (τ : CubeSimplex k N) :
    faceVerts (embedEquator hN τ) =
      (Finset.univ.image (vert τ)).image (fun x => Fin.snoc x (0 : ℤ)) := by
  have hv_eq : ∀ j : Fin (k + 1),
      vert (embedEquator hN τ).1.1 j.castSucc = Fin.snoc (vert τ j) 0 := by
    intro j; funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [Fin.snoc_last]; unfold vert
      have hno : ¬ ∃ t : Fin (k + 1), t.val < j.castSucc.val ∧
          (embedEquator hN τ).1.1.pi t = Fin.last (k + 1) := by
        rintro ⟨t, htj, ht⟩
        have hlt : t.val < k := by have := j.isLt; simp at htj; omega
        let t' : Fin k := ⟨t.val, hlt⟩
        have hteq : t = t'.castSucc := by ext; rfl
        rw [hteq] at ht; simp only [embedEquator, Fin.snoc_castSucc] at ht
        exact Fin.castSucc_ne_last _ ht
      rw [if_neg hno]; simp [embedEquator]
    · simp only [Fin.snoc_castSucc]; unfold vert
      have hs : (embedEquator hN τ).1.1.s i'.castSucc = τ.s i' := by simp [embedEquator]
      have hv : ((embedEquator hN τ).1.1.v i'.castSucc).val = (τ.v i').val := by simp [embedEquator]
      rw [hs, hv]; congr 2
      have heq : (∃ t : Fin (k + 1), t.val < j.castSucc.val ∧ (embedEquator hN τ).1.1.pi t = i'.castSucc) ↔
          (∃ t : Fin k, t.val < j.val ∧ τ.pi t = i') := by
        constructor
        · rintro ⟨t, htj, ht⟩
          have hlt : t.val < k := by have := j.isLt; simp at htj; omega
          let t' : Fin k := ⟨t.val, hlt⟩
          have hteq : t = t'.castSucc := by ext; rfl
          rw [hteq] at ht; simp only [embedEquator, Fin.snoc_castSucc] at ht
          exact ⟨t', by simpa [t'] using htj, Fin.castSucc_injective _ ht⟩
        · rintro ⟨t, htj, ht⟩; exact ⟨t.castSucc, by simpa using htj, by simp [embedEquator, ht]⟩
      rw [if_congr heq rfl rfl]
  ext x
  simp only [faceVerts, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hjlt : j.val < k + 1 := by
      have := j.isLt; have hne : j.val ≠ k + 1 := fun h => hj (by ext; simp [embedEquator, Fin.last, h]); omega
    let j0 : Fin (k + 1) := ⟨j.val, hjlt⟩
    exact ⟨vert τ j0, ⟨j0, rfl⟩, (hv_eq j0).symm⟩
  · rintro ⟨_, ⟨j0, rfl⟩, rfl⟩
    exact ⟨j0.castSucc, by simp [embedEquator, Fin.castSucc_ne_last], hv_eq j0⟩

private lemma sum_involution_zmod2 {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (g : α → ZMod 2) (S : Finset α)
    (hmem : ∀ a ∈ S, f a ∈ S) (hinv : ∀ a ∈ S, f (f a) = a)
    (hne : ∀ a ∈ S, f a ≠ a) (hg : ∀ a ∈ S, g (f a) = g a) :
    ∑ a ∈ S, g a = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hE : S = ∅
    · subst hE; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hfa : f a ∈ S := hmem a ha
      have hnea : f a ≠ a := hne a ha
      let S' := (S.erase a).erase (f a)
      have hS'_sub : S' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), fun heq => ?_⟩
        have : a ∉ S' := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)) rfl
        exact this (heq ▸ ha)
      have hS'_mem : ∀ x ∈ S', f x ∈ S' := by
        intro x hx
        have hx1 := Finset.ne_of_mem_erase hx
        have hx2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        have hxS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxS⟩⟩
        · intro heq; have := congr_arg f heq; rw [hinv x hxS, hinv a ha] at this; exact hx2 this
        · intro heq; have := congr_arg f heq; rw [hinv x hxS] at this; exact hx1 this
      have hS'_sum : ∑ x ∈ S', g x = 0 :=
        ih S' hS'_sub hS'_mem
          (fun x hx => hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          (fun x hx => hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          (fun x hx => hg x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      have hfa_in : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hnea, hfa⟩
      rw [← Finset.add_sum_erase S g ha, ← Finset.add_sum_erase (S.erase a) g hfa_in]
      change g a + (g (f a) + ∑ x ∈ S', g x) = 0
      rw [hS'_sum, add_zero, hg a ha, zmod2_add_self]

private lemma kyFan_cube_parity (k N : ℕ) (hN : 1 ≤ N)
    (L : (Fin (k + 1) → ℤ) → ℤ)
    (hL_odd : ∀ x, L (-x) = -L x)
    (hL_nz : ∀ x, (∀ i, |x i| ≤ (N : ℤ)) → (∃ i, |x i| = (N : ℤ)) → L x ≠ 0)
    (hL_nocomp : ∀ (σ : CubeSimplex k N) (i j : Fin (k + 1)),
      L (vert σ i) + L (vert σ j) ≠ 0) :
    (∑ σ : CubeSimplex k N,
      (if IsPosAlt (k + 1) (Finset.univ.image (L ∘ vert σ)) then (1 : ZMod 2) else 0)) = 1 := by
  induction k with
  | zero =>
    have hfin1 : ∀ a b : Fin (0 + 1), a = b := fun a b => Fin.ext (by omega)
    let σpos : CubeSimplex 0 N :=
      { a := 0
        v := fun _ => ⟨N, by omega⟩
        s := fun _ => true
        pi := fun t => Fin.elim0 t
        hv_a := rfl
        hv_lt := fun i hi => absurd (hfin1 i 0) hi
        hpi_inj := fun t => Fin.elim0 t
        hpi_ne := fun t => Fin.elim0 t }
    let σneg : CubeSimplex 0 N := σpos.neg
    have hne : σpos ≠ σneg := by
      intro h; have := congr_arg (fun σ : CubeSimplex 0 N => σ.s 0) h
      simp [σpos, σneg, CubeSimplex.neg] at this
    have huniv : (Finset.univ : Finset (CubeSimplex 0 N)) = {σpos, σneg} := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have ha : σ.a = 0 := hfin1 _ _
      have hv : σ.v = fun _ => ⟨N, by omega⟩ := by
        funext i; ext; rw [hfin1 i σ.a, σ.hv_a]
      have hpi : σ.pi = fun t => Fin.elim0 t := by funext t; exact Fin.elim0 t
      cases hs : σ.s 0
      · right; exact CubeSimplex.ext_raw ha hv (by funext i; rw [hfin1 i 0, hs]; rfl) hpi
      · left; exact CubeSimplex.ext_raw ha hv (by funext i; rw [hfin1 i 0, hs]) hpi
    rw [huniv, Finset.sum_pair hne]
    have hvn : vert σneg 0 = -vert σpos 0 := vert_neg σpos 0
    have hLp_nz : L (vert σpos 0) ≠ 0 :=
      hL_nz (vert σpos 0) (vert_abs_le σpos 0) ⟨0, vert_abs_a σpos 0⟩
    have hLn : L (vert σneg 0) = -L (vert σpos 0) := by rw [hvn, hL_odd]
    have himg : ∀ σ : CubeSimplex 0 N, Finset.univ.image (L ∘ vert σ) = {L (vert σ 0)} := by
      intro σ; ext y; simp
    have hPA1 : ∀ x : ℤ, IsPosAlt 1 {x} ↔ 0 < x := by
      intro x; constructor
      · intro h
        have hx := h.2 x (Finset.mem_singleton_self x)
        have hfilt : (({x} : Finset ℤ).filter (fun y => y.natAbs < x.natAbs)).card = 0 := by simp
        rw [hfilt] at hx; simpa [posSign] using hx
      · intro hx
        refine ⟨Finset.card_singleton x, fun y hy => ?_⟩
        rcases Finset.mem_singleton.mp hy with rfl
        have hfilt : (({y} : Finset ℤ).filter (fun z => z.natAbs < y.natAbs)).card = 0 := by simp
        rw [hfilt]; simpa [posSign] using hx
    rw [himg σpos, himg σneg, hPA1, hPA1, hLn]
    rcases lt_or_gt_of_ne hLp_nz with hlt | hgt
    · have h1 : ¬ (0 < L (vert σpos 0)) := by omega
      have h2 : 0 < -L (vert σpos 0) := by omega
      rw [if_neg h1, if_pos h2]; simp
    · have h1 : ¬ (0 < -L (vert σpos 0)) := by omega
      rw [if_pos hgt, if_neg h1]; simp
  | succ k ih =>
    have hUpper_eq :
        (∑ σ : UpperSimplex k N,
          ∑ r : Fin (k + 2),
            (if IsPosAlt (k + 1) ((Finset.univ.erase r).image (L ∘ vert σ.1))
             then (1 : ZMod 2) else 0)) =
        ∑ σ : UpperSimplex k N,
          (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) ∨
              IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1))
           then (1 : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact kyFan_simplex_parity (L ∘ vert σ.1)
        (fun i => hL_nz (vert σ.1 i) (vert_abs_le σ.1 i) ⟨σ.1.a, vert_abs_a σ.1 i⟩)
        (fun i j => hL_nocomp σ.1 i j)
    have hLHS :
        (∑ σ : UpperSimplex k N,
          ∑ r : Fin (k + 2),
            (if IsPosAlt (k + 1) ((Finset.univ.erase r).image (L ∘ vert σ.1))
             then (1 : ZMod 2) else 0)) = 1 := by
      let g : FacePair k N → ZMod 2 :=
        fun p => if IsPosAlt (k + 1) ((faceVerts p).image L) then 1 else 0
      have hprod :
          (∑ σ : UpperSimplex k N,
            ∑ r : Fin (k + 2),
              (if IsPosAlt (k + 1) ((Finset.univ.erase r).image (L ∘ vert σ.1))
               then (1 : ZMod 2) else 0)) =
          ∑ p : FacePair k N, g p := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun r _ => ?_
        simp only [g, faceVerts, Finset.image_image]
      rw [hprod]
      let EqSet : Finset (FacePair k N) := Finset.univ.filter (fun p => isEquator p)
      let IntSet : Finset (FacePair k N) := Finset.univ.filter (fun p => ¬ isEquator p)
      have hsplit : ∑ p : FacePair k N, g p = (∑ p ∈ EqSet, g p) + ∑ p ∈ IntSet, g p := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => isEquator p) g]
      have hInt_zero : ∑ p ∈ IntSet, g p = 0 := by
        refine sum_involution_zmod2 (pairStep hN) g IntSet ?_ ?_ ?_ ?_
        · intro p hp
          simp only [IntSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          intro heq_p2
          have hfix : pairStep hN (pairStep hN p) = pairStep hN p :=
            pairStep_equator hN (pairStep hN p) heq_p2
          rw [pairStep_involutive hN p] at hfix
          exact pairStep_ne_of_not_equator hN p hp hfix.symm
        · intro p _; exact pairStep_involutive hN p
        · intro p hp
          simp only [IntSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact pairStep_ne_of_not_equator hN p hp
        · intro p _; simp only [g, pairStep_preserves_faceVerts hN p]
      have hEq_img : EqSet = Finset.univ.image (embedEquator hN) := by
        ext p
        simp only [EqSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨embedEquator_surj hN p, fun ⟨τ, hτ⟩ => hτ ▸ embedEquator_isEquator hN τ⟩
      have hEq_one : ∑ p ∈ EqSet, g p = 1 := by
        rw [hEq_img, Finset.sum_image (fun a _ b _ h => embedEquator_inj hN h)]
        let L' : (Fin (k + 1) → ℤ) → ℤ := fun x => L (Fin.snoc (α := fun _ => ℤ) x 0)
        have hL'_odd : ∀ x, L' (-x) = -L' x := by
          intro x
          have hsn : Fin.snoc (α := fun _ => ℤ) (-x) 0 = -Fin.snoc (α := fun _ => ℤ) x 0 := by
            funext i; refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
          simp only [L', hsn, hL_odd]
        have hL'_nz : ∀ x, (∀ i, |x i| ≤ (N : ℤ)) → (∃ i, |x i| = (N : ℤ)) → L' x ≠ 0 := by
          intro x hle ⟨i, hi⟩
          refine hL_nz (Fin.snoc (α := fun _ => ℤ) x 0) ?_ ⟨i.castSucc, by simpa using hi⟩
          intro j; refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp
          · simpa using hle j'
        have hL'_nocomp : ∀ (τ : CubeSimplex k N) (i j : Fin (k + 1)),
            L' (vert τ i) + L' (vert τ j) ≠ 0 := by
          intro τ i j
          have hv : ∀ t : Fin (k + 1), Fin.snoc (vert τ t) 0 ∈ faceVerts (embedEquator hN τ) := by
            intro t; rw [embedEquator_faceVerts hN τ]
            exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
          obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp (hv i)
          obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp (hv j)
          simp only [L', ← hi', ← hj']
          exact hL_nocomp (embedEquator hN τ).1.1 i' j'
        have hcongr : (∑ τ : CubeSimplex k N, g (embedEquator hN τ)) =
            ∑ τ : CubeSimplex k N,
              (if IsPosAlt (k + 1) (Finset.univ.image (L' ∘ vert τ)) then (1 : ZMod 2) else 0) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [g, embedEquator_faceVerts hN τ, Finset.image_image]; rfl
        rw [hcongr]; exact ih L' hL'_odd hL'_nz hL'_nocomp
      rw [hsplit, hEq_one, hInt_zero, add_zero]
    have hRHS :
        (∑ σ : UpperSimplex k N,
          (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) ∨
              IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1))
           then (1 : ZMod 2) else 0)) =
        ∑ σ : CubeSimplex (k + 1) N,
          (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ)) then (1 : ZMod 2) else 0) := by
      have hdisj : ∀ σ : CubeSimplex (k + 1) N,
          ¬ (IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ)) ∧
             IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ))) := by
        intro σ ⟨hP, hN'⟩
        rw [isNegAlt_iff] at hN'
        have hmem : L (vert σ 0) ∈ Finset.univ.image (L ∘ vert σ) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ 0)
        have h1 := hP.2 _ hmem; have h2 := hN'.2 _ hmem
        unfold posSign at h1 h2
        by_cases hev : Even (((Finset.univ.image (L ∘ vert σ)).filter
            (fun y => y.natAbs < (L (vert σ 0)).natAbs)).card)
        · have hodd : ¬ Even (((Finset.univ.image (L ∘ vert σ)).filter
              (fun y => y.natAbs < (L (vert σ 0)).natAbs)).card + 1) := by
            rw [Nat.even_add_one]; exact not_not.mpr hev
          rw [if_pos hev] at h1; rw [if_neg hodd] at h2; omega
        · have hev' : Even (((Finset.univ.image (L ∘ vert σ)).filter
              (fun y => y.natAbs < (L (vert σ 0)).natAbs)).card + 1) := by
            rw [Nat.even_add_one]; exact hev
          rw [if_neg hev] at h1; rw [if_pos hev'] at h2; omega
      have hneg_img : ∀ σ : CubeSimplex (k + 1) N,
          Finset.univ.image (L ∘ vert σ.neg) =
            (Finset.univ.image (L ∘ vert σ)).image (fun x => -x) := by
        intro σ; ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, vert_neg, hL_odd]
        exact ⟨fun ⟨i, hi⟩ => ⟨L (vert σ i), ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, hi⟩, hy⟩ => ⟨i, hi ▸ hy⟩⟩
      have hsplit_or :
          (∑ σ : UpperSimplex k N,
            (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) ∨
                IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1))
             then (1 : ZMod 2) else 0)) =
          (∑ σ : UpperSimplex k N,
            (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) then (1 : ZMod 2) else 0)) +
          (∑ σ : UpperSimplex k N,
            (if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1.neg)) then (1 : ZMod 2) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hNA : IsNegAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1)) ↔
            IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1.neg)) := by
          unfold IsNegAlt; rw [hneg_img]
        rw [hNA]
        by_cases h1 : IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1))
        · have h2 : ¬ IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1.neg)) :=
            fun h => hdisj σ.1 ⟨h1, hNA.mpr h⟩
          simp [h1, h2]
        · by_cases h2 : IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ.1.neg)) <;> simp [h1, h2]
      rw [hsplit_or]
      let P : CubeSimplex (k + 1) N → Prop := fun σ => σ.s (Fin.last (k + 1)) = true
      let hfun : CubeSimplex (k + 1) N → ZMod 2 :=
        fun σ => if IsPosAlt (k + 2) (Finset.univ.image (L ∘ vert σ)) then 1 else 0
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P hfun]
      congr 1
      · refine Finset.sum_bij (fun σ _ => σ.1)
          (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun σ hσ => ⟨⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      · refine Finset.sum_bij (fun σ _ => σ.1.neg)
          (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [P, CubeSimplex.neg, σ.2]⟩)
          (fun _ _ _ _ h => Subtype.ext (by
            have := congr_arg CubeSimplex.neg h
            rwa [CubeSimplex.neg_involutive, CubeSimplex.neg_involutive] at this))
          (fun σ hσ => by
            have hfalse : σ.s (Fin.last (k + 1)) = false := by
              have := (Finset.mem_filter.mp hσ).2
              cases hs : σ.s (Fin.last (k + 1))
              · rfl
              · exact absurd hs this
            exact ⟨⟨σ.neg, by simp [CubeSimplex.neg, hfalse]⟩, Finset.mem_univ _,
              CubeSimplex.neg_involutive σ⟩)
          (fun _ _ => rfl)
    rw [← hRHS, ← hUpper_eq, hLHS]

private def cubeBdry (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {x | (∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1}

private lemma mem_cubeBdry_iff_norm_eq_one {m : ℕ} (x : Fin (m + 1) → ℝ) :
    x ∈ cubeBdry m ↔ ‖x‖ = 1 := by
  have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  constructor
  · rintro ⟨hle, i, hi⟩
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j; simpa [Real.norm_eq_abs] using hle j
    · have h1 := norm_le_pi_norm x i
      simpa [Real.norm_eq_abs, hi] using h1
  · intro hn
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := norm_le_pi_norm x j
      simpa [Real.norm_eq_abs, hn] using h1
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin (m + 1) => ‖x j‖₊)
      refine ⟨i, ?_⟩
      have hsup : ‖x‖ = |x i| := by
        rw [Pi.norm_def, ← Finset.sup'_eq_sup hne, hi]
        simp [Real.norm_eq_abs]
      linarith

private lemma neg_mem_cubeBdry {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : x ∈ cubeBdry m) :
    -x ∈ cubeBdry m := by
  rw [mem_cubeBdry_iff_norm_eq_one] at hx ⊢
  rwa [norm_neg]

private lemma cubeBdry_isCompact (m : ℕ) : IsCompact (cubeBdry m) := by
  have heq : cubeBdry m = Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := by
    ext x; simp [mem_cubeBdry_iff_norm_eq_one]
  rw [heq]
  exact isCompact_sphere 0 1

private theorem borsuk_ulam (m : ℕ) (g : (Fin (m + 1) → ℝ) → (Fin m → ℝ))
    (hg_cont : ContinuousOn g (cubeBdry m)) (hg_odd : ∀ x ∈ cubeBdry m, g (-x) = -g x) :
    ∃ x ∈ cubeBdry m, g x = 0 := by
  by_contra hno
  push Not at hno
  have hBne : (cubeBdry m).Nonempty := ⟨fun _ => 1, fun _ => by simp, ⟨0, by simp⟩⟩
  have hBcomp : IsCompact (cubeBdry m) := cubeBdry_isCompact m
  obtain ⟨x₀, hx₀B, hx₀min⟩ :=
    hBcomp.exists_isMinOn hBne (continuous_norm.comp_continuousOn hg_cont)
  have hε : 0 < ‖g x₀‖ := norm_pos_iff.mpr (hno x₀ hx₀B)
  set ε := ‖g x₀‖
  have hge_ε : ∀ x ∈ cubeBdry m, ε ≤ ‖g x‖ := fun x hx => hx₀min hx
  have huc : UniformContinuousOn g (cubeBdry m) :=
    hBcomp.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc ε hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := lt_trans (div_pos zero_lt_one hδpos) hN_gt
    exact Nat.pos_of_ne_zero (fun h0 => by rw [h0] at this; simp at this)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hinv_lt : (1 : ℝ) / N < δ := by
    have h1 : 1 / δ * δ < N * δ := mul_lt_mul_of_pos_right hN_gt hδpos
    rw [div_mul_cancel₀ _ hδpos.ne'] at h1
    exact (div_lt_iff₀ hNpos).mpr (by linarith)
  let scale : (Fin (m + 1) → ℤ) → (Fin (m + 1) → ℝ) := fun p i => (p i : ℝ) / N
  have hscale_neg : ∀ p, scale (-p) = -scale p := by
    intro p; funext i; simp [scale, neg_div]
  have hscale_mem : ∀ p : Fin (m + 1) → ℤ,
      (∀ i, |p i| ≤ (N : ℤ)) → (∃ i, |p i| = (N : ℤ)) → scale p ∈ cubeBdry m := by
    intro p hle ⟨i, hi⟩
    refine ⟨fun j => ?_, ⟨i, ?_⟩⟩
    · simp only [scale, abs_div, abs_of_pos hNpos]
      rw [div_le_one hNpos]
      exact_mod_cast hle j
    · simp only [scale, abs_div, abs_of_pos hNpos]
      have : |(p i : ℝ)| = (N : ℝ) := by exact_mod_cast hi
      rw [this, div_self hNpos.ne']
  have hex_coord : ∀ p : Fin (m + 1) → ℤ,
      scale p ∈ cubeBdry m → ∃ i : Fin m, ε ≤ |g (scale p) i| := by
    intro p hpB
    have hnorm : ε ≤ ‖g (scale p)‖ := hge_ε (scale p) hpB
    by_cases hm0 : m = 0
    · subst hm0
      have hgz : g (scale p) = 0 := Subsingleton.elim _ _
      rw [hgz, norm_zero] at hnorm; linarith
    · have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne_fin (fun i => ‖g (scale p) i‖₊)
      have hsup : ‖g (scale p)‖ = |g (scale p) i| := by
        rw [Pi.norm_def, ← Finset.sup'_eq_sup hne_fin, hi]; simp [Real.norm_eq_abs]
      exact ⟨i, by linarith⟩
  let idxOf : ∀ (p : Fin (m + 1) → ℤ), scale p ∈ cubeBdry m → Fin m := fun p hB =>
    let hex_nat : ∃ k : ℕ, ∃ hk : k < m, ε ≤ |g (scale p) ⟨k, hk⟩| :=
      let ⟨j, hj⟩ := hex_coord p hB; ⟨j.val, j.isLt, hj⟩
    ⟨Nat.find hex_nat, (Nat.find_spec hex_nat).1⟩
  have hidxOf_ge : ∀ (p : Fin (m + 1) → ℤ) (hB : scale p ∈ cubeBdry m),
      ε ≤ |g (scale p) (idxOf p hB)| := fun p hB =>
    (Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < m, ε ≤ |g (scale p) ⟨k, hk⟩| from
      let ⟨j, hj⟩ := hex_coord p hB; ⟨j.val, j.isLt, hj⟩)).2
  let L : (Fin (m + 1) → ℤ) → ℤ := fun p =>
    if hB : scale p ∈ cubeBdry m then
      let j := idxOf p hB
      if 0 < g (scale p) j then (j.val + 1 : ℤ) else -((j.val + 1 : ℤ))
    else 0
  have hL_odd : ∀ p, L (-p) = -L p := by
    intro p
    by_cases hB : scale p ∈ cubeBdry m
    · have hB' : scale (-p) ∈ cubeBdry m := by rw [hscale_neg]; exact neg_mem_cubeBdry hB
      have hval_eq : ∀ j : Fin m, g (scale (-p)) j = -g (scale p) j := by
        intro j; rw [hscale_neg, hg_odd _ hB, Pi.neg_apply]
      have habs_eq : ∀ j : Fin m, |g (scale (-p)) j| = |g (scale p) j| := by
        intro j; rw [hval_eq, abs_neg]
      have hidx : idxOf (-p) hB' = idxOf p hB := by
        apply Fin.ext
        dsimp only [idxOf]
        congr 1; funext k; simp only [habs_eq]
      simp only [L, hB, hB', ↓reduceDIte, hidx, hval_eq]
      have hge := hidxOf_ge p hB
      have hne0 : g (scale p) (idxOf p hB) ≠ 0 := fun hz => by rw [hz, abs_zero] at hge; linarith
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hpos : 0 < -g (scale p) (idxOf p hB) := by linarith
        have hnot : ¬ (0 < g (scale p) (idxOf p hB)) := by linarith
        simp [hpos, hnot]
      · have hnot : ¬ (0 < -g (scale p) (idxOf p hB)) := by linarith
        simp [hgt, hnot]
    · have hB' : scale (-p) ∉ cubeBdry m := fun h =>
        hB (by have := neg_mem_cubeBdry h; rwa [hscale_neg, neg_neg] at this)
      simp [L, hB, hB']
  have hL_nz : ∀ p, (∀ i, |p i| ≤ (N : ℤ)) → (∃ i, |p i| = (N : ℤ)) → L p ≠ 0 := by
    intro p hle hex
    have hB := hscale_mem p hle hex
    simp only [L, hB, ↓reduceDIte]
    split_ifs <;> omega
  have hL_bound : ∀ p, (L p).natAbs ≤ m := by
    intro p
    by_cases hB : scale p ∈ cubeBdry m
    · simp only [L, hB, ↓reduceDIte]
      have hlt := (idxOf p hB).isLt
      split_ifs <;> omega
    · simp [L, hB]
  have hL_nocomp : ∀ (σ : CubeSimplex m N) (j₁ j₂ : Fin (m + 1)),
      L (vert σ j₁) + L (vert σ j₂) ≠ 0 := by
    intro σ j₁ j₂ hsum
    have hp1B : scale (vert σ j₁) ∈ cubeBdry m :=
      hscale_mem _ (vert_abs_le σ j₁) ⟨σ.a, vert_abs_a σ j₁⟩
    have hp2B : scale (vert σ j₂) ∈ cubeBdry m :=
      hscale_mem _ (vert_abs_le σ j₂) ⟨σ.a, vert_abs_a σ j₂⟩
    have hdist : dist (scale (vert σ j₁)) (scale (vert σ j₂)) < δ := by
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ?_ hinv_lt
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      simp only [Pi.sub_apply, Real.norm_eq_abs, scale, ← sub_div, abs_div, abs_of_pos hNpos]
      rw [div_le_div_iff_of_pos_right hNpos]
      exact_mod_cast vert_diff_le_one σ j₁ j₂ i
    have hgdist : dist (g (scale (vert σ j₁))) (g (scale (vert σ j₂))) < ε :=
      hδ _ hp1B _ hp2B hdist
    simp only [L, hp1B, hp2B, ↓reduceDIte] at hsum
    set i1 := idxOf (vert σ j₁) hp1B
    set i2 := idxOf (vert σ j₂) hp2B
    have hge1' : ε ≤ |g (scale (vert σ j₁)) i1| := hidxOf_ge (vert σ j₁) hp1B
    have hge2' : ε ≤ |g (scale (vert σ j₂)) i2| := hidxOf_ge (vert σ j₂) hp2B
    split_ifs at hsum with hs1 hs2 hs2
    · omega
    · have hi_eq : i1 = i2 := Fin.ext (by omega)
      rw [hi_eq] at hs1 hge1'
      have hge1 : ε ≤ g (scale (vert σ j₁)) i2 := by rwa [abs_of_pos hs1] at hge1'
      have hge2 : g (scale (vert σ j₂)) i2 ≤ -ε := by
        rw [abs_of_nonpos (not_lt.mp hs2)] at hge2'; linarith
      have hcoord : |g (scale (vert σ j₁)) i2 - g (scale (vert σ j₂)) i2| < ε := by
        have hle := norm_le_pi_norm (g (scale (vert σ j₁)) - g (scale (vert σ j₂))) i2
        rw [dist_eq_norm] at hgdist
        simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hgdist
      rw [abs_of_pos (by linarith)] at hcoord; linarith
    · have hi_eq : i1 = i2 := Fin.ext (by omega)
      rw [hi_eq] at hs1 hge1'
      have hge1 : g (scale (vert σ j₁)) i2 ≤ -ε := by
        rw [abs_of_nonpos (not_lt.mp hs1)] at hge1'; linarith
      have hge2 : ε ≤ g (scale (vert σ j₂)) i2 := by rwa [abs_of_pos hs2] at hge2'
      have hcoord : |g (scale (vert σ j₁)) i2 - g (scale (vert σ j₂)) i2| < ε := by
        have hle := norm_le_pi_norm (g (scale (vert σ j₁)) - g (scale (vert σ j₂))) i2
        rw [dist_eq_norm] at hgdist
        simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hgdist
      rw [abs_of_neg (by linarith)] at hcoord; linarith
    · omega
  have hparity := kyFan_cube_parity m N hN1 L hL_odd hL_nz hL_nocomp
  have hzero : (∑ σ : CubeSimplex m N,
      (if IsPosAlt (m + 1) (Finset.univ.image (L ∘ vert σ)) then (1 : ZMod 2) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [if_neg]; intro hPA
    let S := Finset.univ.image (L ∘ vert σ)
    have hSsub : S.image Int.natAbs ⊆ Finset.Icc 1 m := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr
        (hL_nz (vert σ j) (vert_abs_le σ j) ⟨σ.a, vert_abs_a σ j⟩), hL_bound (vert σ j)⟩
    have hinj_abs : Set.InjOn Int.natAbs (S : Set ℤ) := by
      intro x hx y hy habs
      refine natAbs_inj_of_nocomp (fun z hz hnz' => ?_) hx hy habs
      rcases Finset.mem_image.mp hz with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hnz' with ⟨j₂, _, hj₂⟩
      dsimp only [Function.comp_apply] at hj₂
      exact hL_nocomp σ j₁ j₂ (by omega)
    have hcard_eq : (S.image Int.natAbs).card = S.card := Finset.card_image_of_injOn hinj_abs
    have hle_m : (S.image Int.natAbs).card ≤ m :=
      (Finset.card_le_card hSsub).trans (by simp)
    have hSm : S.card = m + 1 := hPA.1
    omega
  rw [hzero] at hparity
  exact absurd hparity (by decide)

end BorsukUlam

open Set Metric Topology OMA.S_mo_253876

private lemma no_plane_patch {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (f : (Fin 2 → ℝ) → (Fin 1 → ℝ)) (hf : ContinuousOn f U) (hi : InjOn f U) : False := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  let k (x : Fin 2 → ℝ) := p + (r / 2) • x
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hmaps : MapsTo k (cubeBdry 1) U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp [k, norm_smul, (mem_cubeBdry_iff_norm_eq_one x).mp hx,
      abs_of_pos hr, Real.norm_eq_abs]
    linarith
  let g := f ∘ k
  have hg : ContinuousOn g (cubeBdry 1) := hf.comp hk.continuousOn hmaps
  obtain ⟨x, hx, hz⟩ := borsuk_ulam 1 (fun x => g x - g (-x))
    (hg.sub (hg.comp continuous_neg.continuousOn (fun _ => neg_mem_cubeBdry)))
    (fun x _ => by simp)
  have he := hi (hmaps hx) (hmaps (neg_mem_cubeBdry hx)) (sub_eq_zero.mp hz)
  have hsc : (r / 2) • x = (r / 2) • (-x) := add_left_cancel he
  have hxn : x = -x := (smul_right_injective _ (by positivity : r / 2 ≠ 0)) hsc
  obtain ⟨i, hi'⟩ := hx.2
  have := congrFun hxn i
  simp only [Pi.neg_apply] at this
  rw [show x i = 0 by linarith] at hi'
  norm_num at hi'

/-- In stereographic coordinates an open patch of an embedded circle would give
a continuous injection from a planar neighborhood into a line. -/
private lemma jordan_no_open_patch {c : Circle → Sphere} (hc : Topology.IsEmbedding c)
    {U : Set Sphere} (ho : IsOpen U) (hne : U.Nonempty) (hU : U ⊆ range c) : False := by
  obtain ⟨p, hp⟩ := hne
  let f := Function.invFun c
  have hcf : ∀ x ∈ U, c (f x) = x := fun x hx => Function.invFun_eq (hU hx)
  have hf : ContinuousOn f U :=
    hc.isInducing.continuousOn_iff.mpr (continuousOn_id.congr hcf)
  let d := chartAt (EuclideanSpace ℝ (Fin 1)) (f p)
  let V := U ∩ f ⁻¹' d.source
  have hV : IsOpen V := hf.isOpen_inter_preimage ho d.open_source
  have hpV : p ∈ V := ⟨hp, mem_chart_source (EuclideanSpace ℝ (Fin 1)) (f p)⟩
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) p
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let s (z : Fin 2 → ℝ) := e.symm (L.symm z)
  let W := L.symm ⁻¹' (e.target ∩ e.symm ⁻¹' V)
  have hW : IsOpen W := (e.continuousOn_symm.isOpen_inter_preimage e.open_target hV).preimage
    L.symm.continuous
  have hn : W.Nonempty := ⟨L (e p), by
    simp only [W, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨e.map_source (mem_chart_source _ _), by change e.symm (e p) ∈ V; rwa [e.left_inv (mem_chart_source _ _)]⟩⟩
  have hs : ContinuousOn s W := e.continuousOn_symm.comp L.symm.continuous.continuousOn
    (fun _ hz => hz.1)
  have hWV : MapsTo s W V := fun _ hz => hz.2
  have hWU : MapsTo s W U := fun x hx => (hWV hx).1
  have hfinj : InjOn f U := fun x hx y hy heq =>
    (hcf x hx).symm.trans ((congrArg c heq).trans (hcf y hy))
  apply no_plane_patch hW hn (fun x => (d (f (s x))).ofLp)
  · exact (PiLp.continuous_ofLp 2 _).continuousOn.comp
      (d.continuousOn.comp (hf.comp hs hWU) (fun x hx => (hWV hx).2)) (mapsTo_univ _ _)
  · intro x hx y hy heq
    apply L.symm.injective
    apply e.symm.injOn hx.1 hy.1
    apply hfinj (hWU hx) (hWU hy)
    apply d.injOn (hWV hx).2 (hWV hy).2
    exact WithLp.ofLp_injective 2 heq

private abbrev E := EuclideanSpace ℝ (Fin 3)

private def halfCone {a : Sphere} (γ : Path a (-a)) (z : ℝ × ℝ) : E :=
  ‖z‖ • (γ.extend ((1 + z.1 / ‖z‖) / 2) : E)

private lemma norm_halfCone {a : Sphere} (γ : Path a (-a)) (z : ℝ × ℝ) :
    ‖halfCone γ z‖ = ‖z‖ := by
  simp [halfCone, norm_smul, norm_eq_of_mem_sphere]

private lemma continuous_halfCone {a : Sphere} (γ : Path a (-a)) :
    Continuous (halfCone γ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt, show halfCone γ 0 = 0 by simp [halfCone],
      tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_halfCone, norm_zero] using
      (continuous_norm.continuousAt (x := (0 : ℝ × ℝ))).tendsto
  · have hn := norm_ne_zero_iff.mpr hz
    exact continuous_norm.continuousAt.smul
      (continuous_subtype_val.continuousAt.comp
        (γ.continuous_extend.continuousAt.comp (by fun_prop (disch := assumption))))

private lemma halfCone_axis {a : Sphere} (γ : Path a (-a)) (z : ℝ × ℝ) (hz : z.2 = 0) :
    halfCone γ z = -halfCone γ (-z) := by
  obtain ⟨x,y⟩ := z
  change y = 0 at hz
  subst y
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [halfCone, Prod.norm_def, Real.norm_eq_abs, abs_of_neg hx, hx.ne, le_of_lt hx]
  · simp [halfCone]
  · simp [halfCone, Prod.norm_def, Real.norm_eq_abs, abs_of_pos hx, hx.ne', le_of_lt hx]

private def pathCone {a : Sphere} (γ : Path a (-a)) (z : ℝ × ℝ) : E :=
  if 0 ≤ z.2 then halfCone γ z else -halfCone γ (-z)

private lemma continuous_pathCone {a : Sphere} (γ : Path a (-a)) :
    Continuous (pathCone γ) :=
  (continuous_halfCone γ).if_le ((continuous_halfCone γ).comp continuous_neg).neg
    continuous_const continuous_snd (fun z hz => halfCone_axis γ z hz.symm)

private lemma pathCone_neg {a : Sphere} (γ : Path a (-a)) (z : ℝ × ℝ) :
    pathCone γ (-z) = -pathCone γ z := by
  rcases lt_trichotomy z.2 0 with h | h | h
  · simp [pathCone, h.le, not_le.mpr h]
  · simpa [pathCone, h] using halfCone_axis γ (-z) (by simp [h])
  · simp [pathCone, h.le, not_le.mpr h]

private lemma pathCone_direction {A : Set Sphere} {a : Sphere} (γ : Path a (-a))
    (hγ : ∀ t, γ t ∈ A) (z : ℝ × ℝ) :
    ∃ v : Sphere, (v ∈ A ∨ -v ∈ A) ∧ pathCone γ z = ‖z‖ • (v : E) := by
  have hext (t : ℝ) : γ.extend t ∈ A :=
    (range_subset_iff.mpr hγ) (γ.extend_range ▸ mem_range_self t)
  by_cases hz : 0 ≤ z.2
  · exact ⟨_, Or.inl (hext ((1 + z.1 / ‖z‖) / 2)), by simp only [pathCone, if_pos hz, halfCone]⟩
  · refine ⟨-(γ.extend ((1 + (-z).1 / ‖-z‖) / 2)), Or.inr (by simpa using hext _), ?_⟩
    simp [pathCone, hz, halfCone]

/-- The difference of the two odd cones has a zero on the boundary of the four-cube.
At that zero both radii are positive, so the corresponding sphere directions agree. -/
private lemma antipodal_paths_intersect {A B : Set Sphere} {a b : Sphere}
    (γ : Path a (-a)) (δ : Path b (-b)) (hγ : ∀ t, γ t ∈ A) (hδ : ∀ t, δ t ∈ B) :
    ∃ v : Sphere, (v ∈ A ∨ -v ∈ A) ∧ (v ∈ B ∨ -v ∈ B) := by
  let u (x : Fin 4 → ℝ) := (x 0, x 1)
  let w (x : Fin 4 → ℝ) := (x 2, x 3)
  let F (x : Fin 4 → ℝ) : E := pathCone γ (u x) - pathCone δ (w x)
  have hF : Continuous F := ((continuous_pathCone γ).comp (by dsimp [u]; fun_prop)).sub
    ((continuous_pathCone δ).comp (by dsimp [w]; fun_prop))
  obtain ⟨x, hx, hz⟩ := borsuk_ulam 3 (fun x => (F x).ofLp)
    (((PiLp.continuous_ofLp 2 _).comp hF).continuousOn) (fun x _ => by
      change (pathCone γ (-(u x)) - pathCone δ (-(w x))).ofLp = _
      simp only [pathCone_neg, neg_sub_neg, F, neg_sub, WithLp.ofLp_sub])
  have hz' : F x = 0 := WithLp.ofLp_injective 2 hz
  obtain ⟨v, hv, hvr⟩ := pathCone_direction γ hγ (u x)
  obtain ⟨v', hv', hv'r⟩ := pathCone_direction δ hδ (w x)
  have eqv := sub_eq_zero.mp hz'
  rw [hvr, hv'r] at eqv
  have he : ‖u x‖ = ‖w x‖ := by
    simpa [norm_smul, norm_eq_of_mem_sphere] using congrArg norm eqv
  have hn : ‖u x‖ ≠ 0 := by
    intro h
    have hu := norm_eq_zero.mp h
    have hw := norm_eq_zero.mp (he ▸ h)
    obtain ⟨i, hi⟩ := hx.2
    have h0 := congrArg Prod.fst hu
    have h1 := congrArg Prod.snd hu
    have h2 := congrArg Prod.fst hw
    have h3 := congrArg Prod.snd hw
    change x 0 = 0 at h0
    change x 1 = 0 at h1
    change x 2 = 0 at h2
    change x 3 = 0 at h3
    fin_cases i <;> simp_all
  rw [← he] at eqv
  have hvv : v = v' := Subtype.ext (smul_right_injective _ hn eqv)
  exact ⟨v, hv, hvv ▸ hv'⟩

private lemma exists_antipode_off_curve {c : Circle → Sphere} (hc : Topology.IsEmbedding c)
    {D : Set Sphere} (hD : IsOpen D) (hne : D.Nonempty) : ∃ x ∈ D, -x ∉ range c := by
  by_contra! hall
  have hneg : Continuous (fun x : Sphere => -x) :=
    continuous_subtype_val.neg.subtype_mk _
  obtain ⟨p, hp⟩ := hne
  apply jordan_no_open_patch hc (hD.preimage hneg) ⟨-p, by simpa using hp⟩
  intro y hy
  simpa using hall (-y) hy

end
end OMA.P_mo_253876

open Set OMA.S_mo_253876 OMA.P_mo_253876

theorem OMA.solution : type_of% @OMA.S_mo_253876.main := by
  intro c hc p hp q hq
  let A := connectedComponentIn (range c)ᶜ p
  let B := connectedComponentIn (range c)ᶜ q
  change A ≠ B → A ∪ B = (range c)ᶜ → ∃ a ∈ A, -a ∈ B
  intro hne hunion
  letI : LocallyPathConnectedSpace Sphere :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) Sphere
  have ho := (isCompact_range hc.continuous).isClosed.isOpen_compl
  have hA : IsOpen A := ho.connectedComponentIn
  have hB : IsOpen B := ho.connectedComponentIn
  have hAc : IsPathConnected A := hA.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hp)
  have hBc : IsPathConnected B := hB.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hq)
  have disj : ∀ {v}, v ∈ A → v ∈ B → False := fun ha hb =>
    hne ((connectedComponentIn_eq ha).trans (connectedComponentIn_eq hb).symm)
  by_contra! hno
  obtain ⟨a, ha, hna⟩ := exists_antipode_off_curve hc hA hAc.nonempty
  obtain ⟨b, hb, hnb⟩ := exists_antipode_off_curve hc hB hBc.nonempty
  have sides {x : Sphere} (hx : x ∉ range c) : x ∈ A ∨ x ∈ B :=
    show x ∈ A ∪ B from hunion.symm ▸ hx
  have na := (sides hna).resolve_right (hno a ha)
  have nb := (sides hnb).resolve_left (fun h => hno (-b) h (by simpa using hb))
  obtain ⟨γ, hγ⟩ := hAc.joinedIn a ha (-a) na
  obtain ⟨δ, hδ⟩ := hBc.joinedIn b hb (-b) nb
  obtain ⟨v, hv | hv, hw | hw⟩ := antipodal_paths_intersect γ δ hγ hδ
  · exact disj hv hw
  · exact hno v hv hw
  · exact hno (-v) hv (by simpa using hw)
  · exact disj hv hw
