import OMAStatements.S_mo_202352
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_202352.main := by
  have rank_mono : ∀ (s : Finset ℕ) {a b : ℕ}, a ≤ b →
      OMA.S_mo_202352.lineRank s a ≤ OMA.S_mo_202352.lineRank s b := by
    intro s a b hab
    unfold OMA.S_mo_202352.lineRank
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans_le hab⟩
  have rank_lt : ∀ (s : Finset ℕ) {a b : ℕ}, a ∈ s → a < b →
      OMA.S_mo_202352.lineRank s a < OMA.S_mo_202352.lineRank s b := by
    intro s a b ha hab
    unfold OMA.S_mo_202352.lineRank
    apply Finset.card_lt_card
    rw [Finset.ssubset_def]
    constructor
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hab⟩
    · intro hrev
      have hmem : a ∈ s.filter (fun j => j < a) := by
        apply hrev
        simp only [Finset.mem_filter]
        exact ⟨ha, hab⟩
      simp only [Finset.mem_filter, lt_self_iff_false, and_false] at hmem
  have rank_inj : ∀ (s : Finset ℕ) {a b : ℕ}, a ∈ s → b ∈ s →
      OMA.S_mo_202352.lineRank s a = OMA.S_mo_202352.lineRank s b → a = b := by
    intro s a b ha hb hrank
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact (ne_of_lt (rank_lt s ha hab)) hrank
    · exact (ne_of_lt (rank_lt s hb hba)) hrank.symm
  have rank_image : ∀ {n : ℕ} (f : Fin n → ℕ), StrictMono f → ∀ i : Fin n,
      OMA.S_mo_202352.lineRank (Finset.univ.image f) (f i) = i.val := by
    intro n f hf i
    have hfilter :
        (Finset.univ.image f).filter (fun x => x < f i) =
          (Finset.univ.filter (fun j : Fin n => j < i)).image f := by
      ext x
      constructor
      · intro hx
        have hx' := Finset.mem_filter.mp hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'.1
        refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hf.lt_iff_lt).mp hx'.2⟩
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have hai : a < i := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, hf hai⟩
    have hval :
        (Finset.univ.filter (fun j : Fin n => j < i)).image Fin.val =
          Finset.range i.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
      · intro hx
        have hxi : x < i.val := Finset.mem_range.mp hx
        have hxn : x < n := hxi.trans i.isLt
        let a : Fin n := ⟨x, hxn⟩
        refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
    unfold OMA.S_mo_202352.lineRank
    rw [hfilter]
    calc
      ((Finset.univ.filter (fun j : Fin n => j < i)).image f).card =
          (Finset.univ.filter (fun j : Fin n => j < i)).card :=
        Finset.card_image_of_injective _ hf.injective
      _ = ((Finset.univ.filter (fun j : Fin n => j < i)).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ = (Finset.range i.val).card := congrArg Finset.card hval
      _ = i.val := Finset.card_range i.val
  have fin_lower : ∀ {n : ℕ} (f : Fin n → ℕ), StrictMono f →
      ∀ i : Fin n, i.val ≤ f i := by
    intro n f hf i
    have aux : ∀ m : ℕ, ∀ hm : m < n, m ≤ f ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hm' : m < n := (Nat.lt_succ_self m).trans hm
        have hprev : (⟨m, hm'⟩ : Fin n) < ⟨m.succ, hm⟩ :=
          Nat.lt_succ_self m
        have hlt : f (⟨m, hm'⟩ : Fin n) < f ⟨m.succ, hm⟩ := hf hprev
        exact Nat.succ_le_of_lt ((ih hm').trans_lt hlt)
    exact aux i.val i.isLt
  intro D k l P hP
  constructor
  · constructor
    · rintro ⟨S, hSD, hcompress⟩
      have row_spec : ∀ i : Fin k, ∃ a : ℕ,
          a ∈ S.image Prod.fst ∧
            OMA.S_mo_202352.lineRank (S.image Prod.fst) a = i.val := by
        intro i
        obtain ⟨j, hij⟩ := hP.1 i
        have hcell : (i.val, j.val) ∈ OMA.S_mo_202352.toCells P := by
          exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
        have hcell' : (i.val, j.val) ∈ OMA.S_mo_202352.compress S := by
          rw [hcompress]
          exact hcell
        unfold OMA.S_mo_202352.compress at hcell'
        obtain ⟨p, hpS, hp⟩ := Finset.mem_image.mp hcell'
        refine ⟨p.1, Finset.mem_image.mpr ⟨p, hpS, rfl⟩, ?_⟩
        exact congrArg Prod.fst hp
      have col_spec : ∀ j : Fin l, ∃ a : ℕ,
          a ∈ S.image Prod.snd ∧
            OMA.S_mo_202352.lineRank (S.image Prod.snd) a = j.val := by
        intro j
        obtain ⟨i, hij⟩ := hP.2 j
        have hcell : (i.val, j.val) ∈ OMA.S_mo_202352.toCells P := by
          exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
        have hcell' : (i.val, j.val) ∈ OMA.S_mo_202352.compress S := by
          rw [hcompress]
          exact hcell
        unfold OMA.S_mo_202352.compress at hcell'
        obtain ⟨p, hpS, hp⟩ := Finset.mem_image.mp hcell'
        refine ⟨p.2, Finset.mem_image.mpr ⟨p, hpS, rfl⟩, ?_⟩
        exact congrArg Prod.snd hp
      let r : Fin k → ℕ := fun i => Classical.choose (row_spec i)
      let c : Fin l → ℕ := fun j => Classical.choose (col_spec j)
      have r_spec (i : Fin k) :
          r i ∈ S.image Prod.fst ∧
            OMA.S_mo_202352.lineRank (S.image Prod.fst) (r i) = i.val := by
        simpa only [r] using Classical.choose_spec (row_spec i)
      have c_spec (j : Fin l) :
          c j ∈ S.image Prod.snd ∧
            OMA.S_mo_202352.lineRank (S.image Prod.snd) (c j) = j.val := by
        simpa only [c] using Classical.choose_spec (col_spec j)
      have hr : StrictMono r := by
        intro a b hab
        have hranks :
            OMA.S_mo_202352.lineRank (S.image Prod.fst) (r a) <
              OMA.S_mo_202352.lineRank (S.image Prod.fst) (r b) := by
          rw [(r_spec a).2, (r_spec b).2]
          exact hab
        by_contra hnot
        have hba : r b ≤ r a := Nat.le_of_not_gt hnot
        exact (not_lt_of_ge (rank_mono (S.image Prod.fst) hba)) hranks
      have hc : StrictMono c := by
        intro a b hab
        have hranks :
            OMA.S_mo_202352.lineRank (S.image Prod.snd) (c a) <
              OMA.S_mo_202352.lineRank (S.image Prod.snd) (c b) := by
          rw [(c_spec a).2, (c_spec b).2]
          exact hab
        by_contra hnot
        have hba : c b ≤ c a := Nat.le_of_not_gt hnot
        exact (not_lt_of_ge (rank_mono (S.image Prod.snd) hba)) hranks
      refine ⟨r, c, hr, hc, ?_⟩
      intro i j hij
      have hcell : (i.val, j.val) ∈ OMA.S_mo_202352.toCells P := by
        exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
      have hcell' : (i.val, j.val) ∈ OMA.S_mo_202352.compress S := by
        rw [hcompress]
        exact hcell
      unfold OMA.S_mo_202352.compress at hcell'
      obtain ⟨p, hpS, hp⟩ := Finset.mem_image.mp hcell'
      have hp_rank_1 :
          OMA.S_mo_202352.lineRank (S.image Prod.fst) p.1 = i.val :=
        congrArg Prod.fst hp
      have hp_rank_2 :
          OMA.S_mo_202352.lineRank (S.image Prod.snd) p.2 = j.val :=
        congrArg Prod.snd hp
      have hp_mem_1 : p.1 ∈ S.image Prod.fst :=
        Finset.mem_image.mpr ⟨p, hpS, rfl⟩
      have hp_mem_2 : p.2 ∈ S.image Prod.snd :=
        Finset.mem_image.mpr ⟨p, hpS, rfl⟩
      have hri : r i = p.1 := by
        apply rank_inj (S.image Prod.fst) (r_spec i).1 hp_mem_1
        exact (r_spec i).2.trans hp_rank_1.symm
      have hcj : c j = p.2 := by
        apply rank_inj (S.image Prod.snd) (c_spec j).1 hp_mem_2
        exact (c_spec j).2.trans hp_rank_2.symm
      rw [hri, hcj]
      exact hSD hpS
    · rintro ⟨r, c, hr, hc, hcell⟩
      let S : Finset (ℕ × ℕ) := P.image fun p => (r p.1, c p.2)
      have hS_sub : S ⊆ D := by
        intro q hq
        change q ∈ P.image (fun p => (r p.1, c p.2)) at hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact hcell p.1 p.2 hp
      have hrows : S.image Prod.fst = Finset.univ.image r := by
        ext x
        constructor
        · intro hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          change p ∈ P.image (fun q => (r q.1, c q.2)) at hp
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, rfl⟩
        · intro hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, hij⟩ := hP.1 i
          apply Finset.mem_image.mpr
          refine ⟨(r i, c j), ?_, rfl⟩
          change (r i, c j) ∈ P.image (fun q => (r q.1, c q.2))
          exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
      have hcols : S.image Prod.snd = Finset.univ.image c := by
        ext x
        constructor
        · intro hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          change p ∈ P.image (fun q => (r q.1, c q.2)) at hp
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, rfl⟩
        · intro hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨i, hij⟩ := hP.2 j
          apply Finset.mem_image.mpr
          refine ⟨(r i, c j), ?_, rfl⟩
          change (r i, c j) ∈ P.image (fun q => (r q.1, c q.2))
          exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
      have hrank (i : Fin k) :
          OMA.S_mo_202352.lineRank (S.image Prod.fst) (r i) = i.val := by
        rw [hrows]
        exact rank_image r hr i
      have hcrank (j : Fin l) :
          OMA.S_mo_202352.lineRank (S.image Prod.snd) (c j) = j.val := by
        rw [hcols]
        exact rank_image c hc j
      refine ⟨S, hS_sub, ?_⟩
      calc
        OMA.S_mo_202352.compress S =
            P.image (fun p =>
              (OMA.S_mo_202352.lineRank (S.image Prod.fst) (r p.1),
                OMA.S_mo_202352.lineRank (S.image Prod.snd) (c p.2))) := by
          simp only [OMA.S_mo_202352.compress, S, Finset.image_image,
            Function.comp_def]
        _ = OMA.S_mo_202352.toCells P := by
          simp only [hrank, hcrank, OMA.S_mo_202352.toCells]
  · intro hYoung
    constructor
    · rintro ⟨r, c, hr, hc, hcell⟩
      intro q hq
      change q ∈ P.image (fun p => (p.1.val, p.2.val)) at hq
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hq
      exact hYoung (hcell i j hij) (fin_lower r hr i) (fin_lower c hc j)
    · intro hsub
      refine ⟨(fun i : Fin k => i.val), (fun j : Fin l => j.val), ?_, ?_, ?_⟩
      · intro a b hab
        exact hab
      · intro a b hab
        exact hab
      · intro i j hij
        apply hsub
        exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
