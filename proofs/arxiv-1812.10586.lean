import OMAStatements.S_arxiv_1812_10586

open OMA.S_arxiv_1812_10586

private lemma card_lt_eq_of_pred {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (hdown : ∀ {a b : Fin n}, a ≤ b → P b → P a) :
    ∀ k ≤ n, (Finset.univ.filter P).card ≤ k ↔ ∀ i : Fin n, i.val = k → ¬ P i := by
  intro k hk
  constructor
  · intro hcard i hik hPi
    have hsub : (Finset.univ.filter fun a : Fin n => a ≤ i) ⊆ Finset.univ.filter P := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact hdown ha hPi
    have hcard_le : (Finset.univ.filter fun a : Fin n => a ≤ i).card ≤
        (Finset.univ.filter P).card := Finset.card_le_card hsub
    have hbij : (Finset.univ.filter fun a : Fin n => a ≤ i) = Finset.Iic i := by
      ext a; simp
    rw [hbij, Fin.card_Iic] at hcard_le
    omega
  · intro hnot
    by_cases hkn : k = n
    · subst hkn
      exact (Finset.card_filter_le _ _).trans (by simp)
    · have hklt : k < n := lt_of_le_of_ne hk hkn
      let ik : Fin n := ⟨k, hklt⟩
      have hsub : Finset.univ.filter P ⊆ Finset.Iio ik := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Finset.mem_Iio, Fin.lt_def, ik]
        by_contra hge
        have hle : ik ≤ a := by simp only [Fin.le_def, ik]; omega
        exact hnot ik rfl (hdown hle ha)
      have hcard_le := Finset.card_le_card hsub
      simpa [Fin.card_Iio, ik] using hcard_le

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10586.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n f
    let gfun : Fin (n + 1) → Fin (m + 1) := fun j =>
      ⟨(Finset.univ.filter fun i : Fin m => (f i).val < j.val).card,
        lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by simp)) (Nat.lt_succ_self m)⟩
    have hg_mono : Monotone gfun := fun j₁ j₂ hj => by
      simp only [Fin.le_def, gfun]
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_lt_of_le hi hj
    have hg0 : gfun 0 = 0 := by
      ext
      simp [gfun]
    have hg_last : gfun (Fin.last n) = Fin.last m := by
      ext
      have hfilt : (Finset.univ.filter fun i : Fin m => (f i).val < (Fin.last n).val) =
          Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, iff_true]
        exact (f i).isLt
      simp [gfun]
    let g : Regular n m := ⟨⟨gfun, hg_mono⟩, hg0, hg_last⟩
    have hdual_g : IsDual f g := by
      intro i j
      have hdown : ∀ {a b : Fin m}, a ≤ b → (f b).val < j.val → (f a).val < j.val :=
        fun hab hb => lt_of_le_of_lt (f.monotone hab) hb
      have hiff := card_lt_eq_of_pred (fun a : Fin m => (f a).val < j.val) hdown i.val
        (le_of_lt i.isLt)
      change (f i).val < j.val ↔ i.val < (gfun j).val
      have hval : (gfun j).val = (Finset.univ.filter fun a : Fin m => (f a).val < j.val).card := rfl
      rw [hval]
      conv_rhs => rw [← not_le]
      rw [hiff]
      constructor
      · intro hfi hnot
        exact hnot i rfl hfi
      · intro hnot
        by_contra hbad
        exact hnot fun a ha => (Fin.ext ha) ▸ hbad
    refine ⟨g, hdual_g, ?_⟩
    intro g' hg'
    ext j
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hi_lt : (g'.val j).val < m := lt_of_lt_of_le hlt (Nat.le_of_lt_succ (g.val j).isLt)
      let i : Fin m := ⟨(g'.val j).val, hi_lt⟩
      have h1 : i.val < (g.val j).val := hlt
      have h2 : ¬ i.val < (g'.val j).val := by simp [i]
      have hf : (f i).val < j.val := (hdual_g i j).mpr h1
      exact h2 ((hg' i j).mp hf)
    · have hi_lt : (g.val j).val < m := lt_of_lt_of_le hlt (Nat.le_of_lt_succ (g'.val j).isLt)
      let i : Fin m := ⟨(g.val j).val, hi_lt⟩
      have h1 : i.val < (g'.val j).val := hlt
      have h2 : ¬ i.val < (g.val j).val := by simp [i]
      have hf : (f i).val < j.val := (hg' i j).mpr h1
      exact h2 ((hdual_g i j).mp hf)
  · intro m n g
    let T (i : Fin m) : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun j : Fin (n + 1) => (g.val j).val ≤ i.val
    have hT_pos : ∀ i : Fin m, 0 < (T i).card := fun i => by
      refine Finset.card_pos.mpr ⟨0, ?_⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, g.property.1]
      exact Nat.zero_le _
    have hT_le : ∀ i : Fin m, (T i).card ≤ n := fun i => by
      have hsub : T i ⊆ Finset.univ.erase (Fin.last n) := by
        intro j hj
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, ne_eq] at hj ⊢
        refine ⟨?_, trivial⟩
        intro hlast
        rw [hlast, g.property.2, Fin.val_last] at hj
        exact Nat.not_lt.mpr hj i.isLt
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hcard
      omega
    let ffun : Fin m → Fin n := fun i =>
      ⟨(T i).card - 1, by have := hT_le i; have := hT_pos i; omega⟩
    have hf_mono : Monotone ffun := fun i₁ i₂ hi => by
      simp only [Fin.le_def, ffun]
      have hsub : T i₁ ⊆ T i₂ := fun j hj => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact le_trans hj hi
      have := Finset.card_le_card hsub
      omega
    let f : Singular m n := ⟨ffun, hf_mono⟩
    have hdual : IsDual f g := fun i j => by
      have hdown : ∀ {a b : Fin (n + 1)}, a ≤ b → (g.val b).val ≤ i.val → (g.val a).val ≤ i.val :=
        fun hab hb => le_trans (g.val.monotone hab) hb
      have hiff := card_lt_eq_of_pred (fun a : Fin (n + 1) => (g.val a).val ≤ i.val) hdown
        j.val (le_of_lt j.isLt)
      change (T i).card - 1 < j.val ↔ i.val < (g.val j).val
      have hp := hT_pos i
      rw [show ((T i).card - 1 < j.val) ↔ (T i).card ≤ j.val by omega]
      change (Finset.univ.filter fun a : Fin (n + 1) => (g.val a).val ≤ i.val).card ≤ j.val ↔
        i.val < (g.val j).val
      rw [hiff]
      constructor
      · intro hnot
        have : ¬ (g.val j).val ≤ i.val := hnot j rfl
        omega
      · intro hlt a ha hbad
        have : a = j := Fin.ext ha
        subst this
        omega
    refine ⟨f, hdual, ?_⟩
    intro f' hf'
    ext i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · let j : Fin (n + 1) := ⟨(f' i).val + 1, Nat.succ_lt_succ (f' i).isLt⟩
      have h1 : (f' i).val < j.val := by simp [j]
      have h2 : ¬ (f i).val < j.val := by simp [j]; omega
      exact h2 ((hdual i j).mpr ((hf' i j).mp h1))
    · let j : Fin (n + 1) := ⟨(f i).val + 1, Nat.succ_lt_succ (f i).isLt⟩
      have h1 : (f i).val < j.val := by simp [j]
      have h2 : ¬ (f' i).val < j.val := by simp [j]; omega
      exact h2 ((hf' i j).mpr ((hdual i j).mp h1))
  · intro m i j
    rfl
  · intro m n k f g f' g' hfg hfg' i r
    change (f' (f i)).val < r.val ↔ i.val < (g.val (g'.val r)).val
    exact (hfg' (f i) r).trans (hfg i (g'.val r))
