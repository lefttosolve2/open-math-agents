import OMAStatements.S_mo_254598

namespace OMA.P_mo_254598
open OMA.S_mo_254598

private theorem degPt_natural {S : SSet} (v₀ : S.obj 0) {k m : Nat} (f : SimplexMap k m) :
    S.map f (degPt S v₀ m) = degPt S v₀ k := by
  unfold degPt
  rw [← S.map_comp]
  rfl

private theorem fin_pigeonhole_miss :
    ∀ (k N : Nat), k < N → ∀ (g : Fin k → Fin N), ∃ j : Fin N, ∀ i : Fin k, g i ≠ j := by
  intro k
  induction k with
  | zero => intro N hN _; exact ⟨⟨0, hN⟩, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro N hkN g
    cases N with
    | zero => exact False.elim (Nat.not_lt_zero _ hkN)
    | succ N =>
      by_cases hlast : ∃ i₀ : Fin (k + 1), g i₀ = ⟨N, Nat.lt_succ_self N⟩
      · let ⟨i₀, hi₀⟩ := hlast
        let g' : Fin k → Fin N := fun i =>
          let j : Fin (k + 1) :=
            if i.val < i₀.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩
            else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          if hlt : (g j).val < N then ⟨(g j).val, hlt⟩
          else ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_of_lt_succ hkN)⟩
        let ⟨j₀, hj₀⟩ := ih N (Nat.lt_of_succ_lt_succ hkN) g'
        refine ⟨⟨j₀.val, Nat.lt_trans j₀.isLt (Nat.lt_succ_self N)⟩, fun i heq => ?_⟩
        have hlt_gi : (g i).val < N := by rw [heq]; exact j₀.isLt
        by_cases hi : i.val = i₀.val
        · have heqi : i = i₀ := Fin.ext hi
          rw [heqi, hi₀] at heq
          exact Nat.ne_of_lt j₀.isLt (congrArg Fin.val heq).symm
        · cases Nat.lt_or_gt_of_ne hi with
          | inl hlt =>
            let i' : Fin k := ⟨i.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₀.isLt)⟩
            apply hj₀ i'
            apply Fin.ext
            have hg' : g' i' = ⟨(g i).val, hlt_gi⟩ := by
              change (if h : _ then _ else _) = _
              have h1 : i'.val < i₀.val := hlt
              simp only [h1, ite_true]
              exact dif_pos hlt_gi
            rw [hg']; dsimp only; exact congrArg Fin.val heq
          | inr hgt =>
            have hpos : 0 < i.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
            let i' : Fin k := ⟨i.val - 1, by omega⟩
            apply hj₀ i'
            apply Fin.ext
            have hnot : ¬ (i'.val < i₀.val) := Nat.not_lt.mpr (Nat.le_sub_of_add_le hgt)
            have hi_eq : (⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ : Fin (k + 1)) = i :=
              Fin.ext (Nat.sub_add_cancel hpos)
            have hg' : g' i' = ⟨(g i).val, hlt_gi⟩ := by
              change (if h : _ then _ else _) = _
              simp only [hnot, ite_false, hi_eq]
              exact dif_pos hlt_gi
            rw [hg']; dsimp only; exact congrArg Fin.val heq
      · exact ⟨⟨N, Nat.lt_succ_self N⟩, fun i heq => hlast ⟨i, heq⟩⟩

private theorem simplexMap_ext {m n : Nat} {f g : SimplexMap m n} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f; cases g; congr; funext i; exact h i

private def factorThroughFace {k m : Nat} (f : SimplexMap k (m + 1)) (j : Fin (m + 2))
    (hmiss : ∀ i : Fin (k + 1), f.toFun i ≠ j) : SimplexMap k m where
  toFun := fun i =>
    if hlt : (f.toFun i).val < j.val then
      ⟨(f.toFun i).val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)⟩
    else
      have hgt : j.val < (f.toFun i).val :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun heq => hmiss i (Fin.ext heq.symm))
      ⟨(f.toFun i).val - 1, by omega⟩
  mono := fun i₁ i₂ hi => by
    have hm := f.mono i₁ i₂ hi
    by_cases h1 : (f.toFun i₁).val < j.val <;> by_cases h2 : (f.toFun i₂).val < j.val
    · simp [h1, h2]; exact hm
    · simp [h1, h2]
      have hgt2 : j.val < (f.toFun i₂).val :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun heq => hmiss i₂ (Fin.ext heq.symm))
      omega
    · exfalso; exact h1 (Nat.lt_of_le_of_lt hm h2)
    · simp [h1, h2]; omega

private theorem comp_factorThroughFace {k m : Nat} (f : SimplexMap k (m + 1)) (j : Fin (m + 2))
    (hmiss : ∀ i : Fin (k + 1), f.toFun i ≠ j) :
    SimplexMap.comp (faceSimplexMap m j) (factorThroughFace f j hmiss) = f := by
  cases f with | mk fn hfn =>
  apply simplexMap_ext; intro i
  apply Fin.ext
  by_cases h1 : (fn i).val < j.val
  · simp [SimplexMap.comp, faceSimplexMap, factorThroughFace, h1]
  · have hgt : j.val < (fn i).val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun heq => hmiss i (Fin.ext heq.symm))
    have hnot : ¬ ((fn i).val - 1 < j.val) := Nat.not_lt.mpr (Nat.le_sub_of_add_le hgt)
    simp only [SimplexMap.comp, faceSimplexMap, factorThroughFace, dif_neg h1, if_neg hnot]
    exact Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt)

private theorem eilenberg_nReduced (S : SSet) (n : Nat) (v₀ : S.obj 0) :
    IsNReduced (eilenbergSub S n v₀) n (eilenbergPt S n v₀) := by
  intro k hk σ
  apply Subtype.ext
  have h := σ.2 k hk (SimplexMap.id k)
  rw [S.map_id] at h
  exact h

private theorem eilenberg_isKan (S : SSet) (n : Nat) (v₀ : S.obj 0) (hKan : IsKanComplex S) :
    IsKanComplex (eilenbergSub S n v₀) := by
  intro m i₀ H
  by_cases hmn : m ≤ n
  ·
    refine ⟨degPt (eilenbergSub S n v₀) (eilenbergPt S n v₀) (m + 1), fun j hj => ?_⟩
    rw [degPt_natural (eilenbergPt S n v₀) (faceSimplexMap m j)]
    exact (eilenberg_nReduced S n v₀ m hmn (H.faces j hj)).symm
  · have hnm : n < m := Nat.lt_of_not_le hmn
    let H' : Horn S m i₀ :=
      ⟨fun j hj => (H.faces j hj).1,
       fun k i j hi hj g h hcomp => congrArg Subtype.val (H.compat k i j hi hj g h hcomp)⟩
    let ⟨σ, hσ⟩ := hKan m i₀ H'
    have hmem : ∀ (k : Nat), k ≤ n → ∀ f : SimplexMap k (m + 1), S.map f σ = degPt S v₀ k := by
      intro k hk f
      have hkm : k + 2 < m + 2 := Nat.add_lt_add_right (Nat.lt_of_le_of_lt hk hnm) 2
      let gFin : Fin (k + 2) → Fin (m + 2) := fun x =>
        if hx : x.val = 0 then i₀ else f.toFun ⟨x.val - 1, by omega⟩
      let ⟨j, hj⟩ := fin_pigeonhole_miss (k + 2) (m + 2) hkm gFin
      have hjne : j ≠ i₀ := fun heq => hj ⟨0, Nat.zero_lt_succ _⟩ (by simp [gFin, heq])
      have hmiss : ∀ i : Fin (k + 1), f.toFun i ≠ j := fun i heq =>
        hj ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (by
          change (if h : _ then _ else _) = j
          simp only [dif_neg (show ¬ ((⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (k + 2)).val = 0) by simp)]
          exact heq)
      let g := factorThroughFace f j hmiss
      rw [← comp_factorThroughFace f j hmiss, S.map_comp, hσ j hjne]
      exact (H.faces j hjne).2 k hk g
    exact ⟨⟨σ, hmem⟩, fun j hj => Subtype.ext (hσ j hj)⟩

private def degen0 (m : Nat) : SimplexMap (m + 1) m where
  toFun := fun i =>
    if h : i.val = 0 then ⟨0, Nat.zero_lt_succ m⟩
    else ⟨i.val - 1, by omega⟩
  mono := fun i₁ i₂ hi => by
    by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
    · simp [h1, h2]
    · simp [h1, h2]
    · exfalso; exact h1 (Nat.eq_zero_of_le_zero (h2 ▸ hi))
    · simp [h1, h2]; omega

private theorem degen0_face0 (m : Nat) :
    SimplexMap.comp (degen0 m) (faceSimplexMap m ⟨0, Nat.zero_lt_succ _⟩) = SimplexMap.id m := by
  apply simplexMap_ext; intro i; apply Fin.ext
  simp [SimplexMap.comp, SimplexMap.id, degen0, faceSimplexMap]

private theorem degen0_face1 (m : Nat) :
    SimplexMap.comp (degen0 m) (faceSimplexMap m ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩) = SimplexMap.id m := by
  apply simplexMap_ext; intro i; apply Fin.ext
  dsimp only [SimplexMap.comp, SimplexMap.id, degen0, faceSimplexMap]
  by_cases h0 : i.val = 0
  · have h1 : i.val < 1 := by omega
    simp only [if_pos h1, dif_pos h0, Fin.val_mk]; exact h0.symm
  · have h1 : ¬ (i.val < 1) := by omega
    have h2 : ¬ ((⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 2)).val = 0) := by simp
    simp only [if_neg h1, dif_neg h2, Fin.val_mk]; omega

private theorem degen0_face_ge2 (k : Nat) (j : Fin (k + 3)) (hj2 : 2 ≤ j.val) :
    SimplexMap.comp (degen0 (k + 1)) (faceSimplexMap (k + 1) j) =
      SimplexMap.comp (faceSimplexMap k ⟨j.val - 1, by omega⟩) (degen0 k) := by
  apply simplexMap_ext; intro i; apply Fin.ext
  dsimp only [SimplexMap.comp, degen0, faceSimplexMap]
  by_cases h0 : i.val = 0
  · have h1 : i.val < j.val := by omega
    have h2 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).val < j.val - 1 := by simp; omega
    simp only [if_pos h1, dif_pos h0, if_pos h2, Fin.val_mk]
  · by_cases hlt : i.val < j.val
    · have hlt' : i.val - 1 < j.val - 1 := by omega
      have hi1 : ¬ ((⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ : Fin (k + 3)).val = 0) := by simp [h0]
      simp only [if_pos hlt, dif_neg hi1, if_pos hlt', Fin.val_mk]
    · have hnot' : ¬ (i.val - 1 < j.val - 1) := by omega
      have hi1 : ¬ ((⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (k + 3)).val = 0) := by simp
      simp only [if_neg hlt, dif_neg hi1, dif_neg h0, if_neg hnot', Fin.val_mk]; omega

private theorem eilenberg_whe (S : SSet) (n : Nat) (v₀ : S.obj 0)
    (hConn : IsNConnected S n v₀) :
    (∀ (m : Nat) (B : Boundary (eilenbergSub S n v₀) m),
      (∃ σ : S.obj (m + 1), ∀ j : Fin (m + 2),
        S.map (faceSimplexMap m j) σ = (B.faces j).1) →
      ∃ σ' : (eilenbergSub S n v₀).obj (m + 1), ∀ j : Fin (m + 2),
        (eilenbergSub S n v₀).map (faceSimplexMap m j) σ' = B.faces j) ∧
    (∀ (m : Nat) (σ : S.obj m),
      IsPointedSphere S v₀ m σ →
      ∃ (τ : (eilenbergSub S n v₀).obj m) (h : S.obj (m + 1)),
        S.map (faceSimplexMap m ⟨0, Nat.zero_lt_succ _⟩) h = σ ∧
        ∀ j : Fin (m + 2), j.val ≠ 0 →
          S.map (faceSimplexMap m j) h =
            (if j.val = 1 then τ.1 else degPt S v₀ m)) := by
  constructor
  · intro m B ⟨σ, hσ⟩
    cases Nat.lt_or_ge m n with
    | inl hmn =>
      refine ⟨degPt (eilenbergSub S n v₀) (eilenbergPt S n v₀) (m + 1), fun j => ?_⟩
      rw [degPt_natural (eilenbergPt S n v₀) (faceSimplexMap m j)]
      exact (eilenberg_nReduced S n v₀ m (Nat.le_of_lt hmn) (B.faces j)).symm
    | inr hnm =>
      have hmem : ∀ (k : Nat), k ≤ n → ∀ f : SimplexMap k (m + 1), S.map f σ = degPt S v₀ k := by
        intro k hk f
        have hkm : k + 1 < m + 2 := Nat.add_lt_add_right (Nat.lt_succ_of_le (Nat.le_trans hk hnm)) 1
        let ⟨j, hj⟩ := fin_pigeonhole_miss (k + 1) (m + 2) hkm f.toFun
        rw [← comp_factorThroughFace f j hj, S.map_comp, hσ j]
        exact (B.faces j).2 k hk (factorThroughFace f j hj)
      exact ⟨⟨σ, hmem⟩, fun j => Subtype.ext (hσ j)⟩
  · intro m σ hSph
    by_cases hmn : m ≤ n
    ·
      let ⟨h, hh0, hhj⟩ := hConn m hmn σ hSph
      refine ⟨degPt (eilenbergSub S n v₀) (eilenbergPt S n v₀) m, h, hh0, fun j hj => ?_⟩
      rw [hhj j hj]
      by_cases hj1 : j.val = 1
      · simp [hj1]; rfl
      · simp [hj1]
    · have hnm : n < m := Nat.lt_of_not_le hmn
      cases m with
      | zero => exact False.elim (Nat.not_lt_zero n hnm)
      | succ m' =>
        have hm' : n ≤ m' := Nat.le_of_lt_succ hnm
        have hmem : ∀ (k : Nat), k ≤ n → ∀ f : SimplexMap k (m' + 1), S.map f σ = degPt S v₀ k := by
          intro k hk f
          have hkm : k + 1 < m' + 2 := Nat.add_lt_add_right (Nat.lt_succ_of_le (Nat.le_trans hk hm')) 1
          let ⟨j, hj⟩ := fin_pigeonhole_miss (k + 1) (m' + 2) hkm f.toFun
          rw [← comp_factorThroughFace f j hj, S.map_comp, hSph j]
          exact degPt_natural v₀ (factorThroughFace f j hj)
        refine ⟨⟨σ, hmem⟩, S.map (degen0 (m' + 1)) σ, ?_, fun j hj0 => ?_⟩
        · rw [← S.map_comp, degen0_face0, S.map_id]
        · by_cases hj1 : j.val = 1
          · have heqj : j = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ := Fin.ext hj1
            rw [heqj, ← S.map_comp, degen0_face1, S.map_id]; simp
          · have hj2 : 2 ≤ j.val :=
              Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hj0) (fun h => hj1 h.symm)
            simp only [if_neg hj1]
            rw [← S.map_comp, degen0_face_ge2 m' j hj2, S.map_comp, hSph _, degPt_natural v₀]

private theorem cellSSet_nReduced (d : Nat) (A : Type) :
    ∀ k, k < d → ∀ σ : (cellSSet d A).obj k, σ = degPt (cellSSet d A) none k := by
  intro k hk σ
  cases σ with
  | none => rfl
  | some af =>
    cases af with | mk a f =>
    exfalso
    let ⟨j, hj⟩ := fin_pigeonhole_miss (k + 1) (d + 1) (Nat.add_lt_add_right hk 1) f.1.toFun
    let ⟨i, hi⟩ := f.2 j
    exact hj i hi

end OMA.P_mo_254598

theorem OMA.solution : type_of% @OMA.S_mo_254598.main := by
  open OMA.S_mo_254598 OMA.P_mo_254598 in
  refine ⟨eilenberg_nReduced, eilenberg_isKan, fun S n v₀ _ hConn => eilenberg_whe S n v₀ hConn,
    fun N _ k hk => cellSSet_nReduced 1 (Fin (N + 1) × Fin (N + 1)) k (Nat.lt_succ_of_le hk),
    fun k hk => cellSSet_nReduced 2 Bool k (Nat.lt_succ_of_le hk)⟩
