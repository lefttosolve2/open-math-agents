import OMAStatements.S_mo_343904

/-!
# Counterexample for mo-343904

Refutes the claim via `* ⟶ BG ⟵ *` with `G = ZMod 2`
(`J = WalkingCospan`, `pt = nerve (SingleObj (Multiplicative PUnit))`,
`BG = nerve (SingleObj (Multiplicative (ZMod 2)))`).

1. For every group `G`, `nerve (SingleObj G)` is a Kan complex (`singleObj_kanComplex`).
2. Because every `(X.obj j) _⦋0⦌` is a singleton, `limit (X ⋙ SSet.π₀Functor)` is a
   subsingleton.
3. Assigning to `α : (holim X) _⦋0⦌` the difference `inv0 α ∈ ZMod 2` between its edges
   along `inl : left ⟶ one` and `inr : right ⟶ one` is invariant across 1-simplices of
   `holim X`, descending via `SSet.π₀.lift` to separate two explicit vertices `αZero, αOne`.
   Hence `holimPiZeroComparison X` is not injective.
-/

namespace OMA.P_mo_343904

open OMA.S_mo_343904
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite

private def nerveMap {C D : Type} [Category C] [Category D] (F : C ⥤ D) :
    (nerve C : SSet.{0}) ⟶ (nerve D : SSet.{0}) where
  app _ := TypeCat.ofHom fun x => x ⋙ F
  naturality _ _ _ := rfl

section KanGroup

private abbrev starHom (G : Type) [Monoid G] (x : G) :
    SingleObj.star G ⟶ (SingleObj.star G : SingleObj G) := x

private lemma single_comp_inv {G : Type} [Group G] (x : G) :
    starHom G x ≫ starHom G x⁻¹ = 𝟙 (SingleObj.star G) := by
  try exact mul_inv_cancel x
  exact inv_mul_cancel x

private lemma single_inv_comp {G : Type} [Group G] (x : G) :
    starHom G x⁻¹ ≫ starHom G x = 𝟙 (SingleObj.star G) := by
  try exact inv_mul_cancel x
  exact mul_inv_cancel x

private lemma single_inv_rev {G : Type} [Group G] (x y : G) :
    starHom G ((starHom G x ≫ starHom G y)⁻¹) = starHom G y⁻¹ ≫ starHom G x⁻¹ := by
  try exact mul_inv_rev x y
  exact mul_inv_rev y x

private def dirVal {G : Type} [Group G] {m : ℕ} (F : Fin (m + 1) ⥤ SingleObj G)
    (a b : Fin (m + 1)) : G :=
  if h : a ≤ b then F.map (homOfLE h) else (F.map (homOfLE (le_of_not_ge h)))⁻¹

private lemma dirVal_self {G : Type} [Group G] {m : ℕ} (F : Fin (m + 1) ⥤ SingleObj G)
    (a : Fin (m + 1)) : dirVal F a a = (1 : G) := by
  simp only [dirVal, le_refl, ↓reduceDIte, homOfLE_refl, F.map_id]
  rfl

private lemma dirVal_symm {G : Type} [Group G] {m : ℕ} (F : Fin (m + 1) ⥤ SingleObj G)
    (a b : Fin (m + 1)) : dirVal F b a = (dirVal F a b)⁻¹ := by
  by_cases hab : a ≤ b
  · by_cases hba : b ≤ a
    · have h : a = b := le_antisymm hab hba
      subst h
      simp [dirVal_self]
    · simp [dirVal, hab, hba]
  · have hba : b ≤ a := le_of_not_ge hab
    simp [dirVal, hab, hba]

private lemma dirVal_comp {G : Type} [Group G] {m : ℕ} (F : Fin (m + 1) ⥤ SingleObj G)
    (a b c : Fin (m + 1)) :
    starHom G (dirVal F a c) = starHom G (dirVal F a b) ≫ starHom G (dirVal F b c) := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · have hac : a ≤ c := le_trans hab hbc
      simp only [dirVal, hab, hbc, hac, ↓reduceDIte]
      change F.map (homOfLE hac) = F.map (homOfLE hab) ≫ F.map (homOfLE hbc)
      rw [← F.map_comp]
      congr 1
    · have hcb : c ≤ b := le_of_not_ge hbc
      by_cases hac : a ≤ c
      · have hcomp : F.map (homOfLE hac) ≫ F.map (homOfLE hcb) = F.map (homOfLE hab) := by
          rw [← F.map_comp]
          congr 1
        simp only [dirVal, hab, hbc, hac, ↓reduceDIte]
        calc
          starHom G (F.map (homOfLE hac))
            = starHom G (F.map (homOfLE hac)) ≫ 𝟙 (SingleObj.star G) :=
              (Category.comp_id _).symm
          _ = starHom G (F.map (homOfLE hac)) ≫
                (starHom G (F.map (homOfLE hcb)) ≫ starHom G (F.map (homOfLE hcb))⁻¹) := by
              rw [single_comp_inv]
          _ = (F.map (homOfLE hac) ≫ F.map (homOfLE hcb)) ≫ starHom G (F.map (homOfLE hcb))⁻¹ :=
              (Category.assoc _ _ _).symm
          _ = starHom G (F.map (homOfLE hab)) ≫ starHom G (F.map (homOfLE hcb))⁻¹ := by
              rw [hcomp]
      · have hca : c ≤ a := le_of_not_ge hac
        have hcomp : F.map (homOfLE hca) ≫ F.map (homOfLE hab) = F.map (homOfLE hcb) := by
          rw [← F.map_comp]
          congr 1
        simp only [dirVal, hab, hbc, hac, ↓reduceDIte]
        calc
          starHom G (F.map (homOfLE hca))⁻¹
            = 𝟙 (SingleObj.star G) ≫ starHom G (F.map (homOfLE hca))⁻¹ :=
              (Category.id_comp _).symm
          _ = (starHom G (F.map (homOfLE hab)) ≫ starHom G (F.map (homOfLE hab))⁻¹) ≫
                starHom G (F.map (homOfLE hca))⁻¹ := by
              rw [single_comp_inv]
          _ = starHom G (F.map (homOfLE hab)) ≫
                (starHom G (F.map (homOfLE hab))⁻¹ ≫ starHom G (F.map (homOfLE hca))⁻¹) :=
              Category.assoc _ _ _
          _ = starHom G (F.map (homOfLE hab)) ≫ starHom G (F.map (homOfLE hcb))⁻¹ := by
              rw [← single_inv_rev, hcomp]
  · have hba : b ≤ a := le_of_not_ge hab
    by_cases hbc : b ≤ c
    · by_cases hac : a ≤ c
      · have hcomp : F.map (homOfLE hba) ≫ F.map (homOfLE hac) = F.map (homOfLE hbc) := by
          rw [← F.map_comp]
          congr 1
        simp only [dirVal, hab, hbc, hac, ↓reduceDIte]
        calc
          starHom G (F.map (homOfLE hac))
            = 𝟙 (SingleObj.star G) ≫ starHom G (F.map (homOfLE hac)) :=
              (Category.id_comp _).symm
          _ = (starHom G (F.map (homOfLE hba))⁻¹ ≫ starHom G (F.map (homOfLE hba))) ≫
                starHom G (F.map (homOfLE hac)) := by
              rw [single_inv_comp]
          _ = starHom G (F.map (homOfLE hba))⁻¹ ≫
                (F.map (homOfLE hba) ≫ F.map (homOfLE hac)) :=
              Category.assoc _ _ _
          _ = starHom G (F.map (homOfLE hba))⁻¹ ≫ starHom G (F.map (homOfLE hbc)) := by
              rw [hcomp]
      · have hca : c ≤ a := le_of_not_ge hac
        have hcomp : F.map (homOfLE hbc) ≫ F.map (homOfLE hca) = F.map (homOfLE hba) := by
          rw [← F.map_comp]
          congr 1
        simp only [dirVal, hab, hbc, hac, ↓reduceDIte]
        calc
          starHom G (F.map (homOfLE hca))⁻¹
            = starHom G (F.map (homOfLE hca))⁻¹ ≫ 𝟙 (SingleObj.star G) :=
              (Category.comp_id _).symm
          _ = starHom G (F.map (homOfLE hca))⁻¹ ≫
                (starHom G (F.map (homOfLE hbc))⁻¹ ≫ starHom G (F.map (homOfLE hbc))) := by
              rw [single_inv_comp]
          _ = (starHom G (F.map (homOfLE hca))⁻¹ ≫ starHom G (F.map (homOfLE hbc))⁻¹) ≫
                starHom G (F.map (homOfLE hbc)) :=
              (Category.assoc _ _ _).symm
          _ = starHom G (F.map (homOfLE hba))⁻¹ ≫ starHom G (F.map (homOfLE hbc)) := by
              rw [← single_inv_rev, hcomp]
    · have hcb : c ≤ b := le_of_not_ge hbc
      have hca : c ≤ a := le_trans hcb hba
      have hac : ¬ a ≤ c := fun h => hab (le_trans h hcb)
      simp only [dirVal, hab, hbc, hac, ↓reduceDIte]
      have hcomp : F.map (homOfLE hcb) ≫ F.map (homOfLE hba) = F.map (homOfLE hca) := by
        rw [← F.map_comp]
        congr 1
      rw [← hcomp, single_inv_rev]

private def singleObjPath {G : Type} [Group G] (m : ℕ) (f : Fin (m + 1) → G) :
    Fin (m + 1) ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {a b} _ := starHom G (f a) ≫ starHom G (f b)⁻¹
  map_id a := single_comp_inv (f a)
  map_comp {a b c} _ _ := by
    rw [Category.assoc, ← Category.assoc (starHom G (f b)⁻¹), single_inv_comp, Category.id_comp]

private def invSuccAbove {k : ℕ} (j a : Fin (k + 1)) (ha : a ≠ j) : Fin k :=
  ⟨if a.val < j.val then a.val else a.val - 1, by
    have ha_lt := a.isLt
    have hj_lt := j.isLt
    have hne : a.val ≠ j.val := Fin.val_ne_of_ne ha
    split_ifs <;> omega⟩

private lemma succAbove_invSuccAbove {k : ℕ} {j a : Fin (k + 1)} (ha : a ≠ j) :
    j.succAbove (invSuccAbove j a ha) = a := by
  ext
  by_cases hlt : a.val < j.val
  · have hlt' : (invSuccAbove j a ha).castSucc < j := by
      simp [Fin.lt_def, invSuccAbove, hlt]
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
    simp [invSuccAbove, hlt]
  · have hjlt : j.val < a.val := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne ha).symm
    have hge : j ≤ (invSuccAbove j a ha).castSucc := by
      simp [Fin.le_def, invSuccAbove, hlt]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hge]
    simp [invSuccAbove, hlt]
    omega

private lemma invSuccAbove_mono {k : ℕ} {j a b : Fin (k + 1)}
    (ha : a ≠ j) (hb : b ≠ j) (hab : a ≤ b) :
    invSuccAbove j a ha ≤ invSuccAbove j b hb := by
  have ha' := succAbove_invSuccAbove ha
  have hb' := succAbove_invSuccAbove hb
  by_contra hnot
  have hlt : invSuccAbove j b hb < invSuccAbove j a ha := not_le.mp hnot
  have hlt2 := j.strictMono_succAbove hlt
  rw [ha', hb'] at hlt2
  exact absurd hab (not_le.mpr hlt2)

private def avoidPair {n : ℕ} (i a : Fin (n + 3)) :
    {j : Fin (n + 3) // j ≠ i ∧ j ≠ a} :=
  if h0 : (0 : ℕ) ≠ i.val ∧ (0 : ℕ) ≠ a.val then
    ⟨⟨0, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; exact h0⟩
  else if h1 : (1 : ℕ) ≠ i.val ∧ (1 : ℕ) ≠ a.val then
    ⟨⟨1, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; exact h1⟩
  else
    ⟨⟨2, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega⟩

private lemma yonedaEquiv_δ {Z : SSet} {n : ℕ} (j : Fin (n + 2)) (φ : Δ[n + 1] ⟶ Z) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ φ) = Z.δ j (SSet.yonedaEquiv φ) := by
  have hnat := ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ j).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
  have hid : (SSet.stdSimplex.map (SimplexCategory.δ j)).app (op ⦋n⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) =
      (SSet.stdSimplex.obj ⦋n + 1⦌).map (SimplexCategory.δ j).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := by
    apply SSet.stdSimplex.objEquiv.injective
    rfl
  change φ.app (op ⦋n⦌) ((SSet.stdSimplex.map (SimplexCategory.δ j)).app (op ⦋n⦌)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) = _
  dsimp at hnat ⊢
  rw [hid]
  exact hnat

private lemma δ_nerve_map' {C : Type} [Category C] {m : ℕ}
    (x : ComposableArrows C (m + 1)) (j : Fin (m + 2))
    (a b : Fin (m + 1)) (hab : a ≤ b) :
    ((nerve C).δ j x).map' a.val b.val hab (by (try dsimp); have := b.isLt; omega) =
      x.map' (j.succAbove a).val (j.succAbove b).val (j.strictMono_succAbove.monotone hab)
        (by have := (j.succAbove b).isLt; omega) := by
  rfl

private lemma δ_nerve_map'_singleObj {G : Type} [Group G] {m : ℕ}
    (F : ComposableArrows (SingleObj G) (m + 1)) (k : Fin (m + 2))
    {u v : Fin (m + 1)} (huv : u ≤ v)
    {a b : Fin (m + 2)} (ha : k.succAbove u = a) (hb : k.succAbove v = b) (hab : a ≤ b) :
    ((nerve (SingleObj G)).δ k F).map' u.val v.val huv (by (try dsimp); have := v.isLt; omega) =
      F.map' a.val b.val hab (by have := b.isLt; omega) := by
  subst ha
  subst hb
  rfl

private lemma succAbove_pred_castPred {m : ℕ} {j₁ j₂ : Fin (m + 3)} (hlt : j₁ < j₂)
    (w : Fin (m + 1)) :
    let hne0 : j₂ ≠ ⟨0, by omega⟩ := fun h => by
      rw [Fin.ext_iff] at h
      have hltv := Fin.lt_def.mp hlt
      dsimp at h hltv
      omega
    j₁.succAbove ((j₂.pred hne0).succAbove w) =
      j₂.succAbove ((j₁.castPred (Fin.ne_last_of_lt hlt)).succAbove w) := by
  intro hne0
  ext
  have hj12 : j₁.val < j₂.val := Fin.lt_def.mp hlt
  by_cases hw1 : w.castSucc < j₁.castPred (Fin.ne_last_of_lt hlt)
  · have hw1_val : w.val < j₁.val := Fin.lt_def.mp hw1
    have hw2 : w.castSucc < j₂.pred hne0 := by
      rw [Fin.lt_def]; change w.val < j₂.val - 1; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hw2, Fin.succAbove_of_castSucc_lt _ _ hw1]
    have h1' : w.castSucc.castSucc < j₁ := by
      rw [Fin.lt_def]; change w.val < j₁.val; exact hw1_val
    have h2' : w.castSucc.castSucc < j₂ := by
      rw [Fin.lt_def]; change w.val < j₂.val; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h1', Fin.succAbove_of_castSucc_lt _ _ h2']
  · have hw1_ge : j₁.castPred (Fin.ne_last_of_lt hlt) ≤ w.castSucc := not_lt.mp hw1
    have hw1_val : j₁.val ≤ w.val := Fin.le_def.mp hw1_ge
    rw [Fin.succAbove_of_le_castSucc _ _ hw1_ge]
    by_cases hw2 : w.castSucc < j₂.pred hne0
    · have hw2_val : w.val < j₂.val - 1 := Fin.lt_def.mp hw2
      rw [Fin.succAbove_of_castSucc_lt _ _ hw2]
      have h1' : j₁ ≤ w.castSucc.castSucc := by
        rw [Fin.le_def]; change j₁.val ≤ w.val; exact hw1_val
      have h2' : w.succ.castSucc < j₂ := by
        rw [Fin.lt_def]; change w.val + 1 < j₂.val; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h1', Fin.succAbove_of_castSucc_lt _ _ h2']
      simp
    · have hw2_ge : j₂.pred hne0 ≤ w.castSucc := not_lt.mp hw2
      have hw2_val : j₂.val - 1 ≤ w.val := Fin.le_def.mp hw2_ge
      rw [Fin.succAbove_of_le_castSucc _ _ hw2_ge]
      have h1' : j₁ ≤ w.succ.castSucc := by
        rw [Fin.le_def]; change j₁.val ≤ w.val + 1; omega
      have h2' : j₂ ≤ w.succ.castSucc := by
        rw [Fin.le_def]; change j₂.val ≤ w.val + 1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h1', Fin.succAbove_of_le_castSucc _ _ h2']

private lemma compatible_dirVal_lt {G : Type} [Group G] {m : ℕ} {i : Fin (m + 3)}
    (f : ∀ j : Fin (m + 3), j ≠ i → (Δ[m + 1] ⟶ nerve (SingleObj G)))
    (hf : SSet.horn.IsCompatible f)
    {j₁ j₂ : Fin (m + 3)} (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (hlt : j₁ < j₂)
    {a b : Fin (m + 3)} (ha₁ : a ≠ j₁) (ha₂ : a ≠ j₂) (hb₁ : b ≠ j₁) (hb₂ : b ≠ j₂) :
    dirVal (SSet.yonedaEquiv (f j₁ hj₁)) (invSuccAbove j₁ a ha₁) (invSuccAbove j₁ b hb₁) =
      dirVal (SSet.yonedaEquiv (f j₂ hj₂)) (invSuccAbove j₂ a ha₂) (invSuccAbove j₂ b hb₂) := by
  have hcomp := hf j₁ j₂ hj₁ hj₂ hlt
  have hcomp' := congr_arg SSet.yonedaEquiv hcomp
  rw [yonedaEquiv_δ, yonedaEquiv_δ] at hcomp'
  have hlt_val : j₁.val < j₂.val := Fin.lt_def.mp hlt
  have hne0 : j₂ ≠ ⟨0, by omega⟩ := fun h => by
    rw [Fin.ext_iff] at h
    dsimp at h
    omega
  let jp : Fin (m + 2) := j₂.pred hne0
  let jc : Fin (m + 2) := j₁.castPred (Fin.ne_last_of_lt hlt)
  have hpred : j₁.succAbove jp = j₂ := by
    ext
    have hge : j₁ ≤ jp.castSucc := by
      change j₁.val ≤ j₂.val - 1
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hge]
    change (j₂.val - 1) + 1 = j₂.val
    omega
  have sub_lem : ∀ {x y : Fin (m + 3)} (hx₁ : x ≠ j₁) (hx₂ : x ≠ j₂)
      (hy₁ : y ≠ j₁) (hy₂ : y ≠ j₂) (hxy : x ≤ y),
      (SSet.yonedaEquiv (f j₁ hj₁)).map' (invSuccAbove j₁ x hx₁).val (invSuccAbove j₁ y hy₁).val
        (invSuccAbove_mono hx₁ hy₁ hxy) (by (try dsimp); have := (invSuccAbove j₁ y hy₁).isLt; omega) =
      (SSet.yonedaEquiv (f j₂ hj₂)).map' (invSuccAbove j₂ x hx₂).val (invSuccAbove j₂ y hy₂).val
        (invSuccAbove_mono hx₂ hy₂ hxy) (by (try dsimp); have := (invSuccAbove j₂ y hy₂).isLt; omega) := by
    intro x y hx₁ hx₂ hy₁ hy₂ hxy
    have hnx : invSuccAbove j₁ x hx₁ ≠ jp := fun h => by
      have := congr_arg j₁.succAbove h
      rw [succAbove_invSuccAbove hx₁, hpred] at this
      exact hx₂ this
    have hny : invSuccAbove j₁ y hy₁ ≠ jp := fun h => by
      have := congr_arg j₁.succAbove h
      rw [succAbove_invSuccAbove hy₁, hpred] at this
      exact hy₂ this
    let u := invSuccAbove jp (invSuccAbove j₁ x hx₁) hnx
    let v := invSuccAbove jp (invSuccAbove j₁ y hy₁) hny
    have hu : jp.succAbove u = invSuccAbove j₁ x hx₁ := succAbove_invSuccAbove hnx
    have hv : jp.succAbove v = invSuccAbove j₁ y hy₁ := succAbove_invSuccAbove hny
    have huv : u ≤ v := invSuccAbove_mono hnx hny (invSuccAbove_mono hx₁ hy₁ hxy)
    have hlhs := δ_nerve_map'_singleObj (SSet.yonedaEquiv (f j₁ hj₁)) jp huv hu hv
      (invSuccAbove_mono hx₁ hy₁ hxy)
    have hcu : jc.succAbove u = invSuccAbove j₂ x hx₂ :=
      j₂.strictMono_succAbove.injective
        ((succAbove_pred_castPred hlt u).symm.trans
          (by rw [hu, succAbove_invSuccAbove hx₁, succAbove_invSuccAbove hx₂]))
    have hcv : jc.succAbove v = invSuccAbove j₂ y hy₂ :=
      j₂.strictMono_succAbove.injective
        ((succAbove_pred_castPred hlt v).symm.trans
          (by rw [hv, succAbove_invSuccAbove hy₁, succAbove_invSuccAbove hy₂]))
    have hrhs := δ_nerve_map'_singleObj (SSet.yonedaEquiv (f j₂ hj₂)) jc huv hcu hcv
      (invSuccAbove_mono hx₂ hy₂ hxy)
    rw [← hlhs, ← hrhs]
    let d₁ : ComposableArrows (SingleObj G) m :=
      (nerve (SingleObj G)).δ jp (SSet.yonedaEquiv (f j₁ hj₁))
    let d₂ : ComposableArrows (SingleObj G) m :=
      (nerve (SingleObj G)).δ jc (SSet.yonedaEquiv (f j₂ hj₂))
    have hcomp'' : d₁ = d₂ := hcomp'
    exact congr_arg (fun z : ComposableArrows (SingleObj G) m =>
      z.map' u.val v.val huv (by have := v.isLt; omega)) hcomp''
  by_cases hab : a ≤ b
  · have h1 := invSuccAbove_mono ha₁ hb₁ hab
    have h2 := invSuccAbove_mono ha₂ hb₂ hab
    simp only [dirVal, h1, h2, ↓reduceDIte]
    exact sub_lem ha₁ ha₂ hb₁ hb₂ hab
  · have hba : b ≤ a := le_of_not_ge hab
    have h1 : ¬ invSuccAbove j₁ a ha₁ ≤ invSuccAbove j₁ b hb₁ := fun h => by
      have := j₁.strictMono_succAbove.monotone h
      rw [succAbove_invSuccAbove ha₁, succAbove_invSuccAbove hb₁] at this
      exact hab this
    have h2 : ¬ invSuccAbove j₂ a ha₂ ≤ invSuccAbove j₂ b hb₂ := fun h => by
      have := j₂.strictMono_succAbove.monotone h
      rw [succAbove_invSuccAbove ha₂, succAbove_invSuccAbove hb₂] at this
      exact hab this
    simp only [dirVal, h1, h2, ↓reduceDIte]
    congr 1
    exact sub_lem hb₁ hb₂ ha₁ ha₂ hba

private lemma compatible_dirVal {G : Type} [Group G] {m : ℕ} {i : Fin (m + 3)}
    (f : ∀ j : Fin (m + 3), j ≠ i → (Δ[m + 1] ⟶ nerve (SingleObj G)))
    (hf : SSet.horn.IsCompatible f)
    {j₁ j₂ : Fin (m + 3)} (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i)
    {a b : Fin (m + 3)} (ha₁ : a ≠ j₁) (ha₂ : a ≠ j₂) (hb₁ : b ≠ j₁) (hb₂ : b ≠ j₂) :
    dirVal (SSet.yonedaEquiv (f j₁ hj₁)) (invSuccAbove j₁ a ha₁) (invSuccAbove j₁ b hb₁) =
      dirVal (SSet.yonedaEquiv (f j₂ hj₂)) (invSuccAbove j₂ a ha₂) (invSuccAbove j₂ b hb₂) := by
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · exact compatible_dirVal_lt f hf hj₁ hj₂ hlt ha₁ ha₂ hb₁ hb₂
  · subst heq
    rfl
  · exact (compatible_dirVal_lt f hf hj₂ hj₁ hgt ha₂ ha₁ hb₂ hb₁).symm

private lemma singleObj_map_homOfLE_eq {G : Type} [Group G] {n : ℕ}
    (F : Fin n ⥤ SingleObj G) {a a' b b' : Fin n}
    (ha : a = a') (hb : b = b') (h₁ : a ≤ b) (h₂ : a' ≤ b') :
    (F.map (homOfLE h₁) : G) = F.map (homOfLE h₂) := by
  subst ha
  subst hb
  rfl

private lemma dirVal_eq_map' {G : Type} [Group G] {n : ℕ}
    (F : ComposableArrows (SingleObj G) n) {x y : Fin (n + 1)}
    {r : ℕ} (hx : x.val = r) (hy : y.val = r + 1) (hr : r < n) :
    dirVal F x y = F.map' r (r + 1) (Nat.le_succ r) hr := by
  have hxy : x ≤ y := by rw [Fin.le_def, hx, hy]; omega
  simp only [dirVal, hxy, ↓reduceDIte]
  dsimp only [ComposableArrows.map']
  exact singleObj_map_homOfLE_eq F (Fin.ext hx) (Fin.ext hy) hxy _

private lemma singleObj_kanComplex (G : Type) [Group G] :
    SSet.KanComplex (nerve (SingleObj G)) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    let x0 : (nerve (SingleObj G)).obj (op ⦋1⦌) :=
      (Functor.const (Fin 2)).obj (SingleObj.star G)
    refine ⟨SSet.yonedaEquiv.symm x0, ?_⟩
    intro j _
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext (fun _ => rfl) (fun _ ha => by dsimp at ha; omega)
  | succ m =>
    let u : ∀ j : Fin (m + 3), j ≠ i → ComposableArrows (SingleObj G) (m + 1) :=
      fun j hj => SSet.yonedaEquiv (f j hj)
    let pref : Fin (m + 3) → G := fun a =>
      let ja := avoidPair i a
      dirVal (u ja.1 ja.2.1) (invSuccAbove ja.1 a ja.2.2.symm)
        (invSuccAbove ja.1 i ja.2.1.symm)
    let x : (nerve (SingleObj G)).obj (op ⦋m + 2⦌) := singleObjPath (m + 2) pref
    refine ⟨SSet.yonedaEquiv.symm x, ?_⟩
    intro j hj
    apply SSet.yonedaEquiv.injective
    have hy : SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm x) =
        (nerve (SingleObj G)).δ j x := by
      rw [yonedaEquiv_δ]
      exact congr_arg ((nerve (SingleObj G)).δ j) (SSet.yonedaEquiv.apply_symm_apply x)
    rw [hy]
    let lhs : ComposableArrows (SingleObj G) (m + 1) := (nerve (SingleObj G)).δ j x
    change lhs = u j hj
    refine ComposableArrows.ext (fun _ => rfl) fun r hr => ?_
    have hrlen : r + 1 < m + 2 := by omega
    let r0 : Fin (m + 2) := ⟨r, by omega⟩
    let r1 : Fin (m + 2) := ⟨r + 1, hrlen⟩
    have hrle : r0 ≤ r1 := Nat.le_succ r
    erw [δ_nerve_map' x j r0 r1 hrle]
    let a := j.succAbove r0
    let b := j.succAbove r1
    have ha : a ≠ j := j.succAbove_ne r0
    have hb : b ≠ j := j.succAbove_ne r1
    have hr0eq : invSuccAbove j a ha = r0 :=
      j.strictMono_succAbove.injective (succAbove_invSuccAbove ha)
    have hr1eq : invSuccAbove j b hb = r1 :=
      j.strictMono_succAbove.injective (succAbove_invSuccAbove hb)
    have hcomp_j : dirVal (u j hj) (invSuccAbove j a ha) (invSuccAbove j b hb) =
        (u j hj).map' r (r + 1) (Nat.le_succ r) hr :=
      dirVal_eq_map' (u j hj) (congr_arg Fin.val hr0eq) (congr_arg Fin.val hr1eq) hr
    rw [← hcomp_j]
    have hdc := dirVal_comp (u j hj) (invSuccAbove j a ha) (invSuccAbove j i hj.symm)
      (invSuccAbove j b hb)
    have hsymm := dirVal_symm (u j hj) (invSuccAbove j b hb) (invSuccAbove j i hj.symm)
    have ha_compat := compatible_dirVal f hf hj (avoidPair i a).2.1
      ha (avoidPair i a).2.2.symm hj.symm (avoidPair i a).2.1.symm
    have hb_compat := compatible_dirVal f hf hj (avoidPair i b).2.1
      hb (avoidPair i b).2.2.symm hj.symm (avoidPair i b).2.1.symm
    change starHom G (pref a) ≫ starHom G (pref b)⁻¹ =
      eqToHom rfl ≫ starHom G (dirVal (u j hj) (invSuccAbove j a ha) (invSuccAbove j b hb)) ≫
        eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [hdc, hsymm, ha_compat, hb_compat]

end KanGroup

section Counterexample

private abbrev G₂ := Multiplicative (ZMod 2)

private def trivHom : Multiplicative PUnit →* G₂ := 1

noncomputable def cexDiagram : WalkingCospan ⥤ SSet.{0} where
  obj
    | .left => nerve (SingleObj (Multiplicative PUnit))
    | .right => nerve (SingleObj (Multiplicative PUnit))
    | .one => nerve (SingleObj G₂)
  map {X Y} f :=
    match X, Y, f with
    | _, _, .id _ => 𝟙 _
    | _, _, .term .left => nerveMap (SingleObj.mapHom _ _ trivHom)
    | _, _, .term .right => nerveMap (SingleObj.mapHom _ _ trivHom)
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    change WidePullbackShape.Hom X Y at f
    change WidePullbackShape.Hom Y Z at g
    cases f with
    | id _ => rfl
    | term j =>
      cases g
      rfl

lemma cexDiagram_kan (j : WalkingCospan) :
    SSet.KanComplex (cexDiagram.obj j) := by
  cases j with
  | none => exact singleObj_kanComplex G₂
  | some p => cases p <;> exact singleObj_kanComplex (Multiplicative PUnit)

private lemma limit_piZero_subsingleton :
    Subsingleton (limit (cexDiagram ⋙ SSet.π₀Functor)) := by
  have hobj : ∀ j : WalkingCospan, Subsingleton (SSet.π₀ (cexDiagram.obj j)) := by
    intro j
    cases j with
    | none =>
      refine ⟨fun x y => ?_⟩
      induction x using SSet.π₀.rec with
      | mk x0 =>
        induction y using SSet.π₀.rec with
        | mk y0 =>
          congr 1
          exact ComposableArrows.ext (fun _ => rfl) (fun _ ha => by dsimp at ha; omega)
    | some p =>
      cases p <;> refine ⟨fun x y => ?_⟩ <;>
        · induction x using SSet.π₀.rec with
          | mk x0 =>
            induction y using SSet.π₀.rec with
            | mk y0 =>
              congr 1
              exact ComposableArrows.ext (fun _ => rfl) (fun _ ha => by dsimp at ha; omega)
  refine ⟨fun x y => ?_⟩
  let fx : PUnit ⟶ limit (cexDiagram ⋙ SSet.π₀Functor) := TypeCat.ofHom fun _ => x
  let fy : PUnit ⟶ limit (cexDiagram ⋙ SSet.π₀Functor) := TypeCat.ofHom fun _ => y
  have hhom : fx = fy := limit.hom_ext fun j => by
    apply ConcreteCategory.hom_ext
    intro _
    exact (hobj j).elim _ _
  exact ConcreteCategory.congr_hom hhom PUnit.unit

private def uL : Over WalkingCospan.one := Over.mk (WidePullbackShape.Hom.term WalkingPair.left)
private def uR : Over WalkingCospan.one := Over.mk (WidePullbackShape.Hom.term WalkingPair.right)
private def uI : Over WalkingCospan.one := Over.mk (𝟙 WalkingCospan.one)
private def mL : uL ⟶ uI := Over.homMk (WidePullbackShape.Hom.term WalkingPair.left)
private def mR : uR ⟶ uI := Over.homMk (WidePullbackShape.Hom.term WalkingPair.right)

private lemma walkingCospan_hom_subsingleton {X Y : WalkingCospan} :
    Subsingleton (X ⟶ Y) := ⟨fun f g => by
  change WidePullbackShape.Hom X Y at f
  change WidePullbackShape.Hom X Y at g
  cases f with
  | id _ => cases g; rfl
  | term j => cases g; rfl⟩

private lemma over_one_hom_subsingleton {u v : Over WalkingCospan.one} :
    Subsingleton (u ⟶ v) :=
  ⟨fun f g => Over.OverMorphism.ext (walkingCospan_hom_subsingleton.elim f.left g.left)⟩

private def toZMod2 (x : G₂) : ZMod 2 := Multiplicative.toAdd x

private noncomputable def edgeVal (α : (holim cexDiagram) _⦋0⦌)
    {u v : Over WalkingCospan.one} (f : u ⟶ v) : ZMod 2 :=
  let c : ComposableArrows (SingleObj G₂) 1 :=
    (α.app WalkingCospan.one).app (op ⦋1⦌)
      ⟨ComposableArrows.mk₁ f,
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)⟩
  toZMod2 (c.map' 0 1 (by decide) (by omega))

private noncomputable def vertVal (β : (holim cexDiagram) _⦋1⦌)
    (u : Over WalkingCospan.one) : ZMod 2 :=
  let c : ComposableArrows (SingleObj G₂) 1 :=
    (β.app WalkingCospan.one).app (op ⦋1⦌)
      ⟨ComposableArrows.mk₁ (𝟙 u),
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩
  toZMod2 (c.map' 0 1 (by decide) (by omega))

private noncomputable def inv0 (α : (holim cexDiagram) _⦋0⦌) : ZMod 2 :=
  edgeVal α mL - edgeVal α mR

private lemma vertVal_uL (β : (holim cexDiagram) _⦋1⦌) : vertVal β uL = 0 := by
  let p0 : (nerve (Over WalkingCospan.left)) _⦋1⦌ :=
    ComposableArrows.mk₁ (𝟙 (Over.mk (𝟙 WalkingCospan.left)))
  let pt0 : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.left) _⦋1⦌ :=
    ⟨p0, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩
  have hnat := ConcreteCategory.congr_hom
    (NatTrans.congr_app (β.naturality (WidePullbackShape.Hom.term WalkingPair.left)) (op ⦋1⦌)) pt0
  have hleft : ((holimWeight WalkingCospan ⦋1⦌).map
      (WidePullbackShape.Hom.term WalkingPair.left)).app (op ⦋1⦌) pt0 =
      ⟨ComposableArrows.mk₁ (𝟙 uL), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩ := by
    apply Prod.ext
    · apply ComposableArrows.ext (fun a => by fin_cases a <;> rfl)
      intro a ha
      have ha0 : a = 0 := by dsimp at ha; omega
      subst ha0
      rfl
    · rfl
  let fproj : (cexDiagram.obj WalkingCospan.one) _⦋1⦌ → ZMod 2 := fun c =>
    Multiplicative.toAdd (ComposableArrows.map' c 0 1 (by decide) (by dsimp; omega))
  have hrhs := congr_arg fproj hnat
  have hlhs0 : fproj ((cexDiagram.map (WidePullbackShape.Hom.term WalkingPair.left)).app (op ⦋1⦌)
      ((β.app WalkingCospan.left).app (op ⦋1⦌) pt0)) = 0 := by
    change Multiplicative.toAdd (trivHom _) = 0
    simp [trivHom]
  change fproj ((β.app WalkingCospan.one).app (op ⦋1⦌)
    ⟨ComposableArrows.mk₁ (𝟙 uL), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩) = 0
  dsimp at hrhs
  rw [← hleft]
  exact hrhs.trans hlhs0

private lemma vertVal_uR (β : (holim cexDiagram) _⦋1⦌) : vertVal β uR = 0 := by
  let p0 : (nerve (Over WalkingCospan.right)) _⦋1⦌ :=
    ComposableArrows.mk₁ (𝟙 (Over.mk (𝟙 WalkingCospan.right)))
  let pt0 : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.right) _⦋1⦌ :=
    ⟨p0, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩
  have hnat := ConcreteCategory.congr_hom
    (NatTrans.congr_app (β.naturality (WidePullbackShape.Hom.term WalkingPair.right)) (op ⦋1⦌)) pt0
  have hright : ((holimWeight WalkingCospan ⦋1⦌).map
      (WidePullbackShape.Hom.term WalkingPair.right)).app (op ⦋1⦌) pt0 =
      ⟨ComposableArrows.mk₁ (𝟙 uR), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩ := by
    apply Prod.ext
    · apply ComposableArrows.ext (fun a => by fin_cases a <;> rfl)
      intro a ha
      have ha0 : a = 0 := by dsimp at ha; omega
      subst ha0
      rfl
    · rfl
  let fproj : (cexDiagram.obj WalkingCospan.one) _⦋1⦌ → ZMod 2 := fun c =>
    Multiplicative.toAdd (ComposableArrows.map' c 0 1 (by decide) (by dsimp; omega))
  have hrhs := congr_arg fproj hnat
  have hlhs0 : fproj ((cexDiagram.map (WidePullbackShape.Hom.term WalkingPair.right)).app (op ⦋1⦌)
      ((β.app WalkingCospan.right).app (op ⦋1⦌) pt0)) = 0 := by
    change Multiplicative.toAdd (trivHom _) = 0
    simp [trivHom]
  change fproj ((β.app WalkingCospan.one).app (op ⦋1⦌)
    ⟨ComposableArrows.mk₁ (𝟙 uR), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩) = 0
  dsimp at hrhs
  rw [← hright]
  exact hrhs.trans hlhs0

private lemma toAdd_single_comp (x y : SingleObj.star G₂ ⟶ (SingleObj.star G₂ : SingleObj G₂)) :
    toZMod2 (x ≫ y) = toZMod2 x + toZMod2 y := by
  let hx : G₂ := x
  let hy : G₂ := y
  dsimp [toZMod2]
  change Multiplicative.toAdd (x ≫ y : G₂) = Multiplicative.toAdd hx + Multiplicative.toAdd hy
  try exact toAdd_mul hx hy
  exact (toAdd_mul hy hx).trans (add_comm _ _)

private lemma edge_eq_relation {α₀ α₁ : (holim cexDiagram) _⦋0⦌}
    (e : SSet.Edge α₀ α₁) {u v : Over WalkingCospan.one} (f : u ⟶ v) :
    edgeVal α₀ f + vertVal e.edge v = vertVal e.edge u + edgeVal α₁ f := by
  let β := e.edge
  let m0 : ⦋2⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk ⟨fun i => ⟨if i.val = 2 then 1 else 0, by dsimp; split_ifs <;> omega⟩,
      fun a b hab => by simp only [Fin.le_def] at hab ⊢; dsimp; split_ifs <;> omega⟩
  let m1 : ⦋2⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk ⟨fun i => ⟨if i.val = 0 then 0 else 1, by dsimp; split_ifs <;> omega⟩,
      fun a b hab => by simp only [Fin.le_def] at hab ⊢; dsimp; split_ifs <;> omega⟩
  let s0 : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one) _⦋2⦌ :=
    ⟨ComposableArrows.mk₂ f (𝟙 v), SSet.stdSimplex.objEquiv.symm m0⟩
  let s1 : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one) _⦋2⦌ :=
    ⟨ComposableArrows.mk₂ (𝟙 u) f, SSet.stdSimplex.objEquiv.symm m1⟩
  let c0 : ComposableArrows (SingleObj G₂) 2 := (β.app WalkingCospan.one).app (op ⦋2⦌) s0
  let c1 : ComposableArrows (SingleObj G₂) 2 := (β.app WalkingCospan.one).app (op ⦋2⦌) s1
  have hcomp0 : (c0.map' 0 1 (by decide) (by decide) : SingleObj.star G₂ ⟶ SingleObj.star G₂) ≫
      c0.map' 1 2 (by decide) (by decide) = c0.map' 0 2 (by decide) (by decide) :=
    (c0.map_comp _ _).symm
  have hcomp1 : (c1.map' 0 1 (by decide) (by decide) : SingleObj.star G₂ ⟶ SingleObj.star G₂) ≫
      c1.map' 1 2 (by decide) (by decide) = c1.map' 0 2 (by decide) (by decide) :=
    (c1.map_comp _ _).symm
  have hdiag : (c0.map' 0 2 (by decide) (by decide) : G₂) = c1.map' 0 2 (by decide) (by decide) := by
    have h0 := ConcreteCategory.congr_hom
      (NatTrans.naturality (β.app WalkingCospan.one) (SimplexCategory.δ (n := 1) 1).op) s0
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.naturality (β.app WalkingCospan.one) (SimplexCategory.δ (n := 1) 1).op) s1
    have hs_eq : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).map
        (SimplexCategory.δ (n := 1) 1).op s0 =
        ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).map
          (SimplexCategory.δ (n := 1) 1).op s1 := by
      apply Prod.ext
      · apply ComposableArrows.ext (fun a => by fin_cases a <;> rfl)
        intro _ _
        exact over_one_hom_subsingleton.elim _ _
      · apply SSet.stdSimplex.objEquiv.injective
        ext a
        fin_cases a <;> rfl
    have hc_eq : (nerve (SingleObj G₂)).map (SimplexCategory.δ (n := 1) 1).op c0 =
        (nerve (SingleObj G₂)).map (SimplexCategory.δ (n := 1) 1).op c1 := by
      dsimp at h0 h1
      change (cexDiagram.obj WalkingCospan.one).map (SimplexCategory.δ (n := 1) 1).op
        ((β.app WalkingCospan.one).app (op ⦋2⦌) s0) =
        (cexDiagram.obj WalkingCospan.one).map (SimplexCategory.δ (n := 1) 1).op
          ((β.app WalkingCospan.one).app (op ⦋2⦌) s1)
      rw [← h0, ← h1, hs_eq]
    exact congr_arg (fun d : ComposableArrows (SingleObj G₂) 1 =>
      (d.map' 0 1 (by decide) (by decide) : G₂)) hc_eq
  let fproj : ComposableArrows (SingleObj G₂) 1 → ZMod 2 := fun d =>
    toZMod2 (d.map' 0 1 (by decide) (by decide))
  have h01 : toZMod2 (c0.map' 0 1 (by decide) (by decide)) = edgeVal α₀ f := by
    have hn := ConcreteCategory.congr_hom
      (NatTrans.naturality (β.app WalkingCospan.one) (SimplexCategory.δ (n := 1) 2).op) s0
    have hsrc : (holim cexDiagram).δ 1 β = α₀ := e.src_eq
    have hs : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).map
        (SimplexCategory.δ (n := 1) 2).op s0 =
        ((holimWeightMap (SimplexCategory.δ (n := 0) 1)).app WalkingCospan.one).app (op ⦋1⦌)
          ⟨ComposableArrows.mk₁ f,
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)⟩ := by
      apply Prod.ext
      · apply ComposableArrows.ext (fun a => by fin_cases a <;> rfl)
        intro _ _
        exact over_one_hom_subsingleton.elim _ _
      · apply SSet.stdSimplex.objEquiv.injective
        ext a
        fin_cases a <;> rfl
    have hn' := congr_arg fproj hn
    dsimp at hn'
    rw [hs] at hn'
    rw [← hsrc]
    exact hn'.symm
  have h12 : toZMod2 (c0.map' 1 2 (by decide) (by decide)) = vertVal β v := by
    have hn := ConcreteCategory.congr_hom
      (NatTrans.naturality (β.app WalkingCospan.one) (SimplexCategory.δ (n := 1) 0).op) s0
    have hs : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).map
        (SimplexCategory.δ (n := 1) 0).op s0 =
        ⟨ComposableArrows.mk₁ (𝟙 v), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩ := by
      apply Prod.ext
      · apply ComposableArrows.ext (fun a => by fin_cases a <;> rfl)
        intro _ _
        exact over_one_hom_subsingleton.elim _ _
      · apply SSet.stdSimplex.objEquiv.injective
        ext a
        fin_cases a <;> rfl
    have hn' := congr_arg fproj hn
    dsimp at hn'
    rw [hs] at hn'
    exact hn'.symm
  have g01 : toZMod2 (c1.map' 0 1 (by decide) (by decide)) = vertVal β u := by
    have hn := ConcreteCategory.congr_hom
      (NatTrans.naturality (β.app WalkingCospan.one) (SimplexCategory.δ (n := 1) 2).op) s1
    have hs : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).map
        (SimplexCategory.δ (n := 1) 2).op s1 =
        ⟨ComposableArrows.mk₁ (𝟙 u), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩ := by
      apply Prod.ext
      · apply ComposableArrows.ext (fun a => by fin_cases a <;> rfl)
        intro _ _
        exact over_one_hom_subsingleton.elim _ _
      · apply SSet.stdSimplex.objEquiv.injective
        ext a
        fin_cases a <;> rfl
    have hn' := congr_arg fproj hn
    dsimp at hn'
    rw [hs] at hn'
    exact hn'.symm
  have g12 : toZMod2 (c1.map' 1 2 (by decide) (by decide)) = edgeVal α₁ f := by
    have hn := ConcreteCategory.congr_hom
      (NatTrans.naturality (β.app WalkingCospan.one) (SimplexCategory.δ (n := 1) 0).op) s1
    have htgt : (holim cexDiagram).δ 0 β = α₁ := e.tgt_eq
    have hs : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).map
        (SimplexCategory.δ (n := 1) 0).op s1 =
        ((holimWeightMap (SimplexCategory.δ (n := 0) 0)).app WalkingCospan.one).app (op ⦋1⦌)
          ⟨ComposableArrows.mk₁ f,
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)⟩ := by
      apply Prod.ext
      · apply ComposableArrows.ext (fun a => by fin_cases a <;> rfl)
        intro _ _
        exact over_one_hom_subsingleton.elim _ _
      · apply SSet.stdSimplex.objEquiv.injective
        ext a
        fin_cases a <;> rfl
    have hn' := congr_arg fproj hn
    dsimp at hn'
    rw [hs] at hn'
    rw [← htgt]
    exact hn'.symm
  have hadd0 : toZMod2 (c0.map' 0 1 (by decide) (by decide)) +
      toZMod2 (c0.map' 1 2 (by decide) (by decide)) =
      toZMod2 (c0.map' 0 2 (by decide) (by decide)) := by
    rw [← toAdd_single_comp (c0.map' 0 1 (by decide) (by decide))
      (c0.map' 1 2 (by decide) (by decide)), hcomp0]
  have hadd1 : toZMod2 (c1.map' 0 1 (by decide) (by decide)) +
      toZMod2 (c1.map' 1 2 (by decide) (by decide)) =
      toZMod2 (c1.map' 0 2 (by decide) (by decide)) := by
    rw [← toAdd_single_comp (c1.map' 0 1 (by decide) (by decide))
      (c1.map' 1 2 (by decide) (by decide)), hcomp1]
  rw [← h01, ← h12, ← g01, ← g12, hadd0, hadd1, hdiag]

private lemma inv0_edge {α₀ α₁ : (holim cexDiagram) _⦋0⦌} (e : SSet.Edge α₀ α₁) :
    inv0 α₀ = inv0 α₁ := by
  have hL := edge_eq_relation e mL
  have hR := edge_eq_relation e mR
  rw [vertVal_uL] at hL
  rw [vertVal_uR] at hR
  simp only [inv0]
  linear_combination hL - hR

private def trivialOneFunctor : Over WalkingCospan.one ⥤ SingleObj G₂ where
  obj _ := SingleObj.star G₂
  map _ := (1 : G₂)
  map_id _ := rfl
  map_comp _ _ := rfl

private def twVal (a b : WalkingCospan) : G₂ :=
  match a, b with
  | some WalkingPair.right, none => Multiplicative.ofAdd (1 : ZMod 2)
  | _, _ => 1

private lemma twVal_comp {a b c : WalkingCospan}
    (f : WidePullbackShape.Hom a b) (g : WidePullbackShape.Hom b c) :
    starHom G₂ (twVal a c) = starHom G₂ (twVal a b) ≫ starHom G₂ (twVal b c) := by
  cases f with
  | id _ =>
    cases g with
    | id _ => rcases a with _ | p <;> [rfl; (cases p <;> rfl)]
    | term k => cases k <;> rfl
  | term j =>
    cases g
    cases j <;> rfl

private def twistedOneFunctor : Over WalkingCospan.one ⥤ SingleObj G₂ where
  obj _ := SingleObj.star G₂
  map {u v} _ := twVal u.left v.left
  map_id u := by
    rcases u.left with _ | (_ | _) <;> rfl
  map_comp {u v w} f g := twVal_comp f.left g.left

private lemma over_left_eq (u : Over WalkingCospan.left) : u.left = WalkingCospan.left := by
  rcases u with ⟨_, _, uh⟩
  change WidePullbackShape.Hom _ WalkingCospan.left at uh
  cases uh
  rfl

private lemma over_right_eq (u : Over WalkingCospan.right) : u.left = WalkingCospan.right := by
  rcases u with ⟨_, _, uh⟩
  change WidePullbackShape.Hom _ WalkingCospan.right at uh
  cases uh
  rfl

private lemma twisted_map_eq_one_left {u v : Over WalkingCospan.one} (f : u ⟶ v)
    (hu : u.left = WalkingCospan.left) : twistedOneFunctor.map f = (1 : G₂) := by
  dsimp [twistedOneFunctor, twVal]
  rw [hu]

private lemma twisted_map_eq_one_right {u v : Over WalkingCospan.one} (f : u ⟶ v)
    (hu : u.left = WalkingCospan.right) (hv : v.left = WalkingCospan.right) :
    twistedOneFunctor.map f = (1 : G₂) := by
  dsimp [twistedOneFunctor, twVal]
  rw [hu, hv]

private def projCone {J : Type} [SmallCategory J] (j : J) :
    (holimWeight J ⦋0⦌).obj j ⟶ nerve (Over j) where
  app _ := TypeCat.ofHom fun p => p.1
  naturality _ _ _ := rfl

private noncomputable def αZero : (holim cexDiagram) _⦋0⦌ where
  app
    | .left => projCone WalkingCospan.left ≫ nerveMap ((Functor.const _).obj (SingleObj.star _))
    | .right => projCone WalkingCospan.right ≫ nerveMap ((Functor.const _).obj (SingleObj.star _))
    | .one => projCone WalkingCospan.one ≫ nerveMap trivialOneFunctor
  naturality {X Y} g := by
    change WidePullbackShape.Hom X Y at g
    cases g with
    | id _ =>
      change (holimWeight WalkingCospan ⦋0⦌).map (𝟙 X) ≫ _ = _ ≫ cexDiagram.map (𝟙 X)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
    | term j =>
      cases j <;> apply NatTrans.ext <;> funext k <;> apply ConcreteCategory.hom_ext <;>
        rintro ⟨c, s⟩ <;> dsimp only [NatTrans.comp_app, CategoryTheory.Functor.comp_map] <;>
        apply ComposableArrows.ext (fun _ => rfl) <;> intro a ha <;> rfl

private noncomputable def αOne : (holim cexDiagram) _⦋0⦌ where
  app
    | .left => projCone WalkingCospan.left ≫ nerveMap ((Functor.const _).obj (SingleObj.star _))
    | .right => projCone WalkingCospan.right ≫ nerveMap ((Functor.const _).obj (SingleObj.star _))
    | .one => projCone WalkingCospan.one ≫ nerveMap twistedOneFunctor
  naturality {X Y} g := by
    change WidePullbackShape.Hom X Y at g
    cases g with
    | id _ =>
      change (holimWeight WalkingCospan ⦋0⦌).map (𝟙 X) ≫ _ = _ ≫ cexDiagram.map (𝟙 X)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
    | term j =>
      cases j
      · apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; rintro ⟨c, s⟩
        change (((((holimWeight WalkingCospan ⦋0⦌).map
            (WidePullbackShape.Hom.term WalkingPair.left)).app k (c, s)).1) ⋙
              twistedOneFunctor) =
          ((c ⋙ (Functor.const _).obj (SingleObj.star _)) ⋙ SingleObj.mapHom _ _ trivHom)
        refine CategoryTheory.Functor.ext ?_ ?_
        · intro _
          rfl
        · intro X Y f
          dsimp only [CategoryTheory.Functor.comp_map]
          change twistedOneFunctor.map
            (((((holimWeight WalkingCospan ⦋0⦌).map
              (WidePullbackShape.Hom.term WalkingPair.left)).app k (c, s)).1).map f) = (1 : G₂)
          exact twisted_map_eq_one_left _ (over_left_eq (c.obj X))
      · apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; rintro ⟨c, s⟩
        change (((((holimWeight WalkingCospan ⦋0⦌).map
            (WidePullbackShape.Hom.term WalkingPair.right)).app k (c, s)).1) ⋙
              twistedOneFunctor) =
          ((c ⋙ (Functor.const _).obj (SingleObj.star _)) ⋙ SingleObj.mapHom _ _ trivHom)
        refine CategoryTheory.Functor.ext ?_ ?_
        · intro _
          rfl
        · intro X Y f
          dsimp only [CategoryTheory.Functor.comp_map]
          change twistedOneFunctor.map
            (((((holimWeight WalkingCospan ⦋0⦌).map
              (WidePullbackShape.Hom.term WalkingPair.right)).app k (c, s)).1).map f) = (1 : G₂)
          exact twisted_map_eq_one_right _ (over_right_eq (c.obj X)) (over_right_eq (c.obj Y))

end Counterexample

lemma disproof_of_bij
    (hbij : Function.Bijective (holimPiZeroComparison cexDiagram)) : False := by
  have hinj := hbij.injective
  have heq_comp : holimPiZeroComparison cexDiagram (SSet.π₀.mk αZero) =
      holimPiZeroComparison cexDiagram (SSet.π₀.mk αOne) :=
    limit_piZero_subsingleton.elim _ _
  have hpi0 : SSet.π₀.mk αZero = SSet.π₀.mk αOne := hinj heq_comp
  let invLift : SSet.π₀ (holim cexDiagram) → ZMod 2 :=
    SSet.π₀.lift inv0 (fun _ _ e => inv0_edge e)
  have hval := congr_arg invLift hpi0
  have h0 : invLift (SSet.π₀.mk αZero) = 0 := by
    change inv0 αZero = 0
    have hL : edgeVal αZero mL = 0 := rfl
    have hR : edgeVal αZero mR = 0 := rfl
    simp [inv0, hL, hR]
  have h1 : invLift (SSet.π₀.mk αOne) = -1 := by
    change inv0 αOne = -1
    have hL : edgeVal αOne mL = 0 := rfl
    have hR : edgeVal αOne mR = 1 := rfl
    simp [inv0, hL, hR]
  rw [h0, h1] at hval
  exact absurd hval (by decide)

end OMA.P_mo_343904

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343904.main) :=
  fun hmain => OMA.P_mo_343904.disproof_of_bij
    (hmain CategoryTheory.Limits.WalkingCospan OMA.P_mo_343904.cexDiagram
      OMA.P_mo_343904.cexDiagram_kan)
