import OMAStatements.S_mo_460380

/-!
# Proof of MO-460380: Geometric Realization of a Crossed Square

Complete constructive proof of `OMA.S_mo_460380.main` (zero `Classical.choice`).
-/

namespace OMA.P_mo_460380

open OMA.S_mo_460380

private theorem simplex_ext {m n : Nat} {f g : SimplexHom m n}
    (h : ∀ i : Fin (m + 1), f.toFun i = g.toFun i) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      congr
      funext i
      exact h i

private theorem ssetHom_ext {X X' : SSet} {F G : SSetHom X X'}
    (h : ∀ n x, F.app n x = G.app n x) : F = G := by
  cases F; cases G; congr; funext n x; exact h n x

private theorem bssetHom_ext {Y Y' : BSSet} {F G : BSSetHom Y Y'}
    (h : ∀ k l y, F.app k l y = G.app k l y) : F = G := by
  cases F; cases G; congr; funext k l y; exact h k l y

private theorem tssetHom_ext {Z Z' : TSSet} {F G : TSSetHom Z Z'}
    (h : ∀ k l m z, F.app k l m z = G.app k l m z) : F = G := by
  cases F; cases G; congr; funext k l m z; exact h k l m z

private theorem simplex_comp_id {m n : Nat} (f : SimplexHom m n) :
    SimplexHom.comp f (SimplexHom.id m) = f :=
  rfl

private theorem simplex_id_comp {m n : Nat} (f : SimplexHom m n) :
    SimplexHom.comp (SimplexHom.id n) f = f :=
  rfl

private theorem simplex_comp_assoc {a b c d : Nat}
    (h : SimplexHom c d) (g : SimplexHom b c) (f : SimplexHom a b) :
    SimplexHom.comp h (SimplexHom.comp g f) = SimplexHom.comp (SimplexHom.comp h g) f :=
  rfl

private theorem oplus_id_left_right (k l : Nat) :
    SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l) = SimplexHom.id (k + l + 1) := by
  apply simplex_ext
  intro i
  simp only [SimplexHom.oplus, SimplexHom.id]
  split_ifs with h
  · rfl
  · ext; simp only; omega

private theorem oplus_comp_both {k k' k'' l l' l'' : Nat}
    (f' : SimplexHom k' k'') (f : SimplexHom k k')
    (g' : SimplexHom l' l'') (g : SimplexHom l l') :
    SimplexHom.oplus (SimplexHom.comp f' f) (SimplexHom.comp g' g) =
      SimplexHom.comp (SimplexHom.oplus f' g') (SimplexHom.oplus f g) := by
  apply simplex_ext
  intro i
  by_cases ha : i.val < k + 1
  · have hb : (f.toFun ⟨i.val, ha⟩).val < k' + 1 := (f.toFun ⟨i.val, ha⟩).isLt
    simp only [SimplexHom.oplus, SimplexHom.comp, dif_pos ha, dif_pos hb]
  · have hb : ¬ (k' + 1 + (g.toFun ⟨i.val - (k + 1), by omega⟩).val < k' + 1) := by
      omega
    simp only [SimplexHom.oplus, SimplexHom.comp, dif_neg ha, dif_neg hb]
    exact Fin.ext (congrArg (fun a => (k'' + 1) + (g'.toFun a).val)
      (Fin.ext (Nat.add_sub_cancel_left (k' + 1) _).symm))

private def oplusAssoc (k l m : Nat) :
    SimplexHom (k + l + 1 + m + 1) (k + (l + m + 1) + 1) where
  toFun i := ⟨i.val, by omega⟩
  monotone' _ _ h := h

private def oplusAssocInv (k l m : Nat) :
    SimplexHom (k + (l + m + 1) + 1) (k + l + 1 + m + 1) where
  toFun i := ⟨i.val, by omega⟩
  monotone' _ _ h := h

private theorem oplusAssoc_inv (k l m : Nat) :
    SimplexHom.comp (oplusAssocInv k l m) (oplusAssoc k l m) =
      SimplexHom.id (k + l + 1 + m + 1) := by
  apply simplex_ext
  intro i
  rfl

private theorem oplusAssocInv_assoc (k l m : Nat) :
    SimplexHom.comp (oplusAssoc k l m) (oplusAssocInv k l m) =
      SimplexHom.id (k + (l + m + 1) + 1) := by
  apply simplex_ext
  intro i
  rfl

private theorem oplusAssoc_natural {k k' l l' m m' : Nat}
    (f : SimplexHom k k') (g : SimplexHom l l') (h : SimplexHom m m') :
    SimplexHom.comp (SimplexHom.oplus f (SimplexHom.oplus g h)) (oplusAssoc k l m) =
      SimplexHom.comp (oplusAssoc k' l' m') (SimplexHom.oplus (SimplexHom.oplus f g) h) := by
  apply simplex_ext
  intro i
  by_cases h1 : i.val < k + 1
  · have h1' : i.val < k + l + 1 + 1 := by omega
    simp only [SimplexHom.comp, oplusAssoc, SimplexHom.oplus, dif_pos h1, dif_pos h1']
  · by_cases h2 : i.val < k + l + 1 + 1
    · have h2' : i.val - (k + 1) < l + 1 := by omega
      have hf2 : ¬ (k' + 1 + (g.toFun ⟨i.val - (k + 1), h2'⟩).val < k' + 1) := by omega
      have h3' : (⟨k' + 1 + (g.toFun ⟨i.val - (k + 1), h2'⟩).val,
          by have := (g.toFun ⟨i.val - (k + 1), h2'⟩).isLt; omega⟩ :
          Fin (k' + l' + 1 + 1)).val < k' + l' + 1 + 1 := by
        have := (g.toFun ⟨i.val - (k + 1), h2'⟩).isLt
        omega
      simp only [SimplexHom.comp, oplusAssoc, SimplexHom.oplus, dif_neg h1, dif_pos h2,
        dif_pos h2']
    · have h2' : ¬ (i.val - (k + 1) < l + 1) := by omega
      simp only [SimplexHom.comp, oplusAssoc, SimplexHom.oplus, dif_neg h1, dif_neg h2,
        dif_neg h2']
      ext
      simp only
      have hsub : i.val - (k + 1) - (l + 1) = i.val - (k + l + 1 + 1) := by omega
      have harg : (⟨i.val - (k + 1) - (l + 1), by omega⟩ : Fin (m + 1)) =
          ⟨i.val - (k + l + 1 + 1), by omega⟩ := Fin.ext hsub
      rw [harg]
      omega

private def adjCodiagonal (X : SSet) (Y : BSSet) :
    SSetHom X (codiagonal Y) ≃ BSSetHom (oplusStar X) Y where
  toFun F :=
    { app := fun k l x => (F.app (k + l + 1) x).app k l (SimplexHom.id (k + l + 1))
      naturality := fun {k k' l l'} f g x => by
        have hn := F.naturality (SimplexHom.oplus f g) x
        change ((F.app (k + l + 1) (X.map (SimplexHom.oplus f g) x)).app k l
            (SimplexHom.id (k + l + 1))) =
          Y.map f g ((F.app (k' + l' + 1) x).app k' l' (SimplexHom.id (k' + l' + 1)))
        rw [hn]
        exact (F.app (k' + l' + 1) x).naturality f g (SimplexHom.id (k' + l' + 1)) }
  invFun G :=
    { app := fun n x =>
        { app := fun k l α => G.app k l (X.map α x)
          naturality := fun {k k' l l'} f g α => by
            let α₀ : SimplexHom (k' + l' + 1) n := α
            change G.app k l (X.map (SimplexHom.comp α₀ (SimplexHom.oplus f g)) x) =
              Y.map f g (G.app k' l' (X.map α₀ x))
            rw [X.map_comp]
            exact G.naturality f g (X.map α₀ x) }
      naturality := fun {m n} f x => by
        congr
        funext k l α
        exact congrArg (fun u => G.app k l u) (X.map_comp f α x).symm }
  left_inv F := by
    apply ssetHom_ext
    intro n x
    apply bssetHom_ext
    intro k l α
    have hn := F.naturality α x
    change (F.app (k + l + 1) (X.map α x)).app k l (SimplexHom.id (k + l + 1)) =
      (F.app n x).app k l α
    rw [hn]
    rfl
  right_inv G := by
    apply bssetHom_ext
    intro k l x
    exact congrArg (G.app k l) (X.map_id (k + l + 1) x)

private def adjSCodiagonal (Y : BSSet) (Z : TSSet) :
    BSSetHom Y (sCodiagonal Z) ≃ TSSetHom (sOplusStar Y) Z where
  toFun F :=
    { app := fun k l m y => (F.app k (l + m + 1) y).app l m (SimplexHom.id (l + m + 1))
      naturality := fun {k k' l l' m m'} f g h y => by
        have hn := F.naturality f (SimplexHom.oplus g h) y
        change (F.app k (l + m + 1) (Y.map f (SimplexHom.oplus g h) y)).app l m
            (SimplexHom.id (l + m + 1)) =
          Z.map f g h ((F.app k' (l' + m' + 1) y).app l' m' (SimplexHom.id (l' + m' + 1)))
        rw [hn]
        have hnat := (F.app k' (l' + m' + 1) y).naturality g h (SimplexHom.id (l' + m' + 1))
        change (F.app k' (l' + m' + 1) y).app l m (SimplexHom.oplus g h) =
            Z.map (SimplexHom.id k') g h
              ((F.app k' (l' + m' + 1) y).app l' m' (SimplexHom.id (l' + m' + 1))) at hnat
        change Z.map f (SimplexHom.id l) (SimplexHom.id m)
            ((F.app k' (l' + m' + 1) y).app l m (SimplexHom.oplus g h)) = _
        rw [hnat]
        exact (Z.map_comp (SimplexHom.id k') f g (SimplexHom.id l) h (SimplexHom.id m) _).symm }
  invFun G :=
    { app := fun k n y =>
        { app := fun l m α => G.app k l m (Y.map (SimplexHom.id k) α y)
          naturality := fun {l l' m m'} g h α => by
            change G.app k l m (Y.map (SimplexHom.id k) (SimplexHom.comp α (SimplexHom.oplus g h)) y) =
              Z.map (SimplexHom.id k) g h (G.app k l' m' (Y.map (SimplexHom.id k) α y))
            have hc : Y.map (SimplexHom.id k) (SimplexHom.comp α (SimplexHom.oplus g h)) y =
                Y.map (SimplexHom.id k) (SimplexHom.oplus g h) (Y.map (SimplexHom.id k) α y) := by
              have := Y.map_comp (SimplexHom.id k) (SimplexHom.id k) α (SimplexHom.oplus g h) y
              exact this
            rw [hc]
            exact G.naturality (SimplexHom.id k) g h (Y.map (SimplexHom.id k) α y) }
      naturality := fun {k₀ k₁ n₀ n₁} f₀ f₁ y => by
        congr
        funext l m α
        change G.app k₀ l m (Y.map (SimplexHom.id k₀) α (Y.map f₀ f₁ y)) =
          Z.map f₀ (SimplexHom.id l) (SimplexHom.id m)
            (G.app k₁ l m (Y.map (SimplexHom.id k₁) (SimplexHom.comp f₁ α) y))
        have hy1 : Y.map (SimplexHom.id k₀) α (Y.map f₀ f₁ y) =
            Y.map (SimplexHom.comp f₀ (SimplexHom.id k₀)) (SimplexHom.comp f₁ α) y :=
          (Y.map_comp f₀ (SimplexHom.id k₀) f₁ α y).symm
        have hy2 : Y.map f₀ (SimplexHom.id (l + m + 1)) (Y.map (SimplexHom.id k₁) (SimplexHom.comp f₁ α) y) =
            Y.map (SimplexHom.comp (SimplexHom.id k₁) f₀) (SimplexHom.comp (SimplexHom.comp f₁ α) (SimplexHom.id (l + m + 1))) y :=
          (Y.map_comp (SimplexHom.id k₁) f₀ (SimplexHom.comp f₁ α) (SimplexHom.id (l + m + 1)) y).symm
        have hy : Y.map (SimplexHom.id k₀) α (Y.map f₀ f₁ y) =
            Y.map f₀ (SimplexHom.id (l + m + 1)) (Y.map (SimplexHom.id k₁) (SimplexHom.comp f₁ α) y) := by
          rw [hy1, hy2]
          rfl
        rw [hy]
        have hoplus : SimplexHom.oplus (SimplexHom.id l) (SimplexHom.id m) =
            SimplexHom.id (l + m + 1) := oplus_id_left_right l m
        have hnat := G.naturality f₀ (SimplexHom.id l) (SimplexHom.id m)
          (Y.map (SimplexHom.id k₁) (SimplexHom.comp f₁ α) y)
        rw [← hoplus]
        exact hnat }
  left_inv F := by
    apply bssetHom_ext
    intro k n y
    apply bssetHom_ext
    intro l m α
    have hn := F.naturality (SimplexHom.id k) α y
    change (F.app k (l + m + 1) (Y.map (SimplexHom.id k) α y)).app l m (SimplexHom.id (l + m + 1)) =
      (F.app k n y).app l m α
    rw [hn]
    change Z.map (SimplexHom.id k) (SimplexHom.id l) (SimplexHom.id m)
        ((F.app k n y).app l m α) = (F.app k n y).app l m α
    exact Z.map_id k l m _
  right_inv G := by
    apply tssetHom_ext
    intro k l m y
    exact congrArg (G.app k l m) (Y.map_id k (l + m + 1) y)

private def adjCodiagonalS (Y : BSSet) (Z : TSSet) :
    BSSetHom Y (codiagonalS Z) ≃ TSSetHom (oplusSStar Y) Z where
  toFun F :=
    { app := fun k l m y => (F.app (k + l + 1) m y).app k l (SimplexHom.id (k + l + 1))
      naturality := fun {k k' l l' m m'} f g h y => by
        have hn := F.naturality (SimplexHom.oplus f g) h y
        change (F.app (k + l + 1) m (Y.map (SimplexHom.oplus f g) h y)).app k l
            (SimplexHom.id (k + l + 1)) =
          Z.map f g h ((F.app (k' + l' + 1) m' y).app k' l' (SimplexHom.id (k' + l' + 1)))
        rw [hn]
        have hnat := (F.app (k' + l' + 1) m' y).naturality f g (SimplexHom.id (k' + l' + 1))
        change (F.app (k' + l' + 1) m' y).app k l (SimplexHom.oplus f g) =
            Z.map f g (SimplexHom.id m')
              ((F.app (k' + l' + 1) m' y).app k' l' (SimplexHom.id (k' + l' + 1))) at hnat
        change Z.map (SimplexHom.id k) (SimplexHom.id l) h
            ((F.app (k' + l' + 1) m' y).app k l (SimplexHom.oplus f g)) = _
        rw [hnat]
        exact (Z.map_comp f (SimplexHom.id k) g (SimplexHom.id l) (SimplexHom.id m') h _).symm }
  invFun G :=
    { app := fun n m y =>
        { app := fun k l α => G.app k l m (Y.map α (SimplexHom.id m) y)
          naturality := fun {k k' l l'} f g α => by
            change G.app k l m (Y.map (SimplexHom.comp α (SimplexHom.oplus f g)) (SimplexHom.id m) y) =
              Z.map f g (SimplexHom.id m) (G.app k' l' m (Y.map α (SimplexHom.id m) y))
            have hc : Y.map (SimplexHom.comp α (SimplexHom.oplus f g)) (SimplexHom.id m) y =
                Y.map (SimplexHom.oplus f g) (SimplexHom.id m) (Y.map α (SimplexHom.id m) y) :=
              Y.map_comp α (SimplexHom.oplus f g) (SimplexHom.id m) (SimplexHom.id m) y
            rw [hc]
            exact G.naturality f g (SimplexHom.id m) (Y.map α (SimplexHom.id m) y) }
      naturality := fun {n₀ n₁ m₀ m₁} f₁ f₂ y => by
        congr
        funext k l α
        change G.app k l m₀ (Y.map α (SimplexHom.id m₀) (Y.map f₁ f₂ y)) =
          Z.map (SimplexHom.id k) (SimplexHom.id l) f₂
            (G.app k l m₁ (Y.map (SimplexHom.comp f₁ α) (SimplexHom.id m₁) y))
        have hy1 : Y.map α (SimplexHom.id m₀) (Y.map f₁ f₂ y) =
            Y.map (SimplexHom.comp f₁ α) (SimplexHom.comp f₂ (SimplexHom.id m₀)) y :=
          (Y.map_comp f₁ α f₂ (SimplexHom.id m₀) y).symm
        have hy2 : Y.map (SimplexHom.id (k + l + 1)) f₂ (Y.map (SimplexHom.comp f₁ α) (SimplexHom.id m₁) y) =
            Y.map (SimplexHom.comp (SimplexHom.comp f₁ α) (SimplexHom.id (k + l + 1)))
              (SimplexHom.comp (SimplexHom.id m₁) f₂) y :=
          (Y.map_comp (SimplexHom.comp f₁ α) (SimplexHom.id (k + l + 1)) (SimplexHom.id m₁) f₂ y).symm
        have hy : Y.map α (SimplexHom.id m₀) (Y.map f₁ f₂ y) =
            Y.map (SimplexHom.id (k + l + 1)) f₂ (Y.map (SimplexHom.comp f₁ α) (SimplexHom.id m₁) y) := by
          rw [hy1, hy2]
          rfl
        rw [hy]
        have hoplus : SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l) =
            SimplexHom.id (k + l + 1) := oplus_id_left_right k l
        have hnat := G.naturality (SimplexHom.id k) (SimplexHom.id l) f₂
          (Y.map (SimplexHom.comp f₁ α) (SimplexHom.id m₁) y)
        rw [← hoplus]
        exact hnat }
  left_inv F := by
    apply bssetHom_ext
    intro n m y
    apply bssetHom_ext
    intro k l α
    have hn := F.naturality α (SimplexHom.id m) y
    change (F.app (k + l + 1) m (Y.map α (SimplexHom.id m) y)).app k l (SimplexHom.id (k + l + 1)) =
      (F.app n m y).app k l α
    rw [hn]
    change Z.map (SimplexHom.id k) (SimplexHom.id l) (SimplexHom.id m)
        ((F.app n m y).app k l α) = (F.app n m y).app k l α
    exact Z.map_id k l m _
  right_inv G := by
    apply tssetHom_ext
    intro k l m y
    exact congrArg (G.app k l m) (Y.map_id (k + l + 1) m y)

private def adjCotrigonal (X : SSet) (Z : TSSet) :
    SSetHom X (cotrigonal Z) ≃ TSSetHom (oplus3Star X) Z where
  toFun F :=
    { app := fun k l m x =>
        (F.app (k + l + 1 + m + 1) x).app k l m (SimplexHom.id (k + l + 1 + m + 1))
      naturality := fun {k k' l l' m m'} f g h x => by
        have hn := F.naturality (SimplexHom.oplus (SimplexHom.oplus f g) h) x
        change (F.app (k + l + 1 + m + 1)
            (X.map (SimplexHom.oplus (SimplexHom.oplus f g) h) x)).app k l m
            (SimplexHom.id (k + l + 1 + m + 1)) =
          Z.map f g h ((F.app (k' + l' + 1 + m' + 1) x).app k' l' m'
            (SimplexHom.id (k' + l' + 1 + m' + 1)))
        rw [hn]
        exact (F.app (k' + l' + 1 + m' + 1) x).naturality f g h
          (SimplexHom.id (k' + l' + 1 + m' + 1)) }
  invFun G :=
    { app := fun n x =>
        { app := fun k l m α => G.app k l m (X.map α x)
          naturality := fun {k k' l l' m m'} f g h α => by
            let α₀ : SimplexHom (k' + l' + 1 + m' + 1) n := α
            change G.app k l m
                (X.map (SimplexHom.comp α₀ (SimplexHom.oplus (SimplexHom.oplus f g) h)) x) =
              Z.map f g h (G.app k' l' m' (X.map α₀ x))
            rw [X.map_comp]
            exact G.naturality f g h (X.map α₀ x) }
      naturality := fun {n₀ n₁} f x => by
        congr
        funext k l m α
        exact congrArg (fun u => G.app k l m u) (X.map_comp f α x).symm }
  left_inv F := by
    apply ssetHom_ext
    intro n x
    apply tssetHom_ext
    intro k l m α
    have hn := F.naturality α x
    change (F.app (k + l + 1 + m + 1) (X.map α x)).app k l m
        (SimplexHom.id (k + l + 1 + m + 1)) = (F.app n x).app k l m α
    rw [hn]
    rfl
  right_inv G := by
    apply tssetHom_ext
    intro k l m x
    exact congrArg (G.app k l m) (X.map_id (k + l + 1 + m + 1) x)

private def isoSCodiagonalCotrigonal (Z : TSSet) :
    SSetIso (codiagonal (sCodiagonal Z)) (cotrigonal Z) where
  toHom :=
    { app := fun n Φ =>
        { app := fun k l m α =>
            (Φ.app k (l + m + 1) (SimplexHom.comp α (oplusAssocInv k l m))).app l m
              (SimplexHom.id (l + m + 1))
          naturality := fun {k k' l l' m m'} f g h α => by
            let α₀ : SimplexHom (k' + l' + 1 + m' + 1) n := α
            let α' := SimplexHom.comp α₀ (oplusAssocInv k' l' m')
            have hn1 := Φ.naturality f (SimplexHom.oplus g h) α'
            have hcomp1 : SimplexHom.comp (oplusAssoc k' l' m')
                (SimplexHom.comp (SimplexHom.oplus (SimplexHom.oplus f g) h)
                  (oplusAssocInv k l m)) =
                SimplexHom.oplus f (SimplexHom.oplus g h) := by
              rw [simplex_comp_assoc, ← oplusAssoc_natural f g h, ← simplex_comp_assoc,
                oplusAssocInv_assoc, simplex_comp_id]
            have hidx : SimplexHom.comp (SimplexHom.comp α₀ (SimplexHom.oplus (SimplexHom.oplus f g) h))
                (oplusAssocInv k l m) =
                SimplexHom.comp α' (SimplexHom.oplus f (SimplexHom.oplus g h)) := by
              dsimp only [α']
              have h2 : SimplexHom.comp (oplusAssocInv k' l' m')
                  (SimplexHom.comp (oplusAssoc k' l' m')
                    (SimplexHom.comp (SimplexHom.oplus (SimplexHom.oplus f g) h)
                      (oplusAssocInv k l m))) =
                  SimplexHom.comp (SimplexHom.oplus (SimplexHom.oplus f g) h)
                    (oplusAssocInv k l m) := by
                rw [simplex_comp_assoc, oplusAssoc_inv, simplex_id_comp]
              rw [hcomp1] at h2
              exact congrArg (SimplexHom.comp α₀) h2.symm
            change ((Φ.app k (l + m + 1)
                (SimplexHom.comp (SimplexHom.comp α₀ (SimplexHom.oplus (SimplexHom.oplus f g) h))
                  (oplusAssocInv k l m))).app l m (SimplexHom.id (l + m + 1))) =
              Z.map f g h ((Φ.app k' (l' + m' + 1) α').app l' m' (SimplexHom.id (l' + m' + 1)))
            rw [hidx]
            change ((Φ.app k (l + m + 1) ((oplusStar (standardSimplex n)).map f
                (SimplexHom.oplus g h) α')).app l m (SimplexHom.id (l + m + 1))) = _
            rw [hn1]
            have hnat := (Φ.app k' (l' + m' + 1) α').naturality g h (SimplexHom.id (l' + m' + 1))
            change (Φ.app k' (l' + m' + 1) α').app l m (SimplexHom.oplus g h) =
                Z.map (SimplexHom.id k') g h
                  ((Φ.app k' (l' + m' + 1) α').app l' m' (SimplexHom.id (l' + m' + 1))) at hnat
            change Z.map f (SimplexHom.id l) (SimplexHom.id m)
                ((Φ.app k' (l' + m' + 1) α').app l m (SimplexHom.oplus g h)) = _
            rw [hnat]
            exact (Z.map_comp (SimplexHom.id k') f g (SimplexHom.id l) h (SimplexHom.id m) _).symm }
      naturality := fun _ _ => rfl }
  invHom :=
    { app := fun n Ψ =>
        { app := fun k r β =>
            let β₀ : SimplexHom (k + r + 1) n := β
            { app := fun l m γ =>
                let γ₀ : SimplexHom (l + m + 1) r := γ
                Ψ.app k l m (SimplexHom.comp β₀
                  (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) γ₀) (oplusAssoc k l m)))
              naturality := fun {l l' m m'} g h γ => by
                let γ₀ : SimplexHom (l' + m' + 1) r := γ
                have h1 : SimplexHom.oplus (SimplexHom.id k)
                    (SimplexHom.comp γ₀ (SimplexHom.oplus g h)) =
                    SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) γ₀)
                      (SimplexHom.oplus (SimplexHom.id k) (SimplexHom.oplus g h)) :=
                  oplus_comp_both (SimplexHom.id k) (SimplexHom.id k) γ₀ (SimplexHom.oplus g h)
                have hc : SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k)
                      (SimplexHom.comp γ₀ (SimplexHom.oplus g h))) (oplusAssoc k l m) =
                    SimplexHom.comp (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) γ₀)
                      (oplusAssoc k l' m'))
                      (SimplexHom.oplus (SimplexHom.oplus (SimplexHom.id k) g) h) := by
                  rw [h1, ← simplex_comp_assoc, oplusAssoc_natural, simplex_comp_assoc]
                change Ψ.app k l m (SimplexHom.comp β₀
                    (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k)
                      (SimplexHom.comp γ₀ (SimplexHom.oplus g h))) (oplusAssoc k l m))) =
                  Z.map (SimplexHom.id k) g h (Ψ.app k l' m' (SimplexHom.comp β₀
                    (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) γ₀)
                      (oplusAssoc k l' m'))))
                rw [hc, simplex_comp_assoc]
                exact Ψ.naturality (SimplexHom.id k) g h _ }
          naturality := fun {k k' r r'} f₀ f₁ β => by
            apply bssetHom_ext
            intro l m γ
            let β₀ : SimplexHom (k' + r' + 1) n := β
            let γ₀ : SimplexHom (l + m + 1) r := γ
            have h1 : SimplexHom.comp (SimplexHom.oplus f₀ f₁)
                (SimplexHom.oplus (SimplexHom.id k) γ₀) =
                SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k') (SimplexHom.comp f₁ γ₀))
                  (SimplexHom.oplus f₀ (SimplexHom.oplus (SimplexHom.id l) (SimplexHom.id m))) := by
              rw [← oplus_comp_both, ← oplus_comp_both, oplus_id_left_right, simplex_comp_id]
              rfl
            have hc : SimplexHom.comp (SimplexHom.comp β₀ (SimplexHom.oplus f₀ f₁))
                  (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) γ₀) (oplusAssoc k l m)) =
                SimplexHom.comp (SimplexHom.comp β₀ (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k')
                  (SimplexHom.comp f₁ γ₀)) (oplusAssoc k' l m)))
                  (SimplexHom.oplus (SimplexHom.oplus f₀ (SimplexHom.id l)) (SimplexHom.id m)) := by
              rw [← simplex_comp_assoc β₀, simplex_comp_assoc (SimplexHom.oplus f₀ f₁), h1,
                ← simplex_comp_assoc (SimplexHom.oplus (SimplexHom.id k') _),
                oplusAssoc_natural f₀ (SimplexHom.id l) (SimplexHom.id m)]
              rfl
            change Ψ.app k l m (SimplexHom.comp (SimplexHom.comp β₀ (SimplexHom.oplus f₀ f₁))
                (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) γ₀) (oplusAssoc k l m))) =
              Z.map f₀ (SimplexHom.id l) (SimplexHom.id m)
                (Ψ.app k' l m (SimplexHom.comp β₀
                  (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k') (SimplexHom.comp f₁ γ₀))
                    (oplusAssoc k' l m))))
            rw [hc]
            exact Ψ.naturality f₀ (SimplexHom.id l) (SimplexHom.id m) _ }
      naturality := fun _ _ => rfl }
  left_inv n Φ := by
    apply bssetHom_ext
    intro k r β
    apply bssetHom_ext
    intro l m γ
    let Φ₀ : BSSetHom (oplusStar (standardSimplex n)) (sCodiagonal Z) := Φ
    let β₀ : SimplexHom (k + r + 1) n := β
    let γ₀ : SimplexHom (l + m + 1) r := γ
    have hn := Φ₀.naturality (SimplexHom.id k) γ₀ β₀
    have hidx : SimplexHom.comp (SimplexHom.comp β₀
        (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) γ₀) (oplusAssoc k l m)))
        (oplusAssocInv k l m) = SimplexHom.comp β₀ (SimplexHom.oplus (SimplexHom.id k) γ₀) := by
      rw [← simplex_comp_assoc β₀, ← simplex_comp_assoc ((SimplexHom.id k).oplus γ₀),
        oplusAssocInv_assoc, simplex_comp_id]
    change ((Φ₀.app k (l + m + 1) (SimplexHom.comp (SimplexHom.comp β₀
        (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) γ₀) (oplusAssoc k l m)))
        (oplusAssocInv k l m))).app l m (SimplexHom.id (l + m + 1))) = (Φ₀.app k r β₀).app l m γ₀
    rw [hidx]
    change ((Φ.app k (l + m + 1) ((oplusStar (standardSimplex n)).map (SimplexHom.id k) γ₀ β₀)).app
        l m (SimplexHom.id (l + m + 1))) = _
    rw [hn]
    change Z.map (SimplexHom.id k) (SimplexHom.id l) (SimplexHom.id m) ((Φ.app k r β₀).app l m γ₀) =
      (Φ.app k r β₀).app l m γ₀
    exact Z.map_id k l m _
  right_inv n Ψ := by
    apply tssetHom_ext
    intro k l m α
    let α₀ : SimplexHom (k + l + 1 + m + 1) n := α
    have hid : SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id (l + m + 1)) =
        SimplexHom.id (k + (l + m + 1) + 1) := oplus_id_left_right k (l + m + 1)
    have hidx : SimplexHom.comp (SimplexHom.comp α₀ (oplusAssocInv k l m))
        (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id (l + m + 1)))
          (oplusAssoc k l m)) = α₀ := by
      rw [hid, simplex_id_comp, ← simplex_comp_assoc, oplusAssoc_inv, simplex_comp_id]
    exact congrArg (Ψ.app k l m) hidx

private def isoCotrigonalCodiagonalS (Z : TSSet) :
    SSetIso (cotrigonal Z) (codiagonal (codiagonalS Z)) where
  toHom :=
    { app := fun n Ψ =>
        { app := fun r m β =>
            let β₀ : SimplexHom (r + m + 1) n := β
            { app := fun k l γ =>
                let γ₀ : SimplexHom (k + l + 1) r := γ
                Ψ.app k l m (SimplexHom.comp β₀ (SimplexHom.oplus γ₀ (SimplexHom.id m)))
              naturality := fun {k k' l l'} f g γ => by
                let γ₀ : SimplexHom (k' + l' + 1) r := γ
                have hc : SimplexHom.oplus (SimplexHom.comp γ₀ (SimplexHom.oplus f g))
                      (SimplexHom.id m) =
                    SimplexHom.comp (SimplexHom.oplus γ₀ (SimplexHom.id m))
                      (SimplexHom.oplus (SimplexHom.oplus f g) (SimplexHom.id m)) :=
                  oplus_comp_both γ₀ (SimplexHom.oplus f g) (SimplexHom.id m) (SimplexHom.id m)
                change Ψ.app k l m (SimplexHom.comp β₀
                    (SimplexHom.oplus (SimplexHom.comp γ₀ (SimplexHom.oplus f g))
                      (SimplexHom.id m))) =
                  Z.map f g (SimplexHom.id m) (Ψ.app k' l' m (SimplexHom.comp β₀
                    (SimplexHom.oplus γ₀ (SimplexHom.id m))))
                rw [hc, simplex_comp_assoc]
                exact Ψ.naturality f g (SimplexHom.id m) _ }
          naturality := fun {r r' m m'} f₁ f₂ β => by
            apply bssetHom_ext
            intro k l γ
            let β₀ : SimplexHom (r' + m' + 1) n := β
            let γ₀ : SimplexHom (k + l + 1) r := γ
            have h1 : SimplexHom.comp (SimplexHom.oplus f₁ f₂)
                  (SimplexHom.oplus γ₀ (SimplexHom.id m)) =
                SimplexHom.comp (SimplexHom.oplus (SimplexHom.comp f₁ γ₀) (SimplexHom.id m'))
                  (SimplexHom.oplus (SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l)) f₂) := by
              rw [← oplus_comp_both, ← oplus_comp_both, oplus_id_left_right, simplex_comp_id]
              rfl
            have hc : SimplexHom.comp (SimplexHom.comp β₀ (SimplexHom.oplus f₁ f₂))
                  (SimplexHom.oplus γ₀ (SimplexHom.id m)) =
                SimplexHom.comp (SimplexHom.comp β₀ (SimplexHom.oplus (SimplexHom.comp f₁ γ₀)
                  (SimplexHom.id m')))
                  (SimplexHom.oplus (SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l)) f₂) := by
              rw [← simplex_comp_assoc, h1, simplex_comp_assoc]
            change Ψ.app k l m (SimplexHom.comp (SimplexHom.comp β₀ (SimplexHom.oplus f₁ f₂))
                (SimplexHom.oplus γ₀ (SimplexHom.id m))) =
              Z.map (SimplexHom.id k) (SimplexHom.id l) f₂
                (Ψ.app k l m' (SimplexHom.comp β₀
                  (SimplexHom.oplus (SimplexHom.comp f₁ γ₀) (SimplexHom.id m'))))
            rw [hc]
            exact Ψ.naturality (SimplexHom.id k) (SimplexHom.id l) f₂ _ }
      naturality := fun _ _ => rfl }
  invHom :=
    { app := fun n Φ =>
        { app := fun k l m α => (Φ.app (k + l + 1) m α).app k l (SimplexHom.id (k + l + 1))
          naturality := fun {k k' l l' m m'} f g h α => by
            have hn := Φ.naturality (SimplexHom.oplus f g) h α
            change (Φ.app (k + l + 1) m
                (SimplexHom.comp α (SimplexHom.oplus (SimplexHom.oplus f g) h))).app k l
                (SimplexHom.id (k + l + 1)) =
              Z.map f g h ((Φ.app (k' + l' + 1) m' α).app k' l' (SimplexHom.id (k' + l' + 1)))
            change (Φ.app (k + l + 1) m
                ((oplusStar (standardSimplex n)).map (SimplexHom.oplus f g) h α)).app k l
                (SimplexHom.id (k + l + 1)) = _
            rw [hn]
            have hnat := (Φ.app (k' + l' + 1) m' α).naturality f g (SimplexHom.id (k' + l' + 1))
            change (Φ.app (k' + l' + 1) m' α).app k l (SimplexHom.oplus f g) =
                Z.map f g (SimplexHom.id m')
                  ((Φ.app (k' + l' + 1) m' α).app k' l' (SimplexHom.id (k' + l' + 1))) at hnat
            change Z.map (SimplexHom.id k) (SimplexHom.id l) h
                ((Φ.app (k' + l' + 1) m' α).app k l (SimplexHom.oplus f g)) = _
            rw [hnat]
            exact (Z.map_comp f (SimplexHom.id k) g (SimplexHom.id l) (SimplexHom.id m') h _).symm }
      naturality := fun _ _ => rfl }
  left_inv n Ψ := by
    apply tssetHom_ext
    intro k l m α
    let α₀ : SimplexHom (k + l + 1 + m + 1) n := α
    have hid : SimplexHom.oplus (SimplexHom.id (k + l + 1)) (SimplexHom.id m) =
        SimplexHom.id (k + l + 1 + m + 1) := oplus_id_left_right (k + l + 1) m
    change Ψ.app k l m (SimplexHom.comp α₀
        (SimplexHom.oplus (SimplexHom.id (k + l + 1)) (SimplexHom.id m))) = Ψ.app k l m α₀
    rw [hid, simplex_comp_id]
  right_inv n Φ := by
    apply bssetHom_ext
    intro r m β
    apply bssetHom_ext
    intro k l γ
    let β₀ : SimplexHom (r + m + 1) n := β
    let γ₀ : SimplexHom (k + l + 1) r := γ
    have hn := Φ.naturality γ₀ (SimplexHom.id m) β₀
    change ((Φ.app (k + l + 1) m (SimplexHom.comp β₀ (SimplexHom.oplus γ₀ (SimplexHom.id m)))).app
        k l (SimplexHom.id (k + l + 1))) = (Φ.app r m β₀).app k l γ₀
    change ((Φ.app (k + l + 1) m ((oplusStar (standardSimplex n)).map γ₀ (SimplexHom.id m) β₀)).app
        k l (SimplexHom.id (k + l + 1))) = _
    rw [hn]
    change Z.map (SimplexHom.id k) (SimplexHom.id l) (SimplexHom.id m) ((Φ.app r m β₀).app k l γ₀) =
      (Φ.app r m β₀).app k l γ₀
    exact Z.map_id k l m _

section Distinction

private def yWitness : BSSet := oplusStar (standardSimplex 1)

private def diagEquivFin5 : (naiveDiag yWitness).obj 1 ≃ Fin 5 where
  toFun f :=
    ⟨(f.toFun 0).val + (f.toFun 1).val + (f.toFun 2).val + (f.toFun 3).val, by
      have h0 := (f.toFun 0).isLt
      have h1 := (f.toFun 1).isLt
      have h2 := (f.toFun 2).isLt
      have h3 := (f.toFun 3).isLt
      omega⟩
  invFun c :=
    { toFun := fun i => ⟨if i.val < 4 - c.val then 0 else 1, by split_ifs <;> omega⟩
      monotone' := fun i j hij => by
        change (if i.val < 4 - c.val then 0 else 1) ≤ (if j.val < 4 - c.val then 0 else 1)
        split_ifs with hi hj hj <;> omega }
  left_inv f := by
    apply simplex_ext
    intro i
    let a0 := (f.toFun 0).val
    let a1 := (f.toFun 1).val
    let a2 := (f.toFun 2).val
    let a3 := (f.toFun 3).val
    have h01 : a0 ≤ a1 := f.monotone' 0 1 (by decide)
    have h12 : a1 ≤ a2 := f.monotone' 1 2 (by decide)
    have h23 : a2 ≤ a3 := f.monotone' 2 3 (by decide)
    have b0 : a0 < 2 := (f.toFun 0).isLt
    have b1 : a1 < 2 := (f.toFun 1).isLt
    have b2 : a2 < 2 := (f.toFun 2).isLt
    have b3 : a3 < 2 := (f.toFun 3).isLt
    rcases i with ⟨v, hv⟩
    apply Fin.ext
    dsimp only
    match v with
    | 0 => change (if 0 < 4 - (a0 + a1 + a2 + a3) then 0 else 1) = a0; split_ifs <;> omega
    | 1 => change (if 1 < 4 - (a0 + a1 + a2 + a3) then 0 else 1) = a1; split_ifs <;> omega
    | 2 => change (if 2 < 4 - (a0 + a1 + a2 + a3) then 0 else 1) = a2; split_ifs <;> omega
    | 3 => change (if 3 < 4 - (a0 + a1 + a2 + a3) then 0 else 1) = a3; split_ifs <;> omega
    | _ + 4 => omega
  right_inv c := by
    ext
    simp only
    rcases c with ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | n + 5 => omega

private def phiConst0 : (codiagonal yWitness).obj 1 where
  app k l _ :=
    { toFun := fun _ => 0
      monotone' := fun _ _ _ => Fin.zero_le 0 }
  naturality f g _ := by
    apply simplex_ext
    intro i
    rfl

private def phiConst1 : (codiagonal yWitness).obj 1 where
  app k l _ :=
    { toFun := fun _ => 1
      monotone' := fun _ _ _ => Nat.le_refl 1 }
  naturality f g _ := by
    apply simplex_ext
    intro i
    rfl

private def phiId : (codiagonal yWitness).obj 1 where
  app _ _ α := α
  naturality _ _ _ := rfl

private def phiLeftZero : (codiagonal yWitness).obj 1 where
  app k l α :=
    { toFun := fun i => if i.val < k + 1 then 0 else α.toFun i
      monotone' := fun i j hij => by
        change (if i.val < k + 1 then (0 : Fin 2) else α.toFun i) ≤
          (if j.val < k + 1 then (0 : Fin 2) else α.toFun j)
        split_ifs with hi hj hj
        · exact Nat.le_refl 0
        · exact Fin.zero_le _
        · exfalso; exact hi (Nat.lt_of_le_of_lt hij hj)
        · exact α.monotone' i j hij }
  naturality {k k' l l'} f g α := by
    apply simplex_ext
    intro i
    dsimp only [yWitness, oplusStar, standardSimplex, SimplexHom.comp, SimplexHom.oplus]
    by_cases hi : i.val < k + 1
    · have hf : (f.toFun ⟨i.val, hi⟩).val < k' + 1 := (f.toFun ⟨i.val, hi⟩).isLt
      simp only [if_pos hi, dif_pos hi, if_pos hf]
    · have hg : ¬ (k' + 1 + (g.toFun ⟨i.val - (k + 1), by omega⟩).val < k' + 1) := by omega
      simp only [if_neg hi, dif_neg hi, if_neg hg]

private def phiRightOne : (codiagonal yWitness).obj 1 where
  app k l α :=
    { toFun := fun i => if i.val < k + 1 then α.toFun i else 1
      monotone' := fun i j hij => by
        change (if i.val < k + 1 then α.toFun i else (1 : Fin 2)) ≤
          (if j.val < k + 1 then α.toFun j else (1 : Fin 2))
        split_ifs with hi hj hj
        · exact α.monotone' i j hij
        · exact Fin.le_last _
        · exfalso; exact hi (Nat.lt_of_le_of_lt hij hj)
        · exact Nat.le_refl 1 }
  naturality {k k' l l'} f g α := by
    apply simplex_ext
    intro i
    dsimp only [yWitness, oplusStar, standardSimplex, SimplexHom.comp, SimplexHom.oplus]
    by_cases hi : i.val < k + 1
    · have hf : (f.toFun ⟨i.val, hi⟩).val < k' + 1 := (f.toFun ⟨i.val, hi⟩).isLt
      simp only [if_pos hi, dif_pos hi, if_pos hf]
    · have hg : ¬ (k' + 1 + (g.toFun ⟨i.val - (k + 1), by omega⟩).val < k' + 1) := by omega
      simp only [if_neg hi, dif_neg hi, if_neg hg]

private def phiSplit : (codiagonal yWitness).obj 1 where
  app k l _ :=
    { toFun := fun i => if i.val < k + 1 then 0 else 1
      monotone' := fun i j hij => by
        change (if i.val < k + 1 then (0 : Fin 2) else 1) ≤
          (if j.val < k + 1 then (0 : Fin 2) else 1)
        split_ifs with hi hj hj
        · exact Nat.le_refl 0
        · exact Fin.zero_le 1
        · exfalso; exact hi (Nat.lt_of_le_of_lt hij hj)
        · exact Nat.le_refl 1 }
  naturality {k k' l l'} f g _ := by
    apply simplex_ext
    intro i
    dsimp only [yWitness, oplusStar, standardSimplex, SimplexHom.comp, SimplexHom.oplus]
    by_cases hi : i.val < k + 1
    · have hf : (f.toFun ⟨i.val, hi⟩).val < k' + 1 := (f.toFun ⟨i.val, hi⟩).isLt
      simp only [if_pos hi, dif_pos hi, if_pos hf]
    · have hg : ¬ (k' + 1 + (g.toFun ⟨i.val - (k + 1), by omega⟩).val < k' + 1) := by omega
      simp only [if_neg hi, dif_neg hi, if_neg hg]

private def sixElts : Fin 6 → (codiagonal yWitness).obj 1
  | 0 => phiConst0
  | 1 => phiConst1
  | 2 => phiId
  | 3 => phiLeftZero
  | 4 => phiRightOne
  | 5 => phiSplit

private def alpha00 : SimplexHom 1 1 where
  toFun _ := 0
  monotone' _ _ _ := Nat.le_refl 0

private def alpha01 : SimplexHom 1 1 where
  toFun i := if i.val < 1 then 0 else 1
  monotone' i j hij := by
    change (if i.val < 1 then (0 : Fin 2) else 1) ≤ (if j.val < 1 then (0 : Fin 2) else 1)
    split_ifs <;> omega

private def alpha11 : SimplexHom 1 1 where
  toFun _ := 1
  monotone' _ _ _ := Nat.le_refl 1

private def sig (φ : (codiagonal yWitness).obj 1) :
    Nat × Nat × Nat × Nat × Nat × Nat :=
  (((φ.app 0 0 alpha00).toFun 0).val, ((φ.app 0 0 alpha00).toFun 1).val,
   ((φ.app 0 0 alpha01).toFun 0).val, ((φ.app 0 0 alpha01).toFun 1).val,
   ((φ.app 0 0 alpha11).toFun 0).val, ((φ.app 0 0 alpha11).toFun 1).val)

private theorem sixElts_injective : Function.Injective sixElts := by
  intro a b hab
  have hsig : sig (sixElts a) = sig (sixElts b) := congrArg sig hab
  rcases a with ⟨va, hva⟩
  rcases b with ⟨vb, hvb⟩
  match va, vb with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 2, 2 => rfl
  | 3, 3 => rfl
  | 4, 4 => rfl
  | 5, 5 => rfl
  | n + 6, _ => omega
  | _, n + 6 => omega
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 =>
    cases hsig

end Distinction

theorem main_proof :
    (∀ (X : SSet) (Y : BSSet),
      Nonempty (SSetHom X (codiagonal Y) ≃ BSSetHom (oplusStar X) Y)) ∧
    (∀ (Y : BSSet) (Z : TSSet),
      Nonempty (BSSetHom Y (sCodiagonal Z) ≃ TSSetHom (sOplusStar Y) Z)) ∧
    (∀ (Y : BSSet) (Z : TSSet),
      Nonempty (BSSetHom Y (codiagonalS Z) ≃ TSSetHom (oplusSStar Y) Z)) ∧
    (∀ (X : SSet) (Z : TSSet),
      Nonempty (SSetHom X (cotrigonal Z) ≃ TSSetHom (oplus3Star X) Z)) ∧
    (∀ (Z : TSSet),
      Nonempty (SSetIso (codiagonal (sCodiagonal Z)) (cotrigonal Z)) ∧
      Nonempty (SSetIso (cotrigonal Z) (codiagonal (codiagonalS Z)))) ∧
    (∃ (Y : BSSet),
      Nonempty ((naiveDiag Y).obj 1 ≃ Fin 5) ∧
      ∃ f : Fin 6 → (codiagonal Y).obj 1, Function.Injective f) :=
  ⟨fun X Y => ⟨adjCodiagonal X Y⟩,
   fun Y Z => ⟨adjSCodiagonal Y Z⟩,
   fun Y Z => ⟨adjCodiagonalS Y Z⟩,
   fun X Z => ⟨adjCotrigonal X Z⟩,
   fun Z => ⟨⟨isoSCodiagonalCotrigonal Z⟩, ⟨isoCotrigonalCodiagonalS Z⟩⟩,
   ⟨yWitness, ⟨diagEquivFin5⟩, sixElts, sixElts_injective⟩⟩

end OMA.P_mo_460380

theorem OMA.solution : type_of% @OMA.S_mo_460380.main :=
  OMA.P_mo_460380.main_proof
