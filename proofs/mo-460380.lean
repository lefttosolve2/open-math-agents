import OMAStatements.S_mo_460380
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_460380.Pf

open OMA.S_mo_460380

theorem SH_ext {m n : Nat} (f g : SimplexHom m n) (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f; cases g; congr; funext i; exact h i

theorem SSetHom_ext {X Y : SSet} (f g : SSetHom X Y) (h : ∀ n x, f.app n x = g.app n x) :
    f = g := by
  cases f; cases g; congr; funext n x; exact h n x

theorem BSSetHom_ext {X Y : BSSet} (f g : BSSetHom X Y) (h : ∀ k l x, f.app k l x = g.app k l x) :
    f = g := by
  cases f; cases g; congr; funext k l x; exact h k l x

theorem TSSetHom_ext {X Y : TSSet} (f g : TSSetHom X Y)
    (h : ∀ k l m x, f.app k l m x = g.app k l m x) : f = g := by
  cases f; cases g; congr; funext k l m x; exact h k l m x

theorem oplus_lt {k k' l l' : Nat} (f : SimplexHom k k') (g : SimplexHom l l')
    (i : Fin (k + l + 1 + 1)) (hi : i.val < k + 1) :
    ((SimplexHom.oplus f g).toFun i).val = (f.toFun ⟨i.val, hi⟩).val := by
  simp only [SimplexHom.oplus, dif_pos hi]

theorem oplus_ge {k k' l l' : Nat} (f : SimplexHom k k') (g : SimplexHom l l')
    (i : Fin (k + l + 1 + 1)) (hi : k + 1 ≤ i.val) :
    ((SimplexHom.oplus f g).toFun i).val =
      k' + 1 + (g.toFun ⟨i.val - (k + 1), by have := i.isLt; omega⟩).val := by
  have hn : ¬ i.val < k + 1 := by omega
  simp only [SimplexHom.oplus, dif_neg hn]

theorem hcongr {m m' : Nat} (h : SimplexHom m m') (a b : Fin (m + 1)) (hab : a.val = b.val) :
    (h.toFun a).val = (h.toFun b).val := by
  rw [Fin.ext hab]

theorem oplus_id (k l : Nat) :
    SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l) = SimplexHom.id (k + l + 1) := by
  apply SH_ext; intro i; apply Fin.ext
  by_cases hi : i.val < k + 1
  · rw [oplus_lt _ _ _ hi]; rfl
  · rw [oplus_ge _ _ _ (by omega)]; show k + 1 + (i.val - (k + 1)) = i.val; omega

theorem oplus_comp {k k' k'' l l' l'' : Nat} (f' : SimplexHom k' k'') (f : SimplexHom k k')
    (g' : SimplexHom l' l'') (g : SimplexHom l l') :
    SimplexHom.oplus (SimplexHom.comp f' f) (SimplexHom.comp g' g) =
      SimplexHom.comp (SimplexHom.oplus f' g') (SimplexHom.oplus f g) := by
  apply SH_ext; intro i; apply Fin.ext
  show _ = ((SimplexHom.oplus f' g').toFun ((SimplexHom.oplus f g).toFun i)).val
  by_cases hi : i.val < k + 1
  · rw [oplus_lt _ _ _ hi]
    have h2 : ((SimplexHom.oplus f g).toFun i).val < k' + 1 := by
      rw [oplus_lt _ _ _ hi]; exact (f.toFun _).isLt
    rw [oplus_lt _ _ _ h2]
    show (f'.toFun (f.toFun ⟨i.val, hi⟩)).val = _
    apply hcongr; rw [oplus_lt _ _ _ hi]
  · rw [oplus_ge _ _ _ (by omega)]
    have h2 : k' + 1 ≤ ((SimplexHom.oplus f g).toFun i).val := by
      rw [oplus_ge _ _ _ (by omega)]; omega
    rw [oplus_ge _ _ _ h2]
    congr 1
    show (g'.toFun (g.toFun _)).val = _
    apply hcongr; simp only; rw [oplus_ge _ _ _ (by omega)]; omega

/-! Part A -/

def adjAF (X : SSet) (Y : BSSet) (η : SSetHom X (codiagonal Y)) : BSSetHom (oplusStar X) Y where
  app k l x := (η.app (k + l + 1) x).app k l (SimplexHom.id (k + l + 1))
  naturality {k k' l l'} f g (x : X.obj (k' + l' + 1)) := by
    show (η.app (k + l + 1) (X.map (SimplexHom.oplus f g) x)).app k l (SimplexHom.id _) = _
    rw [η.naturality]
    exact (η.app (k' + l' + 1) x).naturality f g (SimplexHom.id _)

def adjAG (X : SSet) (Y : BSSet) (ψ : BSSetHom (oplusStar X) Y) : SSetHom X (codiagonal Y) where
  app n x :=
    { app := fun k l α => ψ.app k l (X.map α x)
      naturality := fun {k k' l l'} g h (α : SimplexHom (k' + l' + 1) n) => by
        show ψ.app k l (X.map (SimplexHom.comp α (SimplexHom.oplus g h)) x) = _
        rw [X.map_comp]
        exact ψ.naturality g h (X.map α x) }
  naturality {m n} f x := by
    apply BSSetHom_ext; intro k l (α : SimplexHom (k + l + 1) m)
    show ψ.app k l (X.map α (X.map f x)) = ψ.app k l (X.map (SimplexHom.comp f α) x)
    rw [X.map_comp]

def adjA (X : SSet) (Y : BSSet) : SSetHom X (codiagonal Y) ≃ BSSetHom (oplusStar X) Y where
  toFun := adjAF X Y
  invFun := adjAG X Y
  left_inv η := by
    apply SSetHom_ext; intro n x
    apply BSSetHom_ext; intro k l (α : SimplexHom (k + l + 1) n)
    show (η.app _ (X.map α x)).app k l (SimplexHom.id _) = (η.app n x).app k l α
    rw [η.naturality]
    rfl
  right_inv ψ := by
    apply BSSetHom_ext; intro k l (x : X.obj (k + l + 1))
    show ψ.app k l (X.map (SimplexHom.id _) x) = ψ.app k l x
    rw [X.map_id]

end OMA.S_mo_460380.Pf

namespace OMA.S_mo_460380.Pf

open OMA.S_mo_460380

/-! Part B -/

def adjBF (Y : BSSet) (Z : TSSet) (η : BSSetHom Y (sCodiagonal Z)) : TSSetHom (sOplusStar Y) Z where
  app k l m y := (η.app k (l + m + 1) y).app l m (SimplexHom.id (l + m + 1))
  naturality {k k' l l' m m'} f g h (y : Y.obj k' (l' + m' + 1)) := by
    show (η.app k (l + m + 1) (Y.map f (SimplexHom.oplus g h) y)).app l m (SimplexHom.id _) = _
    rw [η.naturality]
    show Z.map f (SimplexHom.id l) (SimplexHom.id m) ((η.app k' (l' + m' + 1) y).app l m
      (SimplexHom.comp (SimplexHom.oplus g h) (SimplexHom.id _))) = _
    rw [show (η.app k' (l' + m' + 1) y).app l m
        (SimplexHom.comp (SimplexHom.oplus g h) (SimplexHom.id _)) =
        Z.map (SimplexHom.id k') g h ((η.app k' (l' + m' + 1) y).app l' m' (SimplexHom.id _)) from
        (η.app k' (l' + m' + 1) y).naturality g h (SimplexHom.id _)]
    exact (Z.map_comp (SimplexHom.id k') f g (SimplexHom.id l) h (SimplexHom.id m) _).symm

def adjBG (Y : BSSet) (Z : TSSet) (ψ : TSSetHom (sOplusStar Y) Z) : BSSetHom Y (sCodiagonal Z) where
  app k n y :=
    { app := fun l m α => ψ.app k l m (Y.map (SimplexHom.id k) α y)
      naturality := fun {l l' m m'} g h (α : SimplexHom (l' + m' + 1) n) => by
        exact (congrArg (ψ.app k l m) (Y.map_comp (SimplexHom.id k) (SimplexHom.id k) α
          (SimplexHom.oplus g h) y)).trans
          (ψ.naturality (SimplexHom.id k) g h (Y.map (SimplexHom.id k) α y)) }
  naturality {k₀ k₁ n₀ n₁} f₀ f₁ y := by
    apply BSSetHom_ext; intro l m (α : SimplexHom (l + m + 1) n₀)
    show ψ.app k₀ l m (Y.map (SimplexHom.id k₀) α (Y.map f₀ f₁ y)) =
      Z.map f₀ (SimplexHom.id l) (SimplexHom.id m)
        (ψ.app k₁ l m (Y.map (SimplexHom.id k₁) (SimplexHom.comp f₁ α) y))
    refine Eq.trans ?_ (ψ.naturality f₀ (SimplexHom.id l) (SimplexHom.id m)
      (Y.map (SimplexHom.id k₁) (SimplexHom.comp f₁ α) y))
    apply congrArg (ψ.app k₀ l m)
    show _ = Y.map f₀ (SimplexHom.oplus (SimplexHom.id l) (SimplexHom.id m))
      (Y.map (SimplexHom.id k₁) (SimplexHom.comp f₁ α) y)
    rw [oplus_id]
    exact (Y.map_comp f₀ (SimplexHom.id k₀) f₁ α y).symm.trans
      (Y.map_comp (SimplexHom.id k₁) f₀ (SimplexHom.comp f₁ α) (SimplexHom.id _) y)

def adjB (Y : BSSet) (Z : TSSet) : BSSetHom Y (sCodiagonal Z) ≃ TSSetHom (sOplusStar Y) Z where
  toFun := adjBF Y Z
  invFun := adjBG Y Z
  left_inv η := by
    apply BSSetHom_ext; intro k n y
    apply BSSetHom_ext; intro l m (α : SimplexHom (l + m + 1) n)
    have e := congrArg
      (fun (φ : BSSetHom (oplusStar (standardSimplex (l + m + 1))) (sliceLeft Z k)) =>
        φ.app l m (SimplexHom.id _)) (η.naturality (SimplexHom.id k) α y)
    exact e.trans (Z.map_id k l m _)
  right_inv ψ := by
    apply TSSetHom_ext; intro k l m (y : Y.obj k (l + m + 1))
    show ψ.app k l m (Y.map (SimplexHom.id k) (SimplexHom.id _) y) = ψ.app k l m y
    rw [Y.map_id]

/-! Part C -/

def adjCF (Y : BSSet) (Z : TSSet) (η : BSSetHom Y (codiagonalS Z)) : TSSetHom (oplusSStar Y) Z where
  app k l m y := (η.app (k + l + 1) m y).app k l (SimplexHom.id (k + l + 1))
  naturality {k k' l l' m m'} f g h (y : Y.obj (k' + l' + 1) m') := by
    show (η.app (k + l + 1) m (Y.map (SimplexHom.oplus f g) h y)).app k l (SimplexHom.id _) = _
    rw [η.naturality]
    show Z.map (SimplexHom.id k) (SimplexHom.id l) h ((η.app (k' + l' + 1) m' y).app k l
      (SimplexHom.comp (SimplexHom.oplus f g) (SimplexHom.id _))) = _
    rw [show (η.app (k' + l' + 1) m' y).app k l
        (SimplexHom.comp (SimplexHom.oplus f g) (SimplexHom.id _)) =
        Z.map f g (SimplexHom.id m') ((η.app (k' + l' + 1) m' y).app k' l' (SimplexHom.id _)) from
        (η.app (k' + l' + 1) m' y).naturality f g (SimplexHom.id _)]
    exact (Z.map_comp f (SimplexHom.id k) g (SimplexHom.id l) (SimplexHom.id m') h _).symm

def adjCG (Y : BSSet) (Z : TSSet) (ψ : TSSetHom (oplusSStar Y) Z) : BSSetHom Y (codiagonalS Z) where
  app n m y :=
    { app := fun k l α => ψ.app k l m (Y.map α (SimplexHom.id m) y)
      naturality := fun {k k' l l'} g h (α : SimplexHom (k' + l' + 1) n) => by
        exact (congrArg (ψ.app k l m) (Y.map_comp α (SimplexHom.oplus g h) (SimplexHom.id m)
          (SimplexHom.id m) y)).trans
          (ψ.naturality g h (SimplexHom.id m) (Y.map α (SimplexHom.id m) y)) }
  naturality {n₀ n₁ m₀ m₁} f₁ f₂ y := by
    apply BSSetHom_ext; intro k l (α : SimplexHom (k + l + 1) n₀)
    show ψ.app k l m₀ (Y.map α (SimplexHom.id m₀) (Y.map f₁ f₂ y)) =
      Z.map (SimplexHom.id k) (SimplexHom.id l) f₂
        (ψ.app k l m₁ (Y.map (SimplexHom.comp f₁ α) (SimplexHom.id m₁) y))
    refine Eq.trans ?_ (ψ.naturality (SimplexHom.id k) (SimplexHom.id l) f₂
      (Y.map (SimplexHom.comp f₁ α) (SimplexHom.id m₁) y))
    apply congrArg (ψ.app k l m₀)
    show _ = Y.map (SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l)) f₂
      (Y.map (SimplexHom.comp f₁ α) (SimplexHom.id m₁) y)
    rw [oplus_id]
    exact (Y.map_comp f₁ α f₂ (SimplexHom.id m₀) y).symm.trans
      (Y.map_comp (SimplexHom.comp f₁ α) (SimplexHom.id _) (SimplexHom.id m₁) f₂ y)

def adjC (Y : BSSet) (Z : TSSet) : BSSetHom Y (codiagonalS Z) ≃ TSSetHom (oplusSStar Y) Z where
  toFun := adjCF Y Z
  invFun := adjCG Y Z
  left_inv η := by
    apply BSSetHom_ext; intro n m y
    apply BSSetHom_ext; intro k l (α : SimplexHom (k + l + 1) n)
    have e := congrArg
      (fun (φ : BSSetHom (oplusStar (standardSimplex (k + l + 1))) (sliceRight Z m)) =>
        φ.app k l (SimplexHom.id _)) (η.naturality α (SimplexHom.id m) y)
    exact e.trans (Z.map_id k l m _)
  right_inv ψ := by
    apply TSSetHom_ext; intro k l m (y : Y.obj (k + l + 1) m)
    show ψ.app k l m (Y.map (SimplexHom.id _) (SimplexHom.id m) y) = ψ.app k l m y
    rw [Y.map_id]

/-! Part D -/

def adjDF (X : SSet) (Z : TSSet) (η : SSetHom X (cotrigonal Z)) : TSSetHom (oplus3Star X) Z where
  app k l m x := (η.app (k + l + 1 + m + 1) x).app k l m (SimplexHom.id _)
  naturality {k k' l l' m m'} f g h (x : X.obj (k' + l' + 1 + m' + 1)) := by
    show (η.app _ (X.map (SimplexHom.oplus (SimplexHom.oplus f g) h) x)).app k l m
      (SimplexHom.id _) = _
    rw [η.naturality]
    exact (η.app _ x).naturality f g h (SimplexHom.id _)

def adjDG (X : SSet) (Z : TSSet) (ψ : TSSetHom (oplus3Star X) Z) : SSetHom X (cotrigonal Z) where
  app n x :=
    { app := fun k l m α => ψ.app k l m (X.map α x)
      naturality := fun {k k' l l' m m'} f g h (α : SimplexHom (k' + l' + 1 + m' + 1) n) => by
        show ψ.app k l m (X.map (SimplexHom.comp α
          (SimplexHom.oplus (SimplexHom.oplus f g) h)) x) = _
        rw [X.map_comp]
        exact ψ.naturality f g h (X.map α x) }
  naturality {m n} f x := by
    apply TSSetHom_ext; intro k l p (α : SimplexHom (k + l + 1 + p + 1) m)
    show ψ.app k l p (X.map α (X.map f x)) = ψ.app k l p (X.map (SimplexHom.comp f α) x)
    rw [X.map_comp]

def adjD (X : SSet) (Z : TSSet) : SSetHom X (cotrigonal Z) ≃ TSSetHom (oplus3Star X) Z where
  toFun := adjDF X Z
  invFun := adjDG X Z
  left_inv η := by
    apply SSetHom_ext; intro n x
    apply TSSetHom_ext; intro k l m (α : SimplexHom (k + l + 1 + m + 1) n)
    show (η.app _ (X.map α x)).app k l m (SimplexHom.id _) = (η.app n x).app k l m α
    rw [η.naturality]
    rfl
  right_inv ψ := by
    apply TSSetHom_ext; intro k l m (x : X.obj (k + l + 1 + m + 1))
    show ψ.app k l m (X.map (SimplexHom.id _) x) = ψ.app k l m x
    rw [X.map_id]

end OMA.S_mo_460380.Pf

namespace OMA.S_mo_460380.Pf

open OMA.S_mo_460380

theorem oplus_val {k k' l l' : Nat} (f : SimplexHom k k') (g : SimplexHom l l')
    (i : Fin (k + l + 1 + 1)) :
    ((SimplexHom.oplus f g).toFun i).val =
      if h : i.val < k + 1 then (f.toFun ⟨i.val, h⟩).val
      else k' + 1 + (g.toFun ⟨i.val - (k + 1), by have := i.isLt; omega⟩).val := by
  by_cases h : i.val < k + 1
  · rw [dif_pos h, oplus_lt _ _ _ h]
  · rw [dif_neg h, oplus_ge _ _ _ (by omega)]

theorem oplus_lt' {k k' l l' : Nat} (f : SimplexHom k k') (g : SimplexHom l l')
    (n : Nat) (hn : n < k + l + 1 + 1) (hi : n < k + 1) :
    ((SimplexHom.oplus f g).toFun ⟨n, hn⟩).val = (f.toFun ⟨n, hi⟩).val :=
  oplus_lt f g ⟨n, hn⟩ hi

theorem oplus_ge' {k k' l l' : Nat} (f : SimplexHom k k') (g : SimplexHom l l')
    (n : Nat) (hn : n < k + l + 1 + 1) (hi : k + 1 ≤ n) :
    ((SimplexHom.oplus f g).toFun ⟨n, hn⟩).val =
      k' + 1 + (g.toFun ⟨n - (k + 1), by omega⟩).val :=
  oplus_ge f g ⟨n, hn⟩ hi

def castH {a b : Nat} (h : a = b) : SimplexHom a b where
  toFun i := ⟨i.val, by have := i.isLt; omega⟩
  monotone' := fun _ _ hij => hij

def cA (k l m : Nat) : SimplexHom (k + (l + m + 1) + 1) (k + l + 1 + m + 1) := castH (by omega)
def cB (k l m : Nat) : SimplexHom (k + l + 1 + m + 1) (k + (l + m + 1) + 1) := castH (by omega)

theorem L2 {k k' l l' m m' : Nat} (f : SimplexHom k k') (g : SimplexHom l l')
    (h : SimplexHom m m') :
    SimplexHom.comp (SimplexHom.oplus (SimplexHom.oplus f g) h) (cA k l m) =
      SimplexHom.comp (cA k' l' m') (SimplexHom.oplus f (SimplexHom.oplus g h)) := by
  apply SH_ext; intro i; apply Fin.ext
  show ((SimplexHom.oplus (SimplexHom.oplus f g) h).toFun ⟨i.val, _⟩).val =
    ((SimplexHom.oplus f (SimplexHom.oplus g h)).toFun i).val
  have hi := i.isLt
  by_cases h1 : i.val < k + 1
  · simp (disch := omega) only [oplus_lt', oplus_ge', oplus_lt, oplus_ge, Fin.val_mk]
  · by_cases h2 : i.val < k + l + 1 + 1
    · simp (disch := omega) only [oplus_lt', oplus_ge', oplus_lt, oplus_ge, Fin.val_mk]
    · simp (disch := omega) only [oplus_lt', oplus_ge', oplus_lt, oplus_ge, Fin.val_mk]
      have := hcongr h ⟨i.val - (k + l + 1 + 1), by omega⟩ ⟨i.val - (k + 1) - (l + 1), by omega⟩
        (by simp only; omega)
      omega

theorem L2' {k k' l l' m m' : Nat} (f : SimplexHom k k') (g : SimplexHom l l')
    (h : SimplexHom m m') :
    SimplexHom.comp (SimplexHom.oplus f (SimplexHom.oplus g h)) (cB k l m) =
      SimplexHom.comp (cB k' l' m') (SimplexHom.oplus (SimplexHom.oplus f g) h) := by
  have := congrArg (fun δ => SimplexHom.comp (cB k' l' m') (SimplexHom.comp δ (cB k l m)))
    (L2 f g h)
  exact this.symm

end OMA.S_mo_460380.Pf

namespace OMA.S_mo_460380.Pf

open OMA.S_mo_460380

/-! Part E2: C₃ Z ≅ ∇ (∇s Z) -/

def psi2 (Z : TSSet) (n : Nat) (θ : TSSetHom (oplus3Star (standardSimplex n)) Z) :
    BSSetHom (oplusStar (standardSimplex n)) (codiagonalS Z) where
  app j m α :=
    ({ app := fun k l (β : SimplexHom (k + l + 1) j) =>
          θ.app k l m (SimplexHom.comp (α : SimplexHom (j + m + 1) n)
            (SimplexHom.oplus β (SimplexHom.id m)))
       naturality := fun {k k' l l'} g h (β : SimplexHom (k' + l' + 1) j) =>
          (congrArg (fun δ => θ.app k l m (SimplexHom.comp (α : SimplexHom (j + m + 1) n) δ))
            (oplus_comp β (SimplexHom.oplus g h) (SimplexHom.id m) (SimplexHom.id m))).trans
            (θ.naturality g h (SimplexHom.id m) (SimplexHom.comp (α : SimplexHom (j + m + 1) n)
              (SimplexHom.oplus β (SimplexHom.id m)))) } :
      BSSetHom (oplusStar (standardSimplex j)) (sliceRight Z m))
  naturality {j j' m m'} f g (α : SimplexHom (j' + m' + 1) n) := by
    apply BSSetHom_ext; intro k l (β : SimplexHom (k + l + 1) j)
    have key : SimplexHom.comp (SimplexHom.oplus f g) (SimplexHom.oplus β (SimplexHom.id m)) =
        SimplexHom.comp (SimplexHom.oplus (SimplexHom.comp f β) (SimplexHom.id m'))
          (SimplexHom.oplus (SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id l)) g) := by
      rw [oplus_id, ← oplus_comp, ← oplus_comp]
      rfl
    exact (congrArg (fun δ => θ.app k l m (SimplexHom.comp α δ)) key).trans
      (θ.naturality (SimplexHom.id k) (SimplexHom.id l) g
        (SimplexHom.comp α (SimplexHom.oplus (SimplexHom.comp f β) (SimplexHom.id m'))))

def phi2 (Z : TSSet) (n : Nat) (φ : BSSetHom (oplusStar (standardSimplex n)) (codiagonalS Z)) :
    TSSetHom (oplus3Star (standardSimplex n)) Z where
  app k l m γ := (φ.app (k + l + 1) m γ).app k l (SimplexHom.id (k + l + 1))
  naturality {k k' l l' m m'} f g h (γ : SimplexHom (k' + l' + 1 + m' + 1) n) := by
    have e1 := congrArg
      (fun (ψ' : BSSetHom (oplusStar (standardSimplex (k + l + 1))) (sliceRight Z m)) =>
        ψ'.app k l (SimplexHom.id _)) (φ.naturality (SimplexHom.oplus f g) h γ)
    refine e1.trans ?_
    have e2 := (φ.app (k' + l' + 1) m' γ).naturality f g (SimplexHom.id _)
    exact (congrArg (Z.map (SimplexHom.id k) (SimplexHom.id l) h) e2).trans
      (Z.map_comp f (SimplexHom.id k) g (SimplexHom.id l) (SimplexHom.id m') h _).symm

def iso2 (Z : TSSet) : SSetIso (cotrigonal Z) (codiagonal (codiagonalS Z)) where
  toHom :=
    { app := fun n θ => psi2 Z n θ
      naturality := fun {m n} f θ => by
        apply BSSetHom_ext; intro j p α
        apply BSSetHom_ext; intro k l β
        rfl }
  invHom :=
    { app := fun n φ => phi2 Z n φ
      naturality := fun {m n} f φ => by
        apply TSSetHom_ext; intro k l p γ
        rfl }
  left_inv n θ := by
    apply TSSetHom_ext; intro k l m (γ : SimplexHom (k + l + 1 + m + 1) n)
    show θ.app k l m (SimplexHom.comp γ
      (SimplexHom.oplus (SimplexHom.id (k + l + 1)) (SimplexHom.id m))) = θ.app k l m γ
    rw [oplus_id]
    rfl
  right_inv n φ := by
    apply BSSetHom_ext; intro j m (α : SimplexHom (j + m + 1) n)
    apply BSSetHom_ext; intro k l (β : SimplexHom (k + l + 1) j)
    have e := congrArg
      (fun (ψ' : BSSetHom (oplusStar (standardSimplex (k + l + 1))) (sliceRight Z m)) =>
        ψ'.app k l (SimplexHom.id _)) (φ.naturality β (SimplexHom.id m) α)
    exact e.trans (Z.map_id k l m _)

/-! Part E1: ∇ (s∇ Z) ≅ C₃ Z -/

def phi1 (Z : TSSet) (n : Nat) (φ : BSSetHom (oplusStar (standardSimplex n)) (sCodiagonal Z)) :
    TSSetHom (oplus3Star (standardSimplex n)) Z where
  app k l m γ := (φ.app k (l + m + 1)
    (SimplexHom.comp (γ : SimplexHom (k + l + 1 + m + 1) n) (cA k l m))).app l m
    (SimplexHom.id (l + m + 1))
  naturality {k k' l l' m m'} f g h (γ : SimplexHom (k' + l' + 1 + m' + 1) n) := by
    have hA : SimplexHom.comp (SimplexHom.comp γ (SimplexHom.oplus (SimplexHom.oplus f g) h))
        (cA k l m) = SimplexHom.comp (SimplexHom.comp γ (cA k' l' m'))
          (SimplexHom.oplus f (SimplexHom.oplus g h)) :=
      congrArg (SimplexHom.comp γ) (L2 f g h)
    have e1 := congrArg
      (fun (ψ' : BSSetHom (oplusStar (standardSimplex (l + m + 1))) (sliceLeft Z k)) =>
        ψ'.app l m (SimplexHom.id _))
      ((congrArg (φ.app k (l + m + 1)) hA).trans
        (φ.naturality f (SimplexHom.oplus g h) (SimplexHom.comp γ (cA k' l' m'))))
    refine e1.trans ?_
    have e2 := (φ.app k' (l' + m' + 1) (SimplexHom.comp γ (cA k' l' m'))).naturality g h
      (SimplexHom.id _)
    exact (congrArg (Z.map f (SimplexHom.id l) (SimplexHom.id m)) e2).trans
      (Z.map_comp (SimplexHom.id k') f g (SimplexHom.id l) h (SimplexHom.id m) _).symm

def psi1 (Z : TSSet) (n : Nat) (θ : TSSetHom (oplus3Star (standardSimplex n)) Z) :
    BSSetHom (oplusStar (standardSimplex n)) (sCodiagonal Z) where
  app k j α :=
    ({ app := fun l m (β : SimplexHom (l + m + 1) j) =>
          θ.app k l m (SimplexHom.comp (α : SimplexHom (k + j + 1) n)
            (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) β) (cB k l m)))
       naturality := fun {l l' m m'} g h (β : SimplexHom (l' + m' + 1) j) => by
          have key : SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k)
              (SimplexHom.comp β (SimplexHom.oplus g h))) (cB k l m) =
              SimplexHom.comp (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) β)
                (cB k l' m')) (SimplexHom.oplus (SimplexHom.oplus (SimplexHom.id k) g) h) := by
            rw [show SimplexHom.oplus (SimplexHom.id k) (SimplexHom.comp β (SimplexHom.oplus g h))
                = SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) β)
                  (SimplexHom.oplus (SimplexHom.id k) (SimplexHom.oplus g h)) from
                oplus_comp (SimplexHom.id k) (SimplexHom.id k) β (SimplexHom.oplus g h)]
            exact congrArg (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) β))
              (L2' (SimplexHom.id k) g h)
          exact (congrArg (fun δ => θ.app k l m (SimplexHom.comp
            (α : SimplexHom (k + j + 1) n) δ)) key).trans
            (θ.naturality (SimplexHom.id k) g h (SimplexHom.comp (α : SimplexHom (k + j + 1) n)
              (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) β) (cB k l' m')))) } :
      BSSetHom (oplusStar (standardSimplex j)) (sliceLeft Z k))
  naturality {k k' j j'} f g (α : SimplexHom (k' + j' + 1) n) := by
    apply BSSetHom_ext; intro l m (β : SimplexHom (l + m + 1) j)
    have e1 : SimplexHom.comp (SimplexHom.oplus f g)
        (SimplexHom.oplus (SimplexHom.id k) β) =
        SimplexHom.oplus f (SimplexHom.comp g β) := (oplus_comp f (SimplexHom.id k) g β).symm
    have e2 : SimplexHom.comp (cB k' l m)
        (SimplexHom.oplus (SimplexHom.oplus f (SimplexHom.id l)) (SimplexHom.id m)) =
        SimplexHom.comp (SimplexHom.oplus f (SimplexHom.id (l + m + 1))) (cB k l m) := by
      have := L2' f (SimplexHom.id l) (SimplexHom.id m)
      rw [oplus_id] at this
      exact this.symm
    have e3 : SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k') (SimplexHom.comp g β))
        (SimplexHom.oplus f (SimplexHom.id (l + m + 1))) =
        SimplexHom.oplus f (SimplexHom.comp g β) :=
      (oplus_comp (SimplexHom.id k') f (SimplexHom.comp g β) (SimplexHom.id _)).symm
    have key : SimplexHom.comp (SimplexHom.oplus f g)
        (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) β) (cB k l m)) =
        SimplexHom.comp (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k')
          (SimplexHom.comp g β)) (cB k' l m))
          (SimplexHom.oplus (SimplexHom.oplus f (SimplexHom.id l)) (SimplexHom.id m)) := by
      calc SimplexHom.comp (SimplexHom.oplus f g)
            (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) β) (cB k l m))
          = SimplexHom.comp (SimplexHom.comp (SimplexHom.oplus f g)
              (SimplexHom.oplus (SimplexHom.id k) β)) (cB k l m) := rfl
        _ = SimplexHom.comp (SimplexHom.oplus f (SimplexHom.comp g β)) (cB k l m) := by rw [e1]
        _ = SimplexHom.comp (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k')
              (SimplexHom.comp g β)) (SimplexHom.oplus f (SimplexHom.id (l + m + 1))))
              (cB k l m) := by rw [e3]
        _ = SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k') (SimplexHom.comp g β))
              (SimplexHom.comp (SimplexHom.oplus f (SimplexHom.id (l + m + 1))) (cB k l m)) := rfl
        _ = _ := by rw [← e2]; rfl
    exact (congrArg (fun δ => θ.app k l m (SimplexHom.comp α δ)) key).trans
      (θ.naturality f (SimplexHom.id l) (SimplexHom.id m)
        (SimplexHom.comp α (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k')
          (SimplexHom.comp g β)) (cB k' l m))))

def iso1 (Z : TSSet) : SSetIso (codiagonal (sCodiagonal Z)) (cotrigonal Z) where
  toHom :=
    { app := fun n φ => phi1 Z n φ
      naturality := fun {m n} f φ => by
        apply TSSetHom_ext; intro k l p γ
        rfl }
  invHom :=
    { app := fun n θ => psi1 Z n θ
      naturality := fun {m n} f θ => by
        apply BSSetHom_ext; intro k j α
        apply BSSetHom_ext; intro l p β
        rfl }
  left_inv n φ := by
    apply BSSetHom_ext; intro k j (α : SimplexHom (k + j + 1) n)
    apply BSSetHom_ext; intro l m (β : SimplexHom (l + m + 1) j)
    have e := congrArg
      (fun (ψ' : BSSetHom (oplusStar (standardSimplex (l + m + 1))) (sliceLeft Z k)) =>
        ψ'.app l m (SimplexHom.id _)) (φ.naturality (SimplexHom.id k) β α)
    exact e.trans (Z.map_id k l m _)
  right_inv n θ := by
    apply TSSetHom_ext; intro k l m (γ : SimplexHom (k + l + 1 + m + 1) n)
    show θ.app k l m (SimplexHom.comp (SimplexHom.comp γ (cA k l m))
      (SimplexHom.comp (SimplexHom.oplus (SimplexHom.id k) (SimplexHom.id (l + m + 1)))
        (cB k l m))) = θ.app k l m γ
    rw [oplus_id]
    rfl

end OMA.S_mo_460380.Pf

namespace OMA.S_mo_460380.Pf

open OMA.S_mo_460380

abbrev Y1 : BSSet := oplusStar (standardSimplex 1)

theorem oplus_lt_iff {k k' l l' : Nat} (f : SimplexHom k k') (g : SimplexHom l l')
    (i : Fin (k + l + 1 + 1)) :
    ((SimplexHom.oplus f g).toFun i).val < k' + 1 ↔ i.val < k + 1 := by
  by_cases hi : i.val < k + 1
  · rw [oplus_lt _ _ _ hi]; simp only [hi, iff_true]; exact (f.toFun _).isLt
  · rw [oplus_ge _ _ _ (by omega)]; simp only [hi, iff_false]; omega

def famApp (u v : Fin 2 → Fin 2)
    (H : ∀ a b : Fin 2, a ≤ b → u a ≤ u b ∧ v a ≤ v b ∧ u a ≤ v b)
    (k l : Nat) (α : SimplexHom (k + l + 1) 1) : SimplexHom (k + l + 1) 1 where
  toFun i := if i.val < k + 1 then u (α.toFun i) else v (α.toFun i)
  monotone' i j hij := by
    have hα := α.monotone' i j hij
    have hij' : i.val ≤ j.val := hij
    by_cases hi : i.val < k + 1 <;> by_cases hj : j.val < k + 1
    · simp only [hi, hj, if_true]; exact (H _ _ hα).1
    · simp only [hi, hj, if_true, if_false]; exact (H _ _ hα).2.2
    · omega
    · simp only [hi, hj, if_false]; exact (H _ _ hα).2.1

def fam (u v : Fin 2 → Fin 2)
    (H : ∀ a b : Fin 2, a ≤ b → u a ≤ u b ∧ v a ≤ v b ∧ u a ≤ v b) : BSSetHom Y1 Y1 where
  app k l α := famApp u v H k l α
  naturality {k k' l l'} f g (α : SimplexHom (k' + l' + 1) 1) := by
    apply SH_ext; intro i
    show (if i.val < k + 1 then u (α.toFun ((SimplexHom.oplus f g).toFun i))
      else v (α.toFun ((SimplexHom.oplus f g).toFun i))) =
      (if ((SimplexHom.oplus f g).toFun i).val < k' + 1
        then u (α.toFun ((SimplexHom.oplus f g).toFun i))
        else v (α.toFun ((SimplexHom.oplus f g).toFun i)))
    simp only [oplus_lt_iff]

def c0 : Fin 2 → Fin 2 := fun _ => 0
def c1 : Fin 2 → Fin 2 := fun _ => 1
def cid : Fin 2 → Fin 2 := fun a => a

def F6 : Fin 6 → BSSetHom Y1 Y1
  | ⟨0, _⟩ => fam c0 c0 (by decide)
  | ⟨1, _⟩ => fam c1 c1 (by decide)
  | ⟨2, _⟩ => fam cid cid (by decide)
  | ⟨3, _⟩ => fam c0 cid (by decide)
  | ⟨4, _⟩ => fam cid c1 (by decide)
  | ⟨_ + 5, _⟩ => fam c0 c1 (by decide)

def z0 : SimplexHom (0 + 0 + 1) 1 := ⟨fun _ => 0, fun _ _ _ => le_refl _⟩
def z1 : SimplexHom (0 + 0 + 1) 1 := ⟨fun _ => 1, fun _ _ _ => le_refl _⟩

def sig (φ : BSSetHom Y1 Y1) : Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
  ((φ.app 0 0 z0).toFun 0, (φ.app 0 0 z0).toFun 1, (φ.app 0 0 z1).toFun 0,
    (φ.app 0 0 z1).toFun 1)

theorem sigF6 : Function.Injective (sig ∘ F6) := by decide

theorem F6_inj : Function.Injective F6 := Function.Injective.of_comp sigF6

def monoE : SimplexHom (1 + 1 + 1) 1 ≃ {f : Fin 4 → Fin 2 // ∀ i j : Fin 4, i ≤ j → f i ≤ f j} where
  toFun α := ⟨α.toFun, α.monotone'⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_mono : Fintype.card {f : Fin 4 → Fin 2 // ∀ i j : Fin 4, i ≤ j → f i ≤ f j} = 5 := by
  decide

theorem partF : ∃ (Y : BSSet),
      Nonempty ((naiveDiag Y).obj 1 ≃ Fin 5) ∧
      ∃ f : Fin 6 → (codiagonal Y).obj 1, Function.Injective f :=
  ⟨Y1, ⟨monoE.trans (Fintype.equivFinOfCardEq card_mono)⟩, F6, F6_inj⟩

end OMA.S_mo_460380.Pf

open OMA.S_mo_460380.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_460380.main :=
  ⟨fun X Y => ⟨adjA X Y⟩, fun Y Z => ⟨adjB Y Z⟩, fun Y Z => ⟨adjC Y Z⟩, fun X Z => ⟨adjD X Z⟩,
    fun Z => ⟨⟨iso1 Z⟩, ⟨iso2 Z⟩⟩, partF⟩
