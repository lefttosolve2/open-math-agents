import OMAStatements.S_mo_471381

/-!
# Counterexample to `cod : BiFib(p, q) → (A ⥤ B)` being a bifibration

We refute `OMA.S_mo_471381.main` using:
* `A = E = Fin 2` with `p = 𝟭 (Fin 2)` (trivially a Grothendieck bifibration);
* `B = Fin 3 × Fin 2` (product poset category);
* `q : DObj ⥤ B`, the Grothendieck bifibration associated to the covariant diagram
  over `Fin 3 × Fin 2` assigning `NatCat` (finite sets `Fin n`) to
  `{(0,0), (0,1), (1,0)}` and `Z2Cat` (finite sets with an involution) to
  `{(1,1), (2,0), (2,1)}`, with transition functor `LFunctor : NatCat ⥤ Z2Cat`
  (`n ↦ Fin (2*n)` with swap involution), which has right adjoint `RFunctor : Z2Cat ⥤ NatCat`.

Over `u : j ↦ (1, j)` (`j : Fin 2`), any `F ∈ BiFibHom p q` must send `0 ⟶ 1` to
a morphism that is both `q`-cartesian and `q`-cocartesian over `(1,0) ⟶ (1,1)`,
forcing `n = 0`. Yet `H : j ↦ ((0, j), 1)` and `G : j ↦ ((2, j), (1, id))` both lie
in `BiFibHom p q`, and `H ⟶ G` over `(0, _) ≤ (2, _)` cannot factor through any `F`
over `u` because `Fin 1 → Fin 0` is empty.
-/

namespace OMA.S_mo_471381.Proof

open CategoryTheory

section SmallCats

/-- Objects of `NatCat`: natural numbers representing `Fin n`. -/
structure NatCat where
  n : ℕ

structure NatHom (m k : NatCat) where
  f : Fin m.n → Fin k.n

instance : SmallCategory NatCat where
  Hom := NatHom
  id _ := ⟨id⟩
  comp g h := ⟨h.f ∘ g.f⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma NatCat.hom_ext_val {m k : NatCat} {g h : m ⟶ k}
    (hh : ∀ x, (g.f x).val = (h.f x).val) : g = h := by
  rcases g with ⟨gf⟩
  rcases h with ⟨hf⟩
  congr 1
  funext x
  exact Fin.ext (hh x)

/-- Objects of `Z2Cat`: `Fin n` equipped with an involution `σ`. -/
structure Z2Cat where
  n : ℕ
  σ : Fin n → Fin n
  inv : ∀ x, σ (σ x) = x

structure Z2Hom (X Y : Z2Cat) where
  f : Fin X.n → Fin Y.n
  equiv : ∀ x, f (X.σ x) = Y.σ (f x)

instance : SmallCategory Z2Cat where
  Hom := Z2Hom
  id X := ⟨id, fun _ => rfl⟩
  comp g h := ⟨h.f ∘ g.f, fun x => by dsimp; rw [g.equiv, h.equiv]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma Z2Cat.hom_ext_val {X Y : Z2Cat} {g h : X ⟶ Y}
    (hh : ∀ x, (g.f x).val = (h.f x).val) : g = h := by
  rcases g with ⟨gf, ge⟩
  rcases h with ⟨hf, he⟩
  congr 1
  funext x
  exact Fin.ext (hh x)

def swapFin (n : ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if i.val < n then i.val + n else i.val - n, by have := i.isLt; split_ifs <;> omega⟩

@[simp]
lemma swapFin_val (n : ℕ) (i : Fin (2 * n)) :
    (swapFin n i).val = if i.val < n then i.val + n else i.val - n := rfl

lemma swapFin_inv (n : ℕ) (i : Fin (2 * n)) : swapFin n (swapFin n i) = i := by
  ext
  have := i.isLt
  simp only [swapFin_val]
  split_ifs <;> omega

def embed0 (n : ℕ) (x : Fin n) : Fin (2 * n) :=
  ⟨x.val, by have := x.isLt; omega⟩

@[simp]
lemma embed0_val (n : ℕ) (x : Fin n) : (embed0 n x).val = x.val := rfl

def embed1 (n : ℕ) (x : Fin n) : Fin (2 * n) :=
  ⟨x.val + n, by have := x.isLt; omega⟩

@[simp]
lemma embed1_val (n : ℕ) (x : Fin n) : (embed1 n x).val = x.val + n := rfl

def lMapFun {m k : ℕ} (g : Fin m → Fin k) (i : Fin (2 * m)) : Fin (2 * k) :=
  if h : i.val < m then embed0 k (g ⟨i.val, h⟩)
  else embed1 k (g ⟨i.val - m, by have := i.isLt; omega⟩)

@[simp]
lemma lMapFun_lt {m k : ℕ} (g : Fin m → Fin k) (i : Fin (2 * m)) (h : i.val < m) :
    lMapFun g i = embed0 k (g ⟨i.val, h⟩) := dif_pos h

@[simp]
lemma lMapFun_ge {m k : ℕ} (g : Fin m → Fin k) (i : Fin (2 * m)) (h : ¬ i.val < m) :
    lMapFun g i = embed1 k (g ⟨i.val - m, by have := i.isLt; omega⟩) := dif_neg h

lemma lMapFun_equiv {m k : ℕ} (g : Fin m → Fin k) (i : Fin (2 * m)) :
    lMapFun g (swapFin m i) = swapFin k (lMapFun g i) := by
  have hi := i.isLt
  apply Fin.ext
  by_cases h : i.val < m
  · have hswap : ¬ (swapFin m i).val < m := by simp [swapFin_val, h]
    rw [lMapFun_lt g i h, lMapFun_ge g (swapFin m i) hswap]
    have heq : (⟨i.val, h⟩ : Fin m) = ⟨(swapFin m i).val - m, by omega⟩ :=
      Fin.ext (by simp [swapFin_val, h])
    simp [heq]
  · have hswap : (swapFin m i).val < m := by simp [swapFin_val, h]; omega
    rw [lMapFun_ge g i h, lMapFun_lt g (swapFin m i) hswap]
    have heq : (⟨i.val - m, by omega⟩ : Fin m) = ⟨(swapFin m i).val, hswap⟩ :=
      Fin.ext (by simp [swapFin_val, h])
    simp [heq]

/-- Free `ℤ/2`-set functor `LFunctor : NatCat ⥤ Z2Cat`. -/
def LFunctor : NatCat ⥤ Z2Cat where
  obj m := ⟨2 * m.n, swapFin m.n, swapFin_inv m.n⟩
  map {m k} (g : m ⟶ k) := ⟨lMapFun g.f, lMapFun_equiv g.f⟩
  map_id m := by
    apply Z2Cat.hom_ext_val
    intro i
    change Fin (2 * m.n) at i
    have hi := i.isLt
    dsimp [CategoryStruct.id]
    by_cases h : i.val < m.n
    · rw [lMapFun_lt _ i h]; rfl
    · rw [lMapFun_ge _ i h]; simp; omega
  map_comp {m k l} g h := by
    apply Z2Cat.hom_ext_val
    intro i
    change Fin (2 * m.n) at i
    have hi := i.isLt
    dsimp [CategoryStruct.comp]
    by_cases h1 : i.val < m.n
    · rw [lMapFun_lt g.f i h1]
      have h2 : (embed0 k.n (g.f ⟨i.val, h1⟩)).val < k.n := by
        simp [(g.f ⟨i.val, h1⟩).isLt]
      rw [lMapFun_lt h.f _ h2, lMapFun_lt (h.f ∘ g.f) i h1]
      rfl
    · rw [lMapFun_ge g.f i h1]
      have h2 : ¬ (embed1 k.n (g.f ⟨i.val - m.n, by omega⟩)).val < k.n := by
        simp
      rw [lMapFun_ge h.f _ h2, lMapFun_ge (h.f ∘ g.f) i h1]
      simp

/-- Forgetful functor `RFunctor : Z2Cat ⥤ NatCat`. -/
def RFunctor : Z2Cat ⥤ NatCat where
  obj X := ⟨X.n⟩
  map g := ⟨g.f⟩

def counitFun (Y : Z2Cat) (i : Fin (2 * Y.n)) : Fin Y.n :=
  if h : i.val < Y.n then ⟨i.val, h⟩ else Y.σ ⟨i.val - Y.n, by have := i.isLt; omega⟩

@[simp]
lemma counitFun_lt (Y : Z2Cat) (i : Fin (2 * Y.n)) (h : i.val < Y.n) :
    counitFun Y i = ⟨i.val, h⟩ := dif_pos h

@[simp]
lemma counitFun_ge (Y : Z2Cat) (i : Fin (2 * Y.n)) (h : ¬ i.val < Y.n) :
    counitFun Y i = Y.σ ⟨i.val - Y.n, by have := i.isLt; omega⟩ := dif_neg h

lemma counitFun_equiv (Y : Z2Cat) (i : Fin (2 * Y.n)) :
    counitFun Y (swapFin Y.n i) = Y.σ (counitFun Y i) := by
  have hi := i.isLt
  by_cases h : i.val < Y.n
  · have hswap : ¬ (swapFin Y.n i).val < Y.n := by simp [swapFin_val, h]
    have heq : (⟨(swapFin Y.n i).val - Y.n, by omega⟩ : Fin Y.n) = ⟨i.val, h⟩ :=
      Fin.ext (by simp [swapFin_val, h])
    rw [counitFun_lt Y i h, counitFun_ge Y (swapFin Y.n i) hswap, heq]
  · have hswap : (swapFin Y.n i).val < Y.n := by simp [swapFin_val, h]; omega
    have heq : (⟨(swapFin Y.n i).val, hswap⟩ : Fin Y.n) = ⟨i.val - Y.n, by omega⟩ :=
      Fin.ext (by simp [swapFin_val, h])
    rw [counitFun_ge Y i h, counitFun_lt Y (swapFin Y.n i) hswap, Y.inv, heq]

/-- Adjunction `LFunctor ⊣ RFunctor`. -/
def adjLR : LFunctor ⊣ RFunctor where
  unit :=
    { app := fun m => ⟨embed0 m.n⟩
      naturality := fun {m k} g => by
        apply NatCat.hom_ext_val
        intro x
        change Fin m.n at x
        have hx := x.isLt
        dsimp [LFunctor, RFunctor, CategoryStruct.comp]
        rw [lMapFun_lt g.f (embed0 m.n x) hx]
        simp [embed0_val] }
  counit :=
    { app := fun Y => ⟨counitFun Y, counitFun_equiv Y⟩
      naturality := fun {X Y} g => by
        apply Z2Cat.hom_ext_val
        intro i
        change Fin (2 * X.n) at i
        have hi := i.isLt
        dsimp [LFunctor, RFunctor, CategoryStruct.comp]
        by_cases h : i.val < X.n
        · rw [lMapFun_lt g.f i h]
          have h' : (embed0 Y.n (g.f ⟨i.val, h⟩)).val < Y.n := by
            simp [(g.f ⟨i.val, h⟩).isLt]
          rw [counitFun_lt X i h, counitFun_lt Y _ h']
          rfl
        · rw [lMapFun_ge g.f i h]
          have h' : ¬ (embed1 Y.n (g.f ⟨i.val - X.n, by omega⟩)).val < Y.n := by
            simp
          rw [counitFun_ge X i h, counitFun_ge Y _ h', g.equiv]
          congr 1
          apply Fin.ext
          simp }
  left_triangle_components m := by
    apply Z2Cat.hom_ext_val
    intro i
    change Fin (2 * m.n) at i
    have hi := i.isLt
    dsimp [LFunctor, RFunctor, CategoryStruct.comp, CategoryStruct.id]
    by_cases h : i.val < m.n
    · rw [lMapFun_lt (embed0 m.n) i h]
      have h' : (embed0 (2 * m.n) (embed0 m.n ⟨i.val, h⟩)).val < 2 * m.n := by
        simp
      have hc := counitFun_lt (LFunctor.obj m) (embed0 (2 * m.n) (embed0 m.n ⟨i.val, h⟩)) h'
      dsimp [LFunctor] at hc
      rw [hc]
    · rw [lMapFun_ge (embed0 m.n) i h]
      have h' : ¬ (embed1 (2 * m.n) (embed0 m.n ⟨i.val - m.n, by omega⟩)).val < 2 * m.n := by
        simp
      have hc := counitFun_ge (LFunctor.obj m) (embed1 (2 * m.n) (embed0 m.n ⟨i.val - m.n, by omega⟩)) h'
      dsimp [LFunctor] at hc
      rw [hc]
      simp only [swapFin_val]
      split_ifs <;> omega
  right_triangle_components Y := by
    apply NatCat.hom_ext_val
    intro x
    change Fin Y.n at x
    have hx := x.isLt
    dsimp [LFunctor, RFunctor, CategoryStruct.comp, CategoryStruct.id]
    have h' : (embed0 Y.n x).val < Y.n := by simp [hx]
    rw [counitFun_lt Y (embed0 Y.n x) h']
    rfl

end SmallCats

section TotalBifibration

abbrev BaseB := Fin 3 × Fin 2

lemma leOfHom {p q : BaseB} (f : p ⟶ q) : p ≤ q :=
  ⟨f.1.down.down, f.2.down.down⟩

def homOfLe {p q : BaseB} (h : p ≤ q) : p ⟶ q :=
  ⟨⟨⟨h.1⟩⟩, ⟨⟨h.2⟩⟩⟩

lemma baseB_subsingleton (p q : BaseB) : Subsingleton (p ⟶ q) :=
  ⟨fun f g => by ext <;> exact Subsingleton.elim _ _⟩

def isZ2 (p : BaseB) : Bool :=
  (p.1 == 2) || (p.1 == 1 && p.2 == 1)

lemma isZ2_mono {p q : BaseB} (h : p ≤ q) : isZ2 p ≤ isZ2 q := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  have h1 : p1 ≤ q1 := h.1
  have h2 : p2 ≤ q2 := h.2
  fin_cases p1 <;> fin_cases q1 <;> fin_cases p2 <;> fin_cases q2 <;>
    simp_all [isZ2]

def FibCat : Bool → Type
  | false => NatCat
  | true => Z2Cat

instance (b : Bool) : SmallCategory (FibCat b) :=
  match b with
  | false => inferInstanceAs (SmallCategory NatCat)
  | true => inferInstanceAs (SmallCategory Z2Cat)

def transF : ∀ {b₁ b₂ : Bool}, b₁ ≤ b₂ → FibCat b₁ ⥤ FibCat b₂
  | false, false, _ => 𝟭 NatCat
  | false, true, _ => LFunctor
  | true, true, _ => 𝟭 Z2Cat

def transR : ∀ {b₁ b₂ : Bool}, b₁ ≤ b₂ → FibCat b₂ ⥤ FibCat b₁
  | false, false, _ => 𝟭 NatCat
  | false, true, _ => RFunctor
  | true, true, _ => 𝟭 Z2Cat

def transAdj : ∀ {b₁ b₂ : Bool} (h : b₁ ≤ b₂), transF h ⊣ transR h
  | false, false, _ => Adjunction.id
  | false, true, _ => adjLR
  | true, true, _ => Adjunction.id

def dIdMor : ∀ {b : Bool} (h : b ≤ b) (x : FibCat b), (transF h).obj x ⟶ x
  | false, _, x => 𝟙 x
  | true, _, x => 𝟙 x

def dCompMor {b₁ b₂ b₃ : Bool} :
    ∀ (h₁ : b₁ ≤ b₂) (h₂ : b₂ ≤ b₃) (h₁₃ : b₁ ≤ b₃)
      {x : FibCat b₁} {y : FibCat b₂} {z : FibCat b₃},
      ((transF h₁).obj x ⟶ y) → ((transF h₂).obj y ⟶ z) → ((transF h₁₃).obj x ⟶ z) :=
  match b₁, b₂, b₃ with
  | false, false, false => fun _ _ _ _ _ _ f g => f ≫ g
  | false, false, true => fun _ _ _ _ _ _ f g => LFunctor.map f ≫ g
  | false, true, true => fun _ _ _ _ _ _ f g => f ≫ g
  | true, true, true => fun _ _ _ _ _ _ f g => f ≫ g
  | true, false, _ => fun h _ _ => absurd h (by decide)
  | _, true, false => fun _ h _ => absurd h (by decide)

lemma dIdMor_comp {b₁ b₂ : Bool} (h₁ : b₁ ≤ b₁) (h₂ : b₁ ≤ b₂)
    {x : FibCat b₁} {y : FibCat b₂} (f : (transF h₂).obj x ⟶ y) :
    dCompMor h₁ h₂ h₂ (dIdMor h₁ x) f = f := by
  cases b₁ <;> cases b₂
  · exact Category.id_comp f
  · dsimp [dCompMor, dIdMor]
    let x' : NatCat := x
    change LFunctor.map (𝟙 x') ≫ f = f
    rw [LFunctor.map_id]
    exact Category.id_comp f
  · exact absurd h₂ (by decide)
  · exact Category.id_comp f

lemma dCompMor_id {b₁ b₂ : Bool} (h₁ : b₁ ≤ b₂) (h₂ : b₂ ≤ b₂)
    {x : FibCat b₁} {y : FibCat b₂} (f : (transF h₁).obj x ⟶ y) :
    dCompMor h₁ h₂ h₁ f (dIdMor h₂ y) = f := by
  cases b₁ <;> cases b₂
  · exact Category.comp_id f
  · exact Category.comp_id f
  · exact absurd h₁ (by decide)
  · exact Category.comp_id f

lemma dCompMor_assoc {b₁ b₂ b₃ b₄ : Bool}
    (h₁₂ : b₁ ≤ b₂) (h₂₃ : b₂ ≤ b₃) (h₃₄ : b₃ ≤ b₄)
    (h₁₃ : b₁ ≤ b₃) (h₂₄ : b₂ ≤ b₄) (h₁₄ : b₁ ≤ b₄)
    {x : FibCat b₁} {y : FibCat b₂} {z : FibCat b₃} {w : FibCat b₄}
    (f : (transF h₁₂).obj x ⟶ y) (g : (transF h₂₃).obj y ⟶ z) (k : (transF h₃₄).obj z ⟶ w) :
    dCompMor h₁₃ h₃₄ h₁₄ (dCompMor h₁₂ h₂₃ h₁₃ f g) k =
      dCompMor h₁₂ h₂₄ h₁₄ f (dCompMor h₂₃ h₃₄ h₂₄ g k) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄
  all_goals
    try exact absurd h₁₂ (by decide)
    try exact absurd h₂₃ (by decide)
    try exact absurd h₃₄ (by decide)
  · dsimp [dCompMor]; exact Category.assoc _ _ _
  · dsimp [dCompMor]
    erw [LFunctor.map_comp, Category.assoc]
  · dsimp [dCompMor]; exact Category.assoc _ _ _
  · dsimp [dCompMor]; exact Category.assoc _ _ _
  · dsimp [dCompMor]; exact Category.assoc _ _ _

structure DObj where
  base : BaseB
  fib : FibCat (isZ2 base)

structure DHom (X Y : DObj) where
  le : X.base ≤ Y.base
  mor : (transF (isZ2_mono le)).obj X.fib ⟶ Y.fib

lemma DHom.ext {X Y : DObj} {a b : DHom X Y} (h : a.mor = b.mor) : a = b := by
  cases a with
  | mk la ma =>
    cases b with
    | mk lb mb =>
      have hle : la = lb := Subsingleton.elim la lb
      subst hle
      exact congrArg (DHom.mk la) h

instance : SmallCategory DObj where
  Hom := DHom
  id X := ⟨le_rfl, dIdMor (isZ2_mono le_rfl) X.fib⟩
  comp f g := ⟨le_trans f.le g.le, dCompMor (isZ2_mono f.le) (isZ2_mono g.le) _ f.mor g.mor⟩
  id_comp f := by apply DHom.ext; dsimp; exact dIdMor_comp _ _ f.mor
  comp_id f := by apply DHom.ext; dsimp; exact dCompMor_id _ _ f.mor
  assoc f g h := by apply DHom.ext; dsimp; exact dCompMor_assoc _ _ _ _ _ _ f.mor g.mor h.mor

def qProj : DObj ⥤ BaseB where
  obj X := X.base
  map {X Y} f := homOfLe (show DHom X Y from f).le

lemma dhom_mor_eq {X Y : DObj} {f g : X ⟶ Y} (h : f = g) :
    (show DHom X Y from f).mor = (show DHom X Y from g).mor := by
  rw [h]

lemma dCompMor_false_false_true {h₁ : false ≤ false} {h₂ : false ≤ true} {h₁₃ : false ≤ true}
    {x y : NatCat} {z : Z2Cat} (f : x ⟶ y) (g : LFunctor.obj y ⟶ z) :
    dCompMor h₁ h₂ h₁₃ f g = LFunctor.map f ≫ g := rfl

lemma dCompMor_false_true_true {h₁ : false ≤ true} {h₂ : true ≤ true} {h₁₃ : false ≤ true}
    {x : NatCat} {y z : Z2Cat} (f : LFunctor.obj x ⟶ y) (g : y ⟶ z) :
    dCompMor h₁ h₂ h₁₃ f g = f ≫ g := rfl

lemma cocartHom_comp {b₁ b₂ b₃ : Bool} (h₁ : b₁ ≤ b₂) (h₂ : b₂ ≤ b₃) (h₁₃ : b₁ ≤ b₃)
    {x : FibCat b₁} {z : FibCat b₃}
    (g : (transF h₁₃).obj x ⟶ z) :
    ∃! m : (transF h₂).obj ((transF h₁).obj x) ⟶ z,
      dCompMor h₁ h₂ h₁₃ (𝟙 ((transF h₁).obj x)) m = g := by
  cases b₁ <;> cases b₂ <;> cases b₃
  all_goals
    try exact absurd h₁ (by decide)
    try exact absurd h₂ (by decide)
  · refine ⟨g, Category.id_comp g, fun m hm => ?_⟩
    dsimp [dCompMor] at hm; erw [Category.id_comp] at hm; exact hm
  · refine ⟨g, by dsimp [dCompMor]; erw [LFunctor.map_id]; exact Category.id_comp g, fun m hm => ?_⟩
    dsimp [dCompMor] at hm; erw [LFunctor.map_id, Category.id_comp] at hm; exact hm
  · refine ⟨g, Category.id_comp g, fun m hm => ?_⟩
    dsimp [dCompMor] at hm; erw [Category.id_comp] at hm; exact hm
  · refine ⟨g, Category.id_comp g, fun m hm => ?_⟩
    dsimp [dCompMor] at hm; erw [Category.id_comp] at hm; exact hm

lemma isCocartesian_lift_std (X : DObj) (b : BaseB) (h : X.base ≤ b) :
    IsCocartesian qProj
      (⟨h, 𝟙 ((transF (isZ2_mono h)).obj X.fib)⟩ :
        X ⟶ ⟨b, (transF (isZ2_mono h)).obj X.fib⟩) := by
  intro Z g v _
  let Y : DObj := ⟨b, (transF (isZ2_mono h)).obj X.fib⟩
  dsimp [qProj] at v
  let hv : b ≤ Z.base := leOfHom v
  let g' : DHom X Z := g
  obtain ⟨m, hm, hm_uniq⟩ := cocartHom_comp (isZ2_mono h) (isZ2_mono hv) (isZ2_mono g'.le) g'.mor
  refine ⟨⟨hv, m⟩, ⟨(baseB_subsingleton _ _).elim _ _, ?_⟩, ?_⟩
  · apply DHom.ext
    exact hm
  · intro k hk
    rcases hk with ⟨_, hk_comp⟩
    let k' : DHom Y Z := k
    have hk' : k = k' := rfl
    rw [hk']
    apply DHom.ext
    exact hm_uniq k'.mor (dhom_mor_eq hk_comp)

lemma isOpfibration_qProj : IsOpfibration qProj := by
  intro X b u
  dsimp [qProj] at u
  let h : X.base ≤ b := leOfHom u
  refine ⟨⟨b, (transF (isZ2_mono h)).obj X.fib⟩, rfl,
    ⟨h, 𝟙 ((transF (isZ2_mono h)).obj X.fib)⟩,
    isCocartesian_lift_std X b h,
    (baseB_subsingleton _ _).elim _ _⟩

lemma adjLR_counit_uniq {x : NatCat} {z : Z2Cat} (g : LFunctor.obj x ⟶ z) :
    ∃! m : x ⟶ RFunctor.obj z, LFunctor.map m ≫ adjLR.counit.app z = g := by
  refine ⟨(adjLR.homEquiv x z) g, ?_, ?_⟩
  · dsimp only
    erw [← adjLR.homEquiv_symm_apply]
    exact (adjLR.homEquiv x z).symm_apply_apply g
  · intro m hm
    rw [← hm]
    erw [← adjLR.homEquiv_symm_apply]
    exact ((adjLR.homEquiv x z).apply_symm_apply m).symm

lemma cartHom_comp {b₁ b₂ b₃ : Bool} (h₁ : b₁ ≤ b₂) (h₂ : b₂ ≤ b₃) (h₁₃ : b₁ ≤ b₃)
    {x : FibCat b₁} {z : FibCat b₃}
    (g : (transF h₁₃).obj x ⟶ z) :
    ∃! m : (transF h₁).obj x ⟶ (transR h₂).obj z,
      dCompMor h₁ h₂ h₁₃ m ((transAdj h₂).counit.app z) = g := by
  cases b₁ <;> cases b₂ <;> cases b₃
  all_goals
    try exact absurd h₁ (by decide)
    try exact absurd h₂ (by decide)
  · refine ⟨g, by dsimp [dCompMor, transAdj]; exact Category.comp_id g, fun m hm => ?_⟩
    dsimp [dCompMor, transAdj] at hm; erw [Category.comp_id] at hm; exact hm
  · exact adjLR_counit_uniq g
  · refine ⟨g, by dsimp [dCompMor, transAdj]; exact Category.comp_id g, fun m hm => ?_⟩
    dsimp [dCompMor, transAdj] at hm; erw [Category.comp_id] at hm; exact hm
  · refine ⟨g, by dsimp [dCompMor, transAdj]; exact Category.comp_id g, fun m hm => ?_⟩
    dsimp [dCompMor, transAdj] at hm; erw [Category.comp_id] at hm; exact hm

lemma isCartesian_lift_std (Y : DObj) (a : BaseB) (h : a ≤ Y.base) :
    IsCartesian qProj
      (⟨h, (transAdj (isZ2_mono h)).counit.app Y.fib⟩ :
        ⟨a, (transR (isZ2_mono h)).obj Y.fib⟩ ⟶ Y) := by
  intro Z g v _
  let X : DObj := ⟨a, (transR (isZ2_mono h)).obj Y.fib⟩
  dsimp [qProj] at v
  let hv : Z.base ≤ a := leOfHom v
  let g' : DHom Z Y := g
  obtain ⟨m, hm, hm_uniq⟩ := cartHom_comp (isZ2_mono hv) (isZ2_mono h) (isZ2_mono g'.le) g'.mor
  refine ⟨⟨hv, m⟩, ⟨(baseB_subsingleton _ _).elim _ _, ?_⟩, ?_⟩
  · apply DHom.ext
    exact hm
  · intro k hk
    rcases hk with ⟨_, hk_comp⟩
    let k' : DHom Z X := k
    have hk' : k = k' := rfl
    rw [hk']
    apply DHom.ext
    exact hm_uniq k'.mor (dhom_mor_eq hk_comp)

lemma isFibration_qProj : IsFibration qProj := by
  intro Y a u
  dsimp [qProj] at u
  let h : a ≤ Y.base := leOfHom u
  refine ⟨⟨a, (transR (isZ2_mono h)).obj Y.fib⟩, rfl,
    ⟨h, (transAdj (isZ2_mono h)).counit.app Y.fib⟩,
    isCartesian_lift_std Y a h,
    (baseB_subsingleton _ _).elim _ _⟩

lemma isBifibration_qProj : IsBifibration qProj :=
  ⟨isFibration_qProj, isOpfibration_qProj⟩

end TotalBifibration

section Counterexample

lemma fin2_subsingleton (a b : Fin 2) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by rcases f with ⟨⟨_⟩⟩; rcases g with ⟨⟨_⟩⟩; rfl⟩

lemma isBifibration_id_fin2 : IsBifibration (𝟭 (Fin 2)) := by
  constructor
  · intro Y a u
    refine ⟨a, rfl, u, ?_, by simp⟩
    intro Z g v _
    refine ⟨v, ⟨rfl, (fin2_subsingleton _ _).elim _ _⟩, fun k _ => (fin2_subsingleton _ _).elim _ _⟩
  · intro X b u
    refine ⟨b, rfl, u, ?_, by simp⟩
    intro Z g v _
    refine ⟨v, ⟨rfl, (fin2_subsingleton _ _).elim _ _⟩, fun k _ => (fin2_subsingleton _ _).elim _ _⟩

def rowFun (i : Fin 3) : Fin 2 ⥤ BaseB where
  obj j := (i, j)
  map {_ _} f := ⟨⟨⟨le_rfl⟩⟩, f⟩
  map_id _ := (baseB_subsingleton _ _).elim _ _
  map_comp _ _ := (baseB_subsingleton _ _).elim _ _

def rowNatTrans {i₁ i₂ : Fin 3} (hi : i₁ ≤ i₂) : rowFun i₁ ⟶ rowFun i₂ where
  app _ := ⟨⟨⟨hi⟩⟩, ⟨⟨le_rfl⟩⟩⟩
  naturality _ _ _ := (baseB_subsingleton _ _).elim _ _

/-- Lift over row 0 (`sFun`): constantly `⟨1⟩` in `NatCat`. -/
def hFunctor : Fin 2 ⥤ DObj where
  obj j := ⟨(0, j), (⟨1⟩ : NatCat)⟩
  map {j₁ j₂} f := ⟨⟨le_rfl, f.down.down⟩, 𝟙 (⟨1⟩ : NatCat)⟩
  map_id _ := by apply DHom.ext; rfl
  map_comp {j₁ j₂ j₃} _ _ := by
    apply DHom.ext
    dsimp [CategoryStruct.comp, dCompMor]
    exact Category.id_comp (𝟙 (⟨1⟩ : NatCat))

def hHom : BiFibHom (𝟭 (Fin 2)) qProj where
  u := rowFun 0
  F := hFunctor
  comm := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => (baseB_subsingleton _ _).elim _ _)
  presCart {j₁ j₂} f _ :=
    isCartesian_lift_std (hFunctor.obj j₂) (0, j₁) ⟨le_rfl, f.down.down⟩
  presCocart {j₁ j₂} f _ :=
    isCocartesian_lift_std (hFunctor.obj j₁) (0, j₂) ⟨le_rfl, f.down.down⟩

def z2Unit : Z2Cat := ⟨1, id, fun _ => rfl⟩

/-- Lift over row 2 (`vFun`): constantly `z2Unit` in `Z2Cat`. -/
def gFunctor : Fin 2 ⥤ DObj where
  obj j := ⟨(2, j), z2Unit⟩
  map {j₁ j₂} f := ⟨⟨le_rfl, f.down.down⟩, 𝟙 z2Unit⟩
  map_id _ := by apply DHom.ext; rfl
  map_comp {j₁ j₂ j₃} _ _ := by
    apply DHom.ext
    dsimp [CategoryStruct.comp, dCompMor]
    exact Category.id_comp (𝟙 z2Unit)

def gHom : BiFibHom (𝟭 (Fin 2)) qProj where
  u := rowFun 2
  F := gFunctor
  comm := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => (baseB_subsingleton _ _).elim _ _)
  presCart {j₁ j₂} f _ :=
    isCartesian_lift_std (gFunctor.obj j₂) (2, j₁) ⟨le_rfl, f.down.down⟩
  presCocart {j₁ j₂} f _ :=
    isCocartesian_lift_std (gFunctor.obj j₁) (2, j₂) ⟨le_rfl, f.down.down⟩

lemma fin0_le_2 : (0 : Fin 3) ≤ 2 := by decide
lemma fin0_le_1 : (0 : Fin 3) ≤ 1 := by decide
lemma fin1_le_2 : (1 : Fin 3) ≤ 2 := by decide
lemma fin2_0_le_1 : (0 : Fin 2) ≤ 1 := by decide

/-- Natural transformation `hHom ⟶ gHom` lying over `rowNatTrans (0 ≤ 2)`. -/
def cellHG : hHom ⟶ gHom where
  τ := rowNatTrans fin0_le_2
  α :=
    { app := fun j =>
        ⟨⟨fin0_le_2, le_rfl⟩,
          (⟨fun _ => (0 : Fin 1), fun _ => rfl⟩ : LFunctor.obj ⟨1⟩ ⟶ z2Unit)⟩
      naturality := fun {j₁ j₂} f => by
        apply DHom.ext
        apply Z2Cat.hom_ext_val
        intro i
        dsimp [hHom, hFunctor, gHom, gFunctor, CategoryStruct.comp, dCompMor, LFunctor]
        rfl }
  proj j := (baseB_subsingleton _ _).elim _ _

lemma isCartesian_conj_eqToHom {E A : Type} [SmallCategory E] [SmallCategory A]
    (p : E ⥤ A) {X X' Y Y' : E} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y)
    (hf : IsCartesian p f) :
    IsCartesian p (eqToHom hX.symm ≫ f ≫ eqToHom hY) := by
  subst hX hY
  simpa using hf

lemma isCocartesian_conj_eqToHom {E A : Type} [SmallCategory E] [SmallCategory A]
    (p : E ⥤ A) {X X' Y Y' : E} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y)
    (hf : IsCocartesian p f) :
    IsCocartesian p (eqToHom hX.symm ≫ f ≫ eqToHom hY) := by
  subst hX hY
  simpa using hf

lemma natCat_empty_of_cart_cocart (x₀ : NatCat) (x₁ : Z2Cat)
    (φ : (⟨(1, 0), x₀⟩ : DObj) ⟶ ⟨(1, 1), x₁⟩)
    (hcart : IsCartesian qProj φ) (hcocart : IsCocartesian qProj φ) :
    x₀.n = 0 := by
  by_contra hne
  have hpos : 0 < x₀.n := Nat.pos_of_ne_zero hne
  let Z₁ : DObj := ⟨(1, 1), LFunctor.obj x₀⟩
  let c₁ : (⟨(1, 0), x₀⟩ : DObj) ⟶ Z₁ := ⟨⟨le_rfl, fin2_0_le_1⟩, 𝟙 (LFunctor.obj x₀)⟩
  have hc₁ : IsCocartesian qProj c₁ := isCocartesian_lift_std ⟨(1, 0), x₀⟩ (1, 1) ⟨le_rfl, fin2_0_le_1⟩
  obtain ⟨r₁, ⟨_, hr₁⟩, _⟩ := hcocart Z₁ c₁ (𝟙 (1, 1) : qProj.obj ⟨(1, 1), x₁⟩ ⟶ qProj.obj Z₁)
    ((baseB_subsingleton _ _).elim _ _)
  obtain ⟨s₁, ⟨_, hs₁⟩, _⟩ := hc₁ ⟨(1, 1), x₁⟩ φ (𝟙 (1, 1) : qProj.obj Z₁ ⟶ qProj.obj ⟨(1, 1), x₁⟩)
    ((baseB_subsingleton _ _).elim _ _)
  have hc₁_eq : c₁ ≫ (s₁ ≫ r₁) = c₁ ≫ 𝟙 Z₁ := by
    rw [← Category.assoc, hs₁, hr₁, Category.comp_id]
  obtain ⟨_, _, hk_uniq⟩ := hc₁ Z₁ c₁ (𝟙 (1, 1) : qProj.obj Z₁ ⟶ qProj.obj Z₁)
    ((baseB_subsingleton _ _).elim _ _)
  have hsr : s₁ ≫ r₁ = 𝟙 Z₁ := by
    have h1 := hk_uniq (s₁ ≫ r₁) ⟨(baseB_subsingleton _ _).elim _ _, hc₁_eq⟩
    have h2 := hk_uniq (𝟙 Z₁) ⟨(baseB_subsingleton _ _).elim _ _, Category.comp_id c₁⟩
    exact h1.trans h2.symm
  let x₀_elem : Fin x₀.n := ⟨0, hpos⟩
  let y_target : Fin x₁.n := φ.mor.f (embed1 x₀.n x₀_elem)
  let gmorFun : Fin (2 * 1) → Fin x₁.n := fun i =>
    if i = 0 then y_target else x₁.σ y_target
  have gmorEquiv : ∀ i : Fin (2 * 1), gmorFun (swapFin 1 i) = x₁.σ (gmorFun i) := by
    intro i
    have h0 : swapFin 1 0 = 1 := by decide
    have h1 : swapFin 1 1 = 0 := by decide
    have hne0 : (1 : Fin (2 * 1)) ≠ 0 := by decide
    fin_cases i <;> simp [gmorFun, h0, h1, hne0, x₁.inv]
  let gmor : LFunctor.obj ⟨1⟩ ⟶ x₁ := ⟨gmorFun, gmorEquiv⟩
  let Z₀ : DObj := ⟨(1, 0), (⟨1⟩ : NatCat)⟩
  let g : Z₀ ⟶ ⟨(1, 1), x₁⟩ := ⟨⟨le_rfl, fin2_0_le_1⟩, gmor⟩
  obtain ⟨h, ⟨_, hh⟩, _⟩ := hcart Z₀ g (𝟙 (1, 0) : qProj.obj Z₀ ⟶ qProj.obj ⟨(1, 0), x₀⟩)
    ((baseB_subsingleton _ _).elim _ _)
  have hmor_eq := dhom_mor_eq hh
  let hm_nat : (⟨1⟩ : NatCat) ⟶ x₀ := h.mor
  have hval := congrArg (fun m : LFunctor.obj ⟨1⟩ ⟶ x₁ => m.f (embed0 1 0)) hmor_eq
  have h_lhs : (show DHom Z₀ ⟨(1, 1), x₁⟩ from h ≫ φ).mor.f (embed0 1 0) =
      φ.mor.f (embed0 x₀.n (hm_nat.f 0)) := by
    have heq : (show DHom Z₀ ⟨(1, 1), x₁⟩ from h ≫ φ).mor =
        dCompMor (le_rfl : false ≤ false) (by decide : false ≤ true) (by decide : false ≤ true)
          hm_nat φ.mor := rfl
    rw [heq, dCompMor_false_false_true hm_nat φ.mor]
    dsimp [CategoryStruct.comp, LFunctor]
    have hlt : (embed0 1 (0 : Fin 1)).val < 1 := by decide
    rw [lMapFun_lt hm_nat.f (embed0 1 0) hlt]
    rfl
  have h_rhs : g.mor.f (embed0 1 0) = φ.mor.f (embed1 x₀.n x₀_elem) := rfl
  rw [h_lhs, h_rhs] at hval
  have hs_eq : s₁.mor = φ.mor := by
    have h1 := dhom_mor_eq hs₁
    have h2 : (show DHom ⟨(1, 0), x₀⟩ ⟨(1, 1), x₁⟩ from c₁ ≫ s₁).mor =
        dCompMor (by decide : false ≤ true) (le_rfl : true ≤ true) (by decide : false ≤ true)
          c₁.mor s₁.mor := rfl
    rw [h2, dCompMor_false_true_true c₁.mor s₁.mor] at h1
    exact (Category.id_comp s₁.mor).symm.trans h1
  have hsr_mor : s₁.mor ≫ r₁.mor = 𝟙 (LFunctor.obj x₀) := dhom_mor_eq hsr
  have hfinal := congrArg (fun z : Fin x₁.n => r₁.mor.f z) hval
  have h1 : r₁.mor.f (φ.mor.f (embed0 x₀.n (hm_nat.f 0))) = embed0 x₀.n (hm_nat.f 0) := by
    rw [← hs_eq]
    exact congrArg (fun m : LFunctor.obj x₀ ⟶ LFunctor.obj x₀ => m.f (embed0 x₀.n (hm_nat.f 0))) hsr_mor
  have h2 : r₁.mor.f (φ.mor.f (embed1 x₀.n x₀_elem)) = embed1 x₀.n x₀_elem := by
    rw [← hs_eq]
    exact congrArg (fun m : LFunctor.obj x₀ ⟶ LFunctor.obj x₀ => m.f (embed1 x₀.n x₀_elem)) hsr_mor
  rw [h1, h2] at hfinal
  have hval_eq := congrArg Fin.val hfinal
  simp only [embed0_val, embed1_val] at hval_eq
  have := (hm_nat.f 0).isLt
  omega

lemma exists_zero_of_over_row1 (F : BiFibHom (𝟭 (Fin 2)) qProj) (hu : F.u = rowFun 1) :
    ∃ x₀ : NatCat, F.F.obj 0 = ⟨(1, 0), x₀⟩ ∧ x₀.n = 0 := by
  have hb0 : (F.F.obj 0).base = (1, 0) := by
    have := Functor.congr_obj F.comm 0
    dsimp [qProj] at this
    rw [hu] at this
    exact this
  have hb1 : (F.F.obj 1).base = (1, 1) := by
    have := Functor.congr_obj F.comm 1
    dsimp [qProj] at this
    rw [hu] at this
    exact this
  let X0 := F.F.obj 0
  let X1 := F.F.obj 1
  have hX0_def : F.F.obj 0 = X0 := rfl
  have hX1_def : F.F.obj 1 = X1 := rfl
  rcases X0 with ⟨b₀, xf₀⟩
  rcases X1 with ⟨b₁, xf₁⟩
  have hb0' : b₀ = (1, 0) := (congrArg DObj.base hX0_def.symm).trans hb0
  have hb1' : b₁ = (1, 1) := (congrArg DObj.base hX1_def.symm).trans hb1
  subst hb0'
  subst hb1'
  refine ⟨xf₀, hX0_def, ?_⟩
  have hf_cart : IsCartesian qProj (F.F.map (⟨⟨fin2_0_le_1⟩⟩ : (0 : Fin 2) ⟶ 1)) :=
    F.presCart _ (fun Z g u _ => ⟨u, ⟨rfl, (fin2_subsingleton _ _).elim _ _⟩,
      fun k _ => (fin2_subsingleton _ _).elim _ _⟩)
  have hf_cocart : IsCocartesian qProj (F.F.map (⟨⟨fin2_0_le_1⟩⟩ : (0 : Fin 2) ⟶ 1)) :=
    F.presCocart _ (fun Z g u _ => ⟨u, ⟨rfl, (fin2_subsingleton _ _).elim _ _⟩,
      fun k _ => (fin2_subsingleton _ _).elim _ _⟩)
  let φ : (⟨(1, 0), xf₀⟩ : DObj) ⟶ ⟨(1, 1), xf₁⟩ :=
    eqToHom hX0_def.symm ≫ F.F.map (⟨⟨fin2_0_le_1⟩⟩ : (0 : Fin 2) ⟶ 1) ≫ eqToHom hX1_def
  have hφ_cart : IsCartesian qProj φ :=
    isCartesian_conj_eqToHom qProj hX0_def hX1_def _ hf_cart
  have hφ_cocart : IsCocartesian qProj φ :=
    isCocartesian_conj_eqToHom qProj hX0_def hX1_def _ hf_cocart
  exact natCat_empty_of_cart_cocart xf₀ xf₁ φ hφ_cart hφ_cocart

lemma disproof_aux :
    ¬ (∀ (E A D B : Type) [SmallCategory E] [SmallCategory A] [SmallCategory D] [SmallCategory B]
        (p : E ⥤ A) (q : D ⥤ B),
        IsBifibration p → IsBifibration q → IsBifibration (codFunctor p q)) := by
  intro hmain
  have hcod : IsBifibration (codFunctor (𝟭 (Fin 2)) qProj) :=
    hmain (Fin 2) (Fin 2) DObj BaseB (𝟭 (Fin 2)) qProj
      isBifibration_id_fin2 isBifibration_qProj
  obtain ⟨F, hFu, α, hα_cart, _⟩ :=
    hcod.1 gHom (rowFun 1) (rowNatTrans fin1_le_2)
  have hcomm : (rowNatTrans fin0_le_1 ≫ eqToHom hFu.symm) ≫
      (codFunctor (𝟭 (Fin 2)) qProj).map α =
      (codFunctor (𝟭 (Fin 2)) qProj).map cellHG := by
    apply NatTrans.ext
    funext j
    exact (baseB_subsingleton _ _).elim _ _
  obtain ⟨β, _, _⟩ := hα_cart hHom cellHG (rowNatTrans fin0_le_1 ≫ eqToHom hFu.symm) hcomm
  obtain ⟨x₀, hX₀, hx₀⟩ := exists_zero_of_over_row1 F hFu
  let m0 : (⟨(0, 0), (⟨1⟩ : NatCat)⟩ : DObj) ⟶ ⟨(1, 0), x₀⟩ :=
    β.α.app 0 ≫ eqToHom hX₀
  let idx : Fin x₀.n := m0.mor.f (0 : Fin 1)
  rw [hx₀] at idx
  exact Fin.elim0 idx

end Counterexample

end OMA.S_mo_471381.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471381.main) :=
  OMA.S_mo_471381.Proof.disproof_aux
