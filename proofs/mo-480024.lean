import OMAStatements.S_mo_480024

/-!
First derive the substitution and action comparison theorems from
the universal property. Then build the free object. We quotient
finite trees by agreement in all interpretations. These tests are
large, but the relation is Prop-valued and the carrier stays small.
-/

noncomputable section

open OMA.S_mo_480024

namespace OMA.Segre

universe u
variable {M X Y Z : G.{u}}

theorem arr_ext {f g : Arr X Y} (h : ∀ x, f.hom x = g.hom x) : f = g := by
  cases f
  cases g
  congr
  exact MonoidHom.ext h

theorem arr_at {f g : Arr X Y} (h : f = g) (x : X.obj) : f.hom x = g.hom x :=
  congrArg (fun k : Arr X Y => k.hom x) h

theorem op_ext {a b : Op M X} (h : ∀ m x, run a m x = run b m x) : a = b := by
  have e : a.hom = b.hom := by
    apply MonoidHom.ext
    rintro ⟨⟨m,x⟩, hx⟩
    change M.d m = X.d x at hx
    simpa only [run, dif_pos hx] using h m x
  cases a
  cases b
  congr

theorem compose {a : Op M X} {b : Op M Y} {c : Op M Z} {f : Arr X Y} {g : Arr Y Z}
    (h : Inter a b f) (k : Inter b c g) : Inter a c (seq f g) := by
  intro m x
  change g.hom (f.hom _) = run c m (g.hom (f.hom x))
  rw [h, k]

theorem assoc (f : Arr M X) (g : Arr X Y) (h : Arr Y Z) :
    seq (seq f g) h = seq f (seq g h) := rfl

variable (F : Free M)

theorem subst_laws : F.Laws := by
  refine ⟨fun X => ?_, fun f => F.beta _ f, fun f g => ?_⟩
  · exact (F.uniq (F.node X) (F.unit X) (ident _) (fun _ _ => rfl) rfl).symm
  apply F.uniq
  · exact compose (F.resp _ _) (F.resp _ _)
  rw [← assoc]
  exact congrArg (fun t => seq t (F.star g)) (F.beta _ _)

def foldId (a : Op M X) := F.fold a (ident X)

theorem split (a : Op M X) : seq (F.unit X) (foldId F a) = ident X :=
  F.beta _ _

theorem lift_beta (f : Arr X Y) : seq (F.unit X) (F.lift f) = seq f (F.unit Y) :=
  F.beta _ _

theorem fold_hom {a : Op M X} {b : Op M Y} {f : Arr X Y} (h : Inter a b f) :
    seq (foldId F a) f = seq (F.lift f) (foldId F b) := by
  refine (F.uniq b f _ (compose (F.resp _ _) h) ?_).trans
    (F.uniq b f _ (compose (F.resp _ _) (F.resp _ _)) ?_).symm
  · rw [← assoc, F.beta]
    rfl
  rw [← assoc, F.beta, assoc, F.beta]
  rfl

def action (a : Op M X) : F.Action X :=
  ⟨foldId F a, split F a, fold_hom F (F.resp a (ident X))⟩

theorem recovers (a : Op M X) : F.Gives a (action F a) := by
  intro m x
  have e : (foldId F a).hom ((F.unit X).hom x) = x := arr_at (split F a) x
  exact (F.resp a (ident X) m _).trans (congrArg (run a m) e)

def pull (M : G.{u}) (f : Arr X Y) : P M X →* P M Y where
  toFun p := ⟨(p.val.1, f.hom p.val.2), (show M.d p.val.1 = X.d p.val.2 from p.property).trans
    (f.grade _).symm⟩
  map_one' := Subtype.ext (Prod.ext rfl (map_one _))
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (map_mul _ _ _))

def generator (e : F.Action X) : Op M X where
  hom := e.val.hom.comp ((F.node X).hom.comp (pull M (F.unit X)))
  grade p := (e.val.grade _).trans (((F.node X).grade _).trans ((F.unit X).grade p.val.2))

theorem recovered (e : F.Action X) : F.Gives (generator F e) e := by
  intro m x
  by_cases h : M.d m = X.d x
  · unfold run
    rw [dif_pos (h.trans ((F.unit X).grade x).symm), dif_pos h]
    rfl
  unfold run
  rw [dif_neg (show M.d m ≠ (F.T X).d ((F.unit X).hom x) from
    fun he => h (he.trans ((F.unit X).grade x))), dif_neg h]
  exact arr_at e.property.1 x

theorem inter_of_seq {a : Op M X} {b : Op M Y} {f : Arr X Y}
    {e : F.Action X} {g : F.Action Y} (ha : F.Gives a e) (hb : F.Gives b g)
    (he : seq e.val f = seq (F.lift f) g.val) : Inter a b f := by
  intro m x
  have l : Inter (F.node X) (F.node Y) (F.lift f) := F.resp _ _
  have b₁ : (F.lift f).hom ((F.unit X).hom x) = (F.unit Y).hom (f.hom x) :=
    arr_at (lift_beta F f) x
  rw [← ha, ← hb]
  refine (arr_at he _).trans ?_
  change g.val.hom ((F.lift f).hom _) = _
  rw [l, b₁]

def equiv (X : G.{u}) : Op M X ≃ F.Action X where
  toFun := action F
  invFun := generator F
  left_inv a := op_ext (fun m x =>
    (recovered F (action F a) m x).symm.trans (recovers F a m x))
  right_inv e := by
    have hi : Inter (F.node X) (generator F e) e.val :=
      inter_of_seq F (recovers F (F.node X)) (recovered F e) e.property.2
    exact Subtype.ext (F.uniq _ _ e.val hi e.property.1).symm

theorem exact_actions : F.Exact := by
  refine ⟨equiv F, fun _ a => recovers F a, ?_⟩
  intro X Y a b f
  exact ⟨fun h => fold_hom F h, inter_of_seq F (recovers F a) (recovers F b)⟩

/-! Construction of a free algebra. -/

theorem grade_run (a : Op M X) (m : M.obj) (x : X.obj) :
    X.d (run a m x) = X.d x := by
  unfold run
  split
  · exact a.grade _
  rfl

theorem run_one (a : Op M X) : run a 1 1 = 1 := by
  unfold run
  rw [dif_pos ((map_one M.d).trans (map_one X.d).symm)]
  exact map_one a.hom

theorem run_mul (a : Op M X) {m n : M.obj} {x y : X.obj}
    (h : M.d m = X.d x) (k : M.d n = X.d y) :
    run a (m*n) (x*y) = run a m x * run a n y := by
  have e : M.d (m*n) = X.d (x*y) := by rw [map_mul, map_mul, h, k]
  unfold run
  rw [dif_pos e, dif_pos h, dif_pos k]
  exact map_mul a.hom ⟨(m,x), h⟩ ⟨(n,y), k⟩

inductive Tree (M X : G.{u}) : Type u
  | leaf (x : X.obj)
  | join (l r : Tree M X)
  | act (m : M.obj) (t : Tree M X)

def eval (a : Op M Y) (f : Arr X Y) : Tree M X → Y.obj
  | .leaf x => f.hom x
  | .join l r => eval a f l * eval a f r
  | .act m t => run a m (eval a f t)

def agree (M X : G.{u}) : Setoid (Tree M X) where
  r t s := ∀ (Y : G.{u}) (a : Op M Y) (f : Arr X Y), eval a f t = eval a f s
  iseqv := ⟨fun _ _ _ _ => rfl, fun h Y a f => (h Y a f).symm,
    fun h k Y a f => (h Y a f).trans (k Y a f)⟩

abbrev Q (M X : G.{u}) := Quotient (agree M X)

def tag (t : Tree M X) : Q M X := Quotient.mk _ t

def value (a : Op M Y) (f : Arr X Y) : Q M X → Y.obj :=
  Quotient.lift (eval a f) (fun _ _ h => h Y a f)

theorem separate {p q : Q M X}
    (h : ∀ (Y : G.{u}) (a : Op M Y) (f : Arr X Y), value a f p = value a f q) : p = q := by
  induction p using Quotient.inductionOn with
  | _ t =>
    induction q using Quotient.inductionOn with
    | _ s => exact Quotient.sound h

def product (p q : Q M X) : Q M X :=
  Quotient.lift₂ (fun t s => tag (Tree.join t s)) (by
    intro t s v w ht hs
    apply Quotient.sound
    intro Y a f
    exact congrArg₂ (· * ·) (ht Y a f) (hs Y a f)) p q

def node (m : M.obj) (p : Q M X) : Q M X :=
  Quotient.lift (fun t => tag (Tree.act m t)) (by
    intro t s h
    apply Quotient.sound
    intro Y a f
    exact congrArg (run a m) (h Y a f)) p

theorem value_mul (a : Op M Y) (f : Arr X Y) (p q : Q M X) :
    value a f (product p q) = value a f p * value a f q := by
  induction p using Quotient.inductionOn with
  | _ t =>
    induction q using Quotient.inductionOn with
    | _ s => rfl

theorem value_node (a : Op M Y) (f : Arr X Y) (m : M.obj) (p : Q M X) :
    value a f (node m p) = run a m (value a f p) := by
  induction p using Quotient.inductionOn with
  | _ t => rfl

theorem value_leaf (a : Op M Y) (f : Arr X Y) (x : X.obj) :
    value a f (tag (.leaf x)) = f.hom x := rfl

instance qMonoid : Monoid (Q M X) where
  mul := product
  one := tag (.leaf 1)
  mul_assoc p q r := by
    apply separate
    intro Y a f
    change value a f (product (product p q) r) = value a f (product p (product q r))
    simp only [value_mul, mul_assoc]
  one_mul p := by
    apply separate
    intro Y a f
    change value a f (product (tag (.leaf 1)) p) = value a f p
    simp only [value_mul, value_leaf, map_one, one_mul]
  mul_one p := by
    apply separate
    intro Y a f
    change value a f (product p (tag (.leaf 1))) = value a f p
    simp only [value_mul, value_leaf, map_one, mul_one]

def interpret (a : Op M Y) (f : Arr X Y) : Q M X →* Y.obj where
  toFun := value a f
  map_mul' := value_mul a f
  map_one' := map_one f.hom

def passive (M X : G.{u}) : Op M X where
  hom := { toFun := fun z => z.val.2, map_one' := rfl, map_mul' := fun _ _ => rfl }
  grade _ := rfl

abbrev build (M X : G.{u}) : G.{u} where
  obj := MonCat.of (Q M X)
  d := X.d.comp (interpret (passive M X) (ident X))

theorem keep (a : Op M Y) (f : Arr X Y) (p : Q M X) :
    Y.d (value a f p) = (build M X).d p := by
  induction p using Quotient.inductionOn with
  | _ t =>
    change Y.d (eval a f t) = X.d (eval (passive M X) (ident X) t)
    induction t with
    | leaf x => exact f.grade x
    | join l r hl hr => rw [eval, eval, map_mul, map_mul, hl, hr]
    | act m t ih => rw [eval, eval, grade_run, grade_run, ih]

def insert (M X : G.{u}) : Arr X (build M X) where
  hom := {
    toFun := fun x => tag (.leaf x)
    map_one' := rfl
    map_mul' := by
      intro x y
      apply separate
      intro Y a f
      change value a f (tag (.leaf (x*y))) =
        value a f (product (tag (.leaf x)) (tag (.leaf y)))
      rw [value_mul, value_leaf, value_leaf, value_leaf, map_mul] }
  grade _ := rfl

def extend (a : Op M Y) (f : Arr X Y) : Arr (build M X) Y where
  hom := interpret a f
  grade := keep a f

def operate (M X : G.{u}) : Op M (build M X) where
  hom := {
    toFun := fun p => node p.val.1 p.val.2
    map_one' := by
      apply separate
      intro Y a f
      change value a f (node 1 (tag (.leaf 1))) = value a f (tag (.leaf 1))
      rw [value_node, value_leaf, map_one, run_one]
    map_mul' := by
      intro p q
      apply separate
      intro Y a f
      change value a f (node (p.val.1 * q.val.1) (product p.val.2 q.val.2)) =
        value a f (product (node p.val.1 p.val.2) (node q.val.1 q.val.2))
      rw [value_node, value_mul, value_mul, value_node, value_node]
      exact run_mul a ((show M.d p.val.1 = (build M X).d p.val.2 from p.property).trans
        (keep a f _).symm) ((show M.d q.val.1 = (build M X).d q.val.2 from q.property).trans
        (keep a f _).symm) }
  grade p := by
    change X.d (value (passive M X) (ident X) (node p.val.1 p.val.2)) = _
    rw [value_node, grade_run]
    rfl

theorem run_node (m : M.obj) (p : Q M X) :
    run (operate M X) m p = node m p := by
  by_cases h : M.d m = (build M X).d p
  · unfold run
    rw [dif_pos h]
    rfl
  unfold run
  rw [dif_neg h]
  apply separate
  intro Y a f
  rw [value_node, run, dif_neg (fun he => h (he.trans (keep a f p)))]

theorem respect (a : Op M Y) (f : Arr X Y) : Inter (operate M X) a (extend a f) := by
  intro m p
  rw [run_node]
  exact value_node a f m p

theorem only (a : Op M Y) (f : Arr X Y) (g : Arr (build M X) Y)
    (hg : Inter (operate M X) a g) (hu : seq (insert M X) g = f) :
    g = extend a f := by
  apply arr_ext
  change ∀ q : Q M X, g.hom q = value a f q
  intro p
  induction p using Quotient.inductionOn with
  | _ t =>
    change g.hom (tag t) = eval a f t
    induction t with
    | leaf x => exact arr_at hu x
    | join l r hl hr =>
      change g.hom (tag l * tag r) = eval a f l * eval a f r
      rw [map_mul, hl, hr]
    | act m t ih =>
      change g.hom (node m (tag t)) = run a m (eval a f t)
      rw [← run_node, hg, ih]

def construct (M : G.{u}) : Free M where
  T := build M
  unit := insert M
  node := operate M
  fold := extend
  resp := respect
  beta _ _ := rfl
  uniq := only

end OMA.Segre

open OMA.Segre

theorem OMA.solution : type_of% @OMA.S_mo_480024.main := by
  intro M
  exact ⟨⟨construct M⟩, fun F => ⟨subst_laws F, exact_actions F⟩⟩

end
