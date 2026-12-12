import Mathlib

/-!
# Acting by a graded monoid via a free monad

Source: https://mathoverflow.net/questions/480024
Cross-post: https://math.stackexchange.com/questions/4979819
Credit: @czm111111

Use the category of monoids over the additive naturals. The synchronized
product P below is the pullback of degree maps (Segre product).
The proposed operations on N are precisely graded monoid morphisms
from P M N to N. They include no vertical composition law on M.

The acting monad on this category is generated freely by the endofunctor
taking the synchronized product with M. The result asserts that the free
objects exist in the same universe, proves the substitution laws, and
identifies the operations exactly with actions of this monad, including
their intertwiners. This uses the general notion of an algebraically
free monad, cf. G. M. Kelly, Bull. Austral. Math. Soc. 22 (1980).

In particular all the data use whole monoids. To streamline the formula
for intertwining we extend an operation by the identity off the pullback.
-/

noncomputable section

namespace OMA.S_mo_480024

universe u

structure G where
  obj : MonCat.{u}
  d : obj →* Multiplicative ℕ

variable {M X Y Z : G.{u}}

structure Arr (X Y : G.{u}) where
  hom : X.obj →* Y.obj
  grade : ∀ x, Y.d (hom x) = X.d x

def ident (X : G.{u}) : Arr X X := ⟨MonoidHom.id _, fun _ => rfl⟩

def seq (f : Arr X Y) (g : Arr Y Z) : Arr X Z :=
  ⟨g.hom.comp f.hom, fun x => (g.grade _).trans (f.grade x)⟩

def P (M X : G.{u}) : Submonoid (M.obj × X.obj) where
  carrier := {p | M.d p.1 = X.d p.2}
  one_mem' := (map_one M.d).trans (map_one X.d).symm
  mul_mem' := by
    intro a b ha hb
    change M.d a.1 = X.d a.2 at ha
    change M.d b.1 = X.d b.2 at hb
    change M.d (a.1 * b.1) = X.d (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]

structure Op (M X : G.{u}) where
  hom : P M X →* X.obj
  grade : ∀ z, X.d (hom z) = X.d z.val.2

def run (a : Op M X) (m : M.obj) (x : X.obj) : X.obj :=
  if h : M.d m = X.d x then a.hom ⟨(m,x), h⟩ else x

def Inter (a : Op M X) (b : Op M Y) (f : Arr X Y) : Prop :=
  ∀ m x, f.hom (run a m x) = run b m (f.hom x)

/-- The free algebra property, in extension form. -/
structure Free (M : G.{u}) where
  T : G.{u} → G.{u}
  unit : ∀ X, Arr X (T X)
  node : ∀ X, Op M (T X)
  fold : ∀ {X Y}, Op M Y → Arr X Y → Arr (T X) Y
  resp : ∀ {X Y} (a : Op M Y) (f : Arr X Y), Inter (node X) a (fold a f)
  beta : ∀ {X Y} (a : Op M Y) (f : Arr X Y), seq (unit X) (fold a f) = f
  uniq : ∀ {X Y} (a : Op M Y) (f : Arr X Y) (g : Arr (T X) Y),
    Inter (node X) a g → seq (unit X) g = f → g = fold a f

namespace Free
variable (F : Free M)

def star (f : Arr X (F.T Y)) := F.fold (F.node Y) f

def lift (f : Arr X Y) := F.star (seq f (F.unit Y))

def Laws : Prop :=
  (∀ X, F.star (F.unit X) = ident (F.T X)) ∧
  (∀ {X Y} (f : Arr X (F.T Y)), seq (F.unit X) (F.star f) = f) ∧
  ∀ {X Y Z} (f : Arr X (F.T Y)) (g : Arr Y (F.T Z)),
    seq (F.star f) (F.star g) = F.star (seq f (F.star g))

/-- Eilenberg–Moore algebras. The multiplication at X is star of the identity. -/
def Action (X : G.{u}) :=
  {e : Arr (F.T X) X // seq (F.unit X) e = ident X ∧
    seq (F.star (ident (F.T X))) e = seq (F.lift e) e}

def Gives (a : Op M X) (e : F.Action X) : Prop :=
  ∀ m x, e.val.hom (run (F.node X) m ((F.unit X).hom x)) = run a m x

def Exact : Prop :=
  ∃ E : ∀ X, Op M X ≃ F.Action X,
    (∀ X a, F.Gives a (E X a)) ∧
    ∀ {X Y} (a : Op M X) (b : Op M Y) (f : Arr X Y),
      Inter a b f ↔ seq (E X a).val f = seq (F.lift f) (E Y b).val

end Free

theorem main :
    ∀ M : G.{u}, Nonempty (Free M) ∧ ∀ F : Free M, F.Laws ∧ F.Exact := by
  sorry

end OMA.S_mo_480024
end
