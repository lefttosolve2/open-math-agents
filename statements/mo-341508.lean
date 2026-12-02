import Mathlib
/-! # Is Δᵒᵖ → Fin_* homotopy cofinal?
https://mathoverflow.net/questions/341508

We test the coslice at the pointed singleton-generator set. Its objects are
[n] with a chosen stratum or basepoint, i.e. a monotone binary cut on the
vertices modulo identifying the two constant cuts. We normalize the constants
to zero. Morphisms pull back cuts, modulo constants. Use the edge-path
presentation of the fundamental groupoid of its nerve (generators: arrows;
relations: identity and composition). -/
namespace OMA.S_mo_341508
structure Obj where
  n : ℕ
  cut : Fin (n+1) →o Fin 2
  norm : cut 0 = 0
structure Arr (a b : Obj) where
  f : Fin (b.n+1) →o Fin (a.n+1)
  pull : ∀ i, ((a.cut (f i)).val : ℤ) = (b.cut i).val + ((a.cut (f 0)).val : ℤ)
def idA (a : Obj) : Arr a a := ⟨OrderHom.id, by simp [a.norm]⟩
def comp {a b c : Obj} (f : Arr a b) (g : Arr b c) : Arr a c :=
  ⟨f.f.comp g.f, by intro i; change ((a.cut (f.f (g.f i))).val : ℤ) = _ + ((a.cut (f.f (g.f 0))).val : ℤ); rw [f.pull (g.f i), f.pull (g.f 0), g.pull i]; ring⟩
inductive Path : Obj → Obj → Type
 | nil (a) : Path a a
 | edge {a b} : Arr a b → Path a b
 | rev {a b} : Path a b → Path b a
 | join {a b c} : Path a b → Path b c → Path a c
inductive Homot : {a b : Obj} → Path a b → Path a b → Prop
 | refl {a b} (p : Path a b) : Homot p p
 | sym {a b} {p q : Path a b} : Homot p q → Homot q p
 | trans {a b} {p q r : Path a b} : Homot p q → Homot q r → Homot p r
 | inv {a b} {p q : Path a b} : Homot p q → Homot p.rev q.rev
 | mul {a b c} {p q : Path a b} {r s : Path b c} : Homot p q → Homot r s → Homot (p.join r) (q.join s)
 | assoc {a b c d} (p : Path a b) (q : Path b c) (r : Path c d) : Homot ((p.join q).join r) (p.join (q.join r))
 | left {a b} (p : Path a b) : Homot ((Path.nil a).join p) p
 | right {a b} (p : Path a b) : Homot (p.join (.nil b)) p
 | cancel {a b} (p : Path a b) : Homot (p.join p.rev) (.nil a)
 | cancel' {a b} (p : Path a b) : Homot (p.rev.join p) (.nil b)
 | ident (a) : Homot (.edge (idA a)) (.nil a)
 | triangle {a b c} (f : Arr a b) (g : Arr b c) : Homot ((Path.edge f).join (.edge g)) (.edge (comp f g))
theorem main : ∃ (a : Obj) (p : Path a a), ¬ Homot p (.nil a) := by sorry
end OMA.S_mo_341508
