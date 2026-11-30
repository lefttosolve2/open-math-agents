import OMAStatements.S_mo_154342
import Mathlib

/-! A synchronization gadget (suggested by swarm reviewer alg-4) reduces the system to a
loop of exponent two; its quadrangle completion then rules out group isotopes. The finite
model is the Steiner loop on the affine plane of order three with an identity adjoined.
Question: A.B., https://mathoverflow.net/questions/154342 . -/

open OMA.S_mo_154342
namespace MO154342
open Term

private def sync (i : ℕ) : Constraint := .eqn
  (app 4 (app i (var 0) (var 1)) (var 2)) (app 5 (app 6 (var 0) (var 1)) (var 2))
private def leq : Constraint := .eqn
  (app 1 (app 0 (var 0) (var 0)) (app 2 (var 0) (var 1))) (app 3 (var 0) (var 1))
private def req : Constraint := .eqn
  (app 1 (app 2 (var 0) (var 1)) (app 0 (var 0) (var 0))) (app 3 (var 0) (var 1))
private def cs : List Constraint := [sync 0,sync 1,sync 2,sync 3,leq,req,.noCompletion 0 1 2]

private def table : Op (Fin 10) := ![
 ![9,2,1,6,8,7,3,5,4,0], ![2,9,0,8,7,6,5,4,3,1], ![1,0,9,7,6,8,4,3,5,2],
 ![6,8,7,9,5,4,0,2,1,3], ![8,7,6,5,9,3,2,1,0,4], ![7,6,8,4,3,9,1,0,2,5],
 ![3,5,4,0,2,1,9,8,7,6], ![5,4,3,2,1,0,8,9,6,7], ![4,3,5,1,0,2,7,6,9,8],
 ![0,1,2,3,4,5,6,7,8,9]]

private theorem tableLatin : Latin table := by
  have h : ∀ a b : Fin 10, table a (table a b) = b ∧ table (table b a) a = b := by decide
  constructor <;> intro a
  · have ha : Function.Involutive (table a) := fun x => (h a x).1
    exact ⟨ha.injective, ha.surjective⟩
  · have ha : Function.Involutive (fun x => table x a) := fun x => (h a x).2
    exact ⟨ha.injective, ha.surjective⟩

private theorem model : Models cs (fun _ => table) := by
  have hs : ∀ a : Fin 10, table a a = 9 := by decide
  have he : ∀ a : Fin 10, table 9 a = a ∧ table a 9 = a := by decide
  refine ⟨inferInstance,fun _ => tableLatin,?_⟩
  intro c hc
  simp only [cs,List.mem_cons,List.mem_nil_iff,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try { intro v; rfl }
  · intro v
    change table (table (v 0) (v 0)) _ = _
    rw [hs]; exact (he _).1
  · intro v
    change table _ (table (v 0) (v 0)) = _
    rw [hs]; exact (he _).2
  · rintro ⟨f, _, hf⟩
    have h (x z : Fin 10) : f x z = table x z := by
      simpa only [(he x).2,(he z).1] using hf x 9 z
    have h' := hf 0 1 3
    rw [h] at h'
    exact (by decide : table (table 0 1) (table 1 3) ≠ table 0 3) h'

private theorem isotopeAssoc {S : Type} (q : Op S) (e : S)
    (he : ∀ x, q e x = x ∧ q x e = x) (hg : GroupIsotope q) :
    ∀ x y z, q (q x y) z = q x (q y z) := by
  obtain ⟨g,a,b,c,h⟩ := hg
  letI : Group S := g
  change ∀ x y, c (q x y) = a x * b y at h
  have ha (x) : a x = c x * (b e)⁻¹ := by
    have hx := h x e
    rw [(he x).2] at hx
    rw [hx,mul_assoc,mul_inv_cancel, mul_one]
  have hb (y) : b y = (a e)⁻¹ * c y := by
    have hy := h e y
    rw [(he y).1] at hy
    rw [hy,← mul_assoc,inv_mul_cancel,one_mul]
  have hc (x y) : c (q x y) = c x * (b e)⁻¹ * ((a e)⁻¹ * c y) := (h x y).trans (congrArg₂ (· * ·) (ha x) (hb y))
  intro x y z
  apply c.injective
  simp only [hc,mul_assoc]

private theorem forced {S : Type} (q : ℕ → Op S) (m : Models cs q) : ¬ GroupIsotope (q 0) := by
  obtain ⟨⟨e₀⟩,latin,hm⟩ := m
  have hh (i : ℕ) (hi : sync i ∈ cs) (x y : S) : q 4 (q i x y) e₀ = q 5 (q 6 x y) e₀ := by
    let v : ℕ → S := fun j => if j = 0 then x else if j = 1 then y else e₀
    exact hm _ hi v
  have same (i : ℕ) (hi : sync i ∈ cs) : q i = q 0 := by
    funext x y
    exact ((latin 4).2 e₀).1 ((hh i hi x y).trans (hh 0 (by simp [cs]) x y).symm)
  have h1 := same 1 (by simp [cs])
  have h2 := same 2 (by simp [cs])
  have h3 := same 3 (by simp [cs])
  have idxy (x y : S) : q 0 (q 0 x x) y = y ∧ q 0 y (q 0 x x) = y := by
    obtain ⟨z,rfl⟩ := ((latin 0).1 x).2 y
    let v : ℕ → S := fun j => if j = 0 then x else z
    have hl := hm leq (by simp [cs]) v
    have hr := hm req (by simp [cs]) v
    change q 1 (q 0 x x) (q 2 x z) = q 3 x z at hl
    change q 1 (q 2 x z) (q 0 x x) = q 3 x z at hr
    simpa only [h1,h2,h3] using And.intro hl hr
  let e := q 0 e₀ e₀
  have he := idxy e₀
  have sq (x) : q 0 x x = e := ((he _).2).symm.trans ((idxy x e).1)
  intro hg
  have ha := isotopeAssoc (q 0) e he hg
  apply hm (.noCompletion 0 1 2) (by simp [cs])
  refine ⟨q 0,latin 0,?_⟩
  intro x y z
  rw [h1,h2,ha,← ha y y z,sq,(he z).1]
end MO154342

open MO154342 in
theorem OMA.solution : type_of% @OMA.S_mo_154342.main := by
  refine ⟨cs, ?_, ⟨Fin 10,fun _ => table,model⟩, ?_⟩
  · intro c hc
    simp only [cs,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Constraint.Valid,sync,leq,req,Constraint.ops,Term.ops,Term.vars] <;> decide
  · intro S q m
    exact ⟨.noCompletion 0 1 2,by simp [cs],0,by decide,forced q m⟩
