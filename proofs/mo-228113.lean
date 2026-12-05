import OMAStatements.S_mo_228113
import Mathlib
open OMA.S_mo_228113
namespace Construction
inductive C (X : Type) where
| v (x : X)
| t | e | z
open C
private def m {X} (r : X → X → Prop) [DecidableRel r] : C X → C X → C X
| v x, v y => if r x y then e else z
| v _, t => e
| _, _ => z
private def sg {X} (r : X → X → Prop) [DecidableRel r] : Semigroup (C X) where
 mul := m r
 mul_assoc := by
   intro a b c
   change m r (m r a b) c = m r a (m r b c)
   cases a <;> cases b <;> cases c <;> simp only [m] <;> split_ifs <;> rfl
private theorem transfer {X S : Type} [Semigroup S] (r : X → X → Prop) (t e : S) (f : X → S) (inj : Function.Injective f) (dom : ∀ s, s*t=e ↔ ∃ x, f x = s) (rel : ∀ x y, r x y ↔ f x * f y = e) {n} (p : F MemAt n) (w : Fin n → X) : Holds (mi r) p w ↔ Holds (si t e) (tr p) (f ∘ w) := by
 induction p with
 | a a => cases a with
          | eq i j => exact inj.eq_iff.symm
          | mem i j => exact rel _ _
 | bot => rfl
 | imp _ _ ih jh => exact imp_congr (ih _) (jh _)
 | all p ih =>
   change (∀ x, Holds _ p (Fin.cons x w)) ↔ ∀ s, s*t=e → Holds _ (tr p) (Fin.cons s (f ∘ w))
   have env (x : X) : f ∘ Fin.cons x w = Fin.cons (f x) (f ∘ w) := by funext i; cases i using Fin.cases <;> rfl
   constructor
   · intro h s hs; obtain ⟨x,rfl⟩ := (dom s).mp hs; rw [← env]; exact (ih _).mp (h x)
   · intro h x; apply (ih _).mpr; rw [env]; exact h _ ((dom _).mpr ⟨_,rfl⟩)
end Construction
open Construction
theorem OMA.solution : type_of% @OMA.S_mo_228113.main := by
 classical
 intro T
 constructor
 · rintro ⟨X, ⟨x⟩, r, h⟩
   letI := sg r
   refine ⟨C X, inferInstance, C.t, C.e, ⟨C.v x,rfl⟩, ?_⟩
   intro p hp
   have H := transfer r C.t C.e C.v (fun _ _ h => C.v.inj h) (by
     intro s
     change m r s C.t = C.e ↔ ∃ x, C.v x = s
     cases s
     · constructor
       · intro _; exact ⟨_, rfl⟩
       · rintro ⟨x, h⟩; rfl
     · simp [m]
     · simp [m]
     · simp [m]) (by intro a b; change _ ↔ (if r a b then C.e else C.z) = (C.e : C X); split_ifs <;> simp_all) p (Fin.elim0 : Fin 0 → X)
   convert H.mp (h p hp) using 1
 · rintro ⟨S, inst, t, e, ⟨s, hs⟩, h⟩
   let X := {x : S // x*t=e}
   let r := fun x y : X => x.val*y.val=e
   refine ⟨X, ⟨⟨s,hs⟩⟩, r, ?_⟩
   intro p hp
   apply (transfer r t e Subtype.val Subtype.val_injective (by intro a; simp [X]) (by intros; rfl) p Fin.elim0).mpr
   convert h p hp using 1
