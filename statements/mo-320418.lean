import Mathlib

/-!
# The kernel of the rectangular map, with its full conjugation module

Source: https://mathoverflow.net/questions/320418 (CC BY-SA)
Credit: @czm111111

Use the presentation by cells of the rectangle. A variety is specified by
any set of group words in countably many variables. Each law is imposed
under every substitution. This includes no laws at all and the laws of
nilpotency of any class. In a variety with an exponent law the column
groups are understood relatively, i.e. with the same law imposed.

Write F for the free group on the cells. N imposes the laws and makes
each column abelian. Thus F/N is the verbal coproduct in the question.
R has an independent set of normal generators given by the laws and
commutators between different rows. The answer is R/N for the kernel
and R/(N [R,R]) for its abelianization, acted on by the product of the
row groups via word conjugation. We specify the quotient maps by their
values, surjectivity and exact kernels. In particular the abelianization
retains the action of the product, even when it is nontrivial.

Partial injections on rows and partial maps on columns include insertion
and deletion. The last assertions give functoriality directly on the
word presentations. A missing cell is sent to the identity.
-/

noncomputable section

namespace OMA.S_mo_320418

open scoped commutatorElement
open Subgroup

abbrev Laws := Set (FreeGroup ℕ)
abbrev Words (k l : ℕ) := FreeGroup (Fin k × Fin l)

def instancesOf (L : Laws) (X : Type) : Set (FreeGroup X) :=
  {x | ∃ w ∈ L, ∃ f : FreeGroup ℕ →* FreeGroup X, f w = x}

abbrev RelFree (L : Laws) (l : ℕ) :=
  FreeGroup (Fin l) ⧸ normalClosure (instancesOf L (Fin l))

abbrev ProductRows (L : Laws) (k l : ℕ) := Fin k → RelFree L l

variable {k l : ℕ}

def row (i : Fin k) : FreeGroup (Fin l) →* Words k l :=
  FreeGroup.map (fun j => (i, j))

def columnRelations (k l : ℕ) : Set (Words k l) :=
  {x | ∃ (i i' : Fin k) (j : Fin l), ⁅FreeGroup.of (i,j), FreeGroup.of (i',j)⁆ = x}

def mixed (k l : ℕ) : Set (Words k l) :=
  {x | ∃ i i' : Fin k, i ≠ i' ∧ ∃ u v : FreeGroup (Fin l), ⁅row i u, row i' v⁆ = x}

def N (L : Laws) (k l : ℕ) : Subgroup (Words k l) :=
  normalClosure (instancesOf L _ ∪ columnRelations k l)

def R (L : Laws) (k l : ℕ) : Subgroup (Words k l) :=
  normalClosure (instancesOf L _ ∪ mixed k l)

instance normalN (L : Laws) (k l : ℕ) : (N L k l).Normal := by
  unfold N
  infer_instance

instance normalR (L : Laws) (k l : ℕ) : (R L k l).Normal := by
  unfold R
  infer_instance

abbrev Source (L : Laws) (k l : ℕ) := Words k l ⧸ N L k l

def readRow (i : Fin k) : Words k l →* FreeGroup (Fin l) :=
  FreeGroup.lift (fun a => if i = a.1 then FreeGroup.of a.2 else 1)

def project (L : Laws) (k l : ℕ) : Words k l →* ProductRows L k l :=
  MonoidHom.pi fun i => (QuotientGroup.mk' _).comp (readRow i)

def renameCells {k' l' : ℕ} (f : Fin k → Option (Fin k')) (g : Fin l → Option (Fin l')) :
    Words k l →* Words k' l' :=
  FreeGroup.lift fun a =>
    match f a.1, g a.2 with
    | some i, some j => FreeGroup.of (i, j)
    | _, _ => 1

theorem main :
    (∀ (L : Laws) (k l : ℕ),
      (project L k l).ker = R L k l ∧ N L k l ≤ R L k l ∧
      ∃ p : Source L k l →* ProductRows L k l,
        Function.Surjective p ∧
        (∀ x, p (QuotientGroup.mk' (N L k l) x) = project L k l x) ∧
        ∃ q : R L k l →* p.ker,
          (∀ r, (q r).val = QuotientGroup.mk' (N L k l) r.val) ∧
          Function.Surjective q ∧ q.ker = (N L k l).comap (R L k l).subtype ∧
          let a := Abelianization.of.comp q
          Function.Surjective a ∧
          a.ker = (N L k l).comap (R L k l).subtype ⊔ commutator (R L k l) ∧
          ∃ action : ProductRows L k l →* MulAut (Abelianization p.ker),
            ∀ (x : Words k l) (r : R L k l),
              action (project L k l x) (a r) = a (MulAut.conjNormal x r)) ∧
    (∀ (L : Laws) (k l k' l' : ℕ) (f : Fin k → Option (Fin k')) (g : Fin l → Option (Fin l')),
      (∀ i j r, f i = some r → f j = some r → i = j) →
        N L k l ≤ (N L k' l').comap (renameCells f g) ∧
        R L k l ≤ (R L k' l').comap (renameCells f g)) ∧
    (∀ (k l : ℕ), renameCells (@some (Fin k)) (@some (Fin l)) = MonoidHom.id _) ∧
    (∀ (k l k' l' k'' l'' : ℕ)
      (f : Fin k → Option (Fin k')) (g : Fin l → Option (Fin l'))
      (u : Fin k' → Option (Fin k'')) (v : Fin l' → Option (Fin l'')),
      (renameCells u v).comp (renameCells f g) =
        renameCells (fun i => (f i).bind u) (fun j => (g j).bind v)) := by
  sorry

end OMA.S_mo_320418

end
