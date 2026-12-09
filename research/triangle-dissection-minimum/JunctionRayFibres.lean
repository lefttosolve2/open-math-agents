import LatticeDissectionEdges

open Fig8
namespace TriLower.JunctionRay

abbrev Point := ℤ × ℤ

def bary (p : Point) : Fin 3 → ℤ := ![-p.1-p.2,p.1,p.2]
def base (t : Tile) : Fin 3 → ℤ := ![-t.a-t.b-t.d,t.a,t.b]
def corner (t : Tile) : Fin 3 → Point :=
  ![(t.a,t.b),(t.a+t.d,t.b),(t.a,t.b+t.d)]

theorem corner_height (t : Tile) (r i : Fin 3) :
    bary (corner t r) i = base t i + (if i=r then t.d else 0) := by
  fin_cases r <;> fin_cases i <;> simp [bary,base,corner] <;> omega

/-- The charge travels from a corner of the longer tile to an interior point of
one of its sides. Exactly one barycentric coordinate decreases along the ray. -/
structure Trace (source target : Point) (decreasing : Fin 3) (t : Tile) where
  start : Fin 3
  finish : Fin 3
  different : start ≠ finish
  origin : corner t start = source
  beyond : bary (corner t finish) decreasing < bary target decreasing
  within : ∀ i, min (base t i) (base t i + t.d) ≤ bary target i ∧
    bary target i ≤ max (base t i) (base t i + t.d)
  face : ∀ i, bary target i = base t i ↔ i≠start ∧ i≠finish
  decrease : ∀ i, bary target i < bary source i ↔ i=decreasing

theorem same_source {p p' q : Point} {r r' : Fin 3} {t : Tile}
    (a : Trace p q r t) (b : Trace p' q r' t)
    (order : (a.start<a.finish) ↔ (b.start<b.finish)) : p=p' ∧ r=r' := by
  have pair_eq (i : Fin 3) : (i=a.start ∨ i=a.finish) ↔ (i=b.start ∨ i=b.finish) := by
    have h := (a.face i).symm.trans (b.face i)
    tauto
  have hs := (pair_eq a.start).mp (Or.inl rfl)
  have he := (pair_eq a.finish).mp (Or.inr rfl)
  have fst : a.start=b.start := by
    rcases hs with h|h
    · exact h
    rcases he with g|g
    · by_cases lt : a.start<a.finish
      · exact (lt_asymm (order.mp lt) (g ▸ h ▸ lt)).elim
      · have back := lt_of_le_of_ne (le_of_not_gt lt) a.different.symm
        exact (lt_asymm back (order.mpr (h ▸ g ▸ back))).elim
    · exact (a.different (h.trans g.symm)).elim
  obtain rfl : p=p' := a.origin.symm.trans ((congrArg (corner t) fst).trans b.origin)
  exact ⟨rfl,(b.decrease r).mp ((a.decrease r).mpr rfl)⟩

/-- Once the target identifies a unique through tile, one bit distinguishes the
two possible origins for all charges received at that target. -/
theorem charge_embedding {k : ℕ} {J : Type*} (source : Fin k ↪ Point)
    (target : J → Point) (through : J → Tile) (hit : Fin k × Fin 3 → J)
    (trace : ∀ u : Fin k × Fin 3, Trace (source u.1) (target (hit u)) u.2 (through (hit u))) :
    Nonempty ((Fin k × Fin 3) ↪ (J × Bool)) := by
  let code (u : Fin k × Fin 3) := (hit u,decide ((trace u).start<(trace u).finish))
  refine ⟨⟨code,?_⟩⟩
  intro u v e
  have z : hit u=hit v := congrArg Prod.fst e
  have order : ((trace u).start<(trace u).finish) ↔ ((trace v).start<(trace v).finish) := by
    simpa [code] using congrArg Prod.snd e
  have identify {i j : J} {p p' : Point} {r r' : Fin 3}
      (a : Trace p (target i) r (through i)) (b : Trace p' (target j) r' (through j))
      (eq : i=j) (ord : (a.start<a.finish) ↔ (b.start<b.finish)) : p=p' ∧ r=r' := by
    subst j
    exact same_source a b ord
  have h := identify (trace u) (trace v) z order
  exact Prod.ext (source.injective h.1) h.2

end TriLower.JunctionRay
#print axioms TriLower.JunctionRay.charge_embedding
