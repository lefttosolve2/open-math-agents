import OMAStatements.S_mo_461362

-- Reduction mo-461362.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_461362_R1

open OMA.S_mo_461362

def H1 : Prop := (∀ (K : Type*) [CommRing K] (c : Fin 10 → K) (u v w : K),
      let h := cubic c u v w
      (h^2)^2 = cubic c (h*u) (h*v) (h*w))

def H2 : Prop := (∀ (K : Type*) [CommRing K] (c : Fin 10 → K) (u v t : K),
      let P := chart c u v t
      P.2.2.2^2 = cubic c P.1 P.2.1 P.2.2.1)

def H3 : Prop := (∀ (K : Type*) [Field K] (c : Fin 10 → K) (x y z w : K),
      z ≠ 0 → w ≠ 0 → w^2 = cubic c x y z →
      chart c (x/z) (y/z) (z^2/w) = (x,y,z,w))

def H4 : Prop := (∀ (K : Type*) [Field K] (c : Fin 10 → K) (u v t : K),
      t ≠ 0 → cubic c u v 1 ≠ 0 →
      let P := chart c u v t
      (P.1/P.2.2.1, P.2.1/P.2.2.1, P.2.2.1^2/P.2.2.2) = (u,v,t))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_461362.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_461362_R1
