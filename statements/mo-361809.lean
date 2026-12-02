import Mathlib
/-! # Primitive ideals of inductive limits of C*-algebras
https://mathoverflow.net/questions/361809

We test the universal assertion on a class of finite dimensional systems: the first
stage is the diagonal algebra ℂ², all subsequent stages are M₂(ℂ), and after the
first connecting star-homomorphism all maps are identities. The colimit is thus
M₂(ℂ) with the identity tail cocone. In finite direct sums of full matrix algebras
the primitive ideals are exactly the kernels of the block projections. All these
ideals are modular. We represent ideals by their underlying sets.
-/
namespace OMA.S_mo_361809
abbrev D := Fin 2 → ℂ
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev Stage : ℕ → Type
  | 0 => D
  | _ + 1 => M

def link (f : D →⋆ₐ[ℂ] M) : (n : ℕ) → Stage n → Stage (n+1)
  | 0 => f
  | _ + 1 => id

def toLimit (f : D →⋆ₐ[ℂ] M) : (n : ℕ) → Stage n → M
  | 0 => f
  | _ + 1 => id

def PrimitiveAt : (n : ℕ) → Set (Stage n) → Prop
  | 0, S => ∃ i : Fin 2, S = {x : D | x i = 0}
  | _ + 1, S => S = {0}

theorem main : ∀ (f : D →⋆ₐ[ℂ] M), ∃ I : (n : ℕ) → Set (Stage n),
    (∀ n, PrimitiveAt n (I n)) ∧ (∀ n, Set.MapsTo (link f n) (I n) (I (n+1))) ∧
    closure (⋃ n, toLimit f n '' I n) = {0} := by sorry
end OMA.S_mo_361809
