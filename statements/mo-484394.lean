import Mathlib

/-!
# Supersingular quadratic twists with unbounded characteristic torsion

Source: https://mathoverflow.net/questions/484394 (user 123935)
Credit: @asternberg

Over the single field 𝔽₂₃(t) twist y²=x³−x by 1+t^(5^m). Equivalently
take y²=x³−(1+t^(5^m))² x. These are supersingular and isotrivial.
The isotrivial BSD formula applies unconditionally (Ulmer, Elliptic
curves over function fields, I.12.1–2). Here are the arithmetic
certificates for that formula and the growth in 23-torsion itself.

The double cover has genus g(m). At the next stage the Prym numerator
has degree d=4·5^m. The power permutation below identifies the affine
point counts up to extension degree d−1. Thus the relative numerator
is 1+23^(d/2) T^d by the top coefficient. Evaluate the product at
both normalized Frobenius eigenvalues of the constant elliptic curve.
There are m+2 closed I₀* places of Tamagawa number four (the order
test counts the cyclotomic factors), height g(m)+1 and four torsion
points. The final assertion works for any finite abelian groups with
these BSD orders and the degree-five restriction/corestriction law.
It gives ≥23^m elements killed by 23, including zero.
-/

namespace OMA.S_mo_484394

def genus (m : ℕ) := (5^m-1)/2
def degreeStep (i : ℕ) := 4*5^i

noncomputable def numerator (m : ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ Finset.range m, (1 + (23:ℂ)^(2*5^i) * z^(degreeStep i))

def killed (G : Type) [AddCommGroup G] : AddSubgroup G :=
  (nsmulAddMonoidHom (α:=G) 23).ker

theorem main :
    (∑ x : ZMod 23, ∑ y : ZMod 23, if y^2 = x^3-x then 1 else 0 : ℕ) = 23 ∧
    (∀ m : ℕ, 2*genus m+1 = 5^m ∧
      2*genus (m+1) = 2*genus m + degreeStep m ∧
      ∀ r : ℕ, 5^(m+1) ∣ 23^r-1 ↔ degreeStep m ∣ r) ∧
    (∀ m r : ℕ, 0 < r → r < degreeStep m →
      ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 23^r →
        ∃ σ : Equiv.Perm F, ∀ x, (σ x)^(5^m) = x^(5^(m+1))) ∧
    (∀ (z : ℂ), z^2 = -23 → ∀ m : ℕ,
      numerator m (z/23) * numerator m (-z/23) = 4^m) ∧
    (∀ m N : ℕ, 4^m * 4^2 * 23^(genus m) = N * 4^(m+2) → N = 23^(genus m)) ∧
    ∀ (G : ℕ → Type) [∀ m, AddCommGroup (G m)] [∀ m, Finite (G m)],
      (∀ m, Nat.card (G m) = 23^(genus m)) →
      (∀ m, ∃ (u : G m →+ G (m+1)) (v : G (m+1) →+ G m), ∀ x, v (u x) = 5 • x) →
      ∀ m, 23^m ≤ Nat.card (killed (G m)) := by
  sorry

end OMA.S_mo_484394
