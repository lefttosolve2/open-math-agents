import Mathlib

/-!
# A condition between isogeny and polarized isomorphism of Jacobians

Source: https://mathoverflow.net/questions/515582 (user593219)
Credit: @asternberg

Ask for an isogeny u with Rosati adjoint v such that S = vu−2 is
an involution (S²=1), excluding S=1. Equivalently vu is killed by
(X−1)(X−3) and is not scalar 3. Polarized isomorphisms have S=−1.
Otherwise S and its counterpart S' on the target are noncentral
polarization-preserving involutions. Torelli gives curve involutions.
Their minus factors im(1−S), im(1−S') are isomorphic by u and v, even
with their restricted polarizations. On the plus factors the multiplier
is 3. Thus one gets a common quotient-Jacobian or Prym factor.

We check the identities on geometric points, including surjectivity
onto the common factor. The finite-field data witness strictness twice
already in genus two. Glue A to B on their 2-torsion, then replace B
by B' via a 3-isogeny, or replace both by A',B'. The singly changed
pair has multipliers (1,3). In the doubly changed pair neither elliptic
factor can be shared. Vélu's formulas below use a cyclic kernel ±P,0.
-/

namespace OMA.S_mo_515582

def refl {A B : Type} [AddCommGroup A] [AddCommGroup B] (u : A →+ B) (v : B →+ A) :
    A →+ A := v.comp u - nsmulAddMonoidHom 2

abbrev K := ZMod 31

def dataOK (a b j : K) (N : ℕ) : Prop :=
  4*a^3+27*b^2 ≠ 0 ∧ j*(4*a^3+27*b^2) = 1728*4*a^3 ∧
  (∑ x : K, if x^3+a*x+b=0 then 1 else 0 : ℕ) = 3 ∧
  (∑ x : K, ∑ y : K, if y^2=x^3+a*x+b then 1 else 0 : ℕ) + 1 = N

def velu (a b x y a' b' : K) : Prop :=
  y ≠ 0 ∧ y^2 = x^3+a*x+b ∧ 3*x^4 + 6*a*x^2 + 12*b*x - a^2 = 0 ∧
  a' = a - 10*(3*x^2+a) ∧ b' = b - 14*(5*x^3 + 3*a*x + 2*b)

theorem main :
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (u : A →+ B) (v : B →+ A),
      Function.Surjective u → Function.Surjective v →
      let S := refl u v
      let T := refl v u
      (∀ a, S (S a) = a) →
        (∀ b, T (T b) = b) ∧ (∀ a, T (u a) = u (S a)) ∧
        (∀ b, S (v b) = v (T b)) ∧
        Set.BijOn u (Set.range fun a => a - S a) (Set.range fun b => b - T b) ∧
        (∀ a, v (u (a-S a)) = a-S a ∧ v (u (a+S a)) = 3 • (a+S a)) ∧
        (∀ b, u (v (b-T b)) = b-T b ∧ u (v (b+T b)) = 3 • (b+T b)) ∧
        ((∀ a, S a = a) ↔ ∀ b, T b = b) ∧
        ((∀ a, S a = -a) ↔ ∀ b, T b = -b)) ∧
    dataOK 3 17 11 24 ∧ dataOK 24 15 17 24 ∧ velu 3 17 12 13 24 15 ∧
    dataOK 0 1 0 36 ∧ dataOK 9 5 28 36 ∧ velu 0 1 3 11 9 5 := by
  sorry

end OMA.S_mo_515582
