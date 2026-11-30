import OMAStatements.S_mo_427464
import Mathlib

/-!
(⇒) By induction on walks, `hol B p = (g x)⁻¹ * hol A p * g y`; take `c = g v`.
(⇐) Pick in each component (the classes of "joined by a walk") a base vertex `r x` and a walk
`q x` from it to `x`, and put `g x = (hol A (q x))⁻¹ * c (r x) * hol B (q x)`. The loop condition at
the base shows that this value does not depend on the walk, and comparing the walks to `s e` and
to `t e` through `e` gives `B e = (g (s e))⁻¹ * A e * g (t e)`.
-/

open OMA.S_mo_427464

namespace PF6_427464

theorem hol_conj {V E G : Type} [Group G] {s t : E → V} (A B : E → G) (g : V → G)
    (hg : ∀ e, B e = (g (s e))⁻¹ * A e * g (t e)) :
    ∀ {x y : V} (p : Walk s t x y), hol B p = (g x)⁻¹ * hol A p * g y := by
  intro x y p
  induction p with
  | nil v => simp [hol]
  | edge e => simp only [hol]; exact hg e
  | append p q ihp ihq => simp only [hol]; rw [ihp, ihq]; group
  | reverse p ih => simp only [hol]; rw [ih]; group

def reach {V E : Type} (s t : E → V) : Setoid V where
  r x y := Nonempty (Walk s t x y)
  iseqv := ⟨fun x => ⟨.nil x⟩, fun ⟨p⟩ => ⟨.reverse p⟩, fun ⟨p⟩ ⟨q⟩ => ⟨.append p q⟩⟩

end PF6_427464

open PF6_427464 in
theorem OMA.solution : type_of% @OMA.S_mo_427464.main := by
  intro V E G _ _ _ _ s t A B
  constructor
  · rintro ⟨g, hg⟩ v
    exact ⟨g v, fun p => hol_conj A B g hg p⟩
  · intro hc
    choose c hc using hc
    classical
    let S := reach s t
    let r : V → V := fun x => (Quotient.mk S x).out
    have hq : ∀ x, Nonempty (Walk s t (r x) x) := fun x => Quotient.mk_out (s := S) x
    let q : ∀ x, Walk s t (r x) x := fun x => Classical.choice (hq x)
    let g : V → G := fun x => (hol A (q x))⁻¹ * c (r x) * hol B (q x)
    have L : ∀ (b x : V) (w1 w2 : Walk s t b x),
        (hol A w1)⁻¹ * c b * hol B w1 = (hol A w2)⁻¹ * c b * hol B w2 := by
      intro b x w1 w2
      have h := hc b (.append w1 (.reverse w2))
      simp only [hol] at h
      have h' : hol B w1 = (c b)⁻¹ * hol A w1 * (hol A w2)⁻¹ * c b * hol B w2 := by
        calc hol B w1 = (hol B w1 * (hol B w2)⁻¹) * hol B w2 := by group
          _ = _ := by rw [h]; group
      rw [h']; group
    have gw : ∀ (x b : V), r x = b → ∀ w : Walk s t b x, g x = (hol A w)⁻¹ * c b * hol B w := by
      rintro x b rfl w
      exact L _ _ (q x) w
    refine ⟨g, fun e => ?_⟩
    have hr : r (t e) = r (s e) := by
      show (Quotient.mk S (t e)).out = (Quotient.mk S (s e)).out
      rw [Quotient.sound (show S.r (t e) (s e) from ⟨.reverse (.edge e)⟩)]
    have h1 := gw (t e) (r (s e)) hr (.append (q (s e)) (.edge e))
    have h2 : g (s e) = (hol A (q (s e)))⁻¹ * c (r (s e)) * hol B (q (s e)) := rfl
    simp only [hol] at h1
    rw [h1, h2]
    group
