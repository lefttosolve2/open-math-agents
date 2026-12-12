import OMAStatements.S_mo_212111
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Init

-- Crux (for every universe u):
-- ∀ (T : CofiberHomotopyTriple.{u}), IsConnective T →
--   ∀ k : ℤ, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k)
-- The induction invariant is simultaneous vanishing in every degree below the current cutoff.

open OMA.S_mo_212111

universe u

private theorem connective_trivial (T : CofiberHomotopyTriple.{u}) (hT : IsConnective T) :
    ∀ k : ℤ, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
  obtain ⟨lower, belowLower⟩ := hT
  have step (n : ℤ)
      (below : ∀ k < n, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧
        Subsingleton (T.G' k)) :
      Subsingleton (T.G₁ n) ∧ Subsingleton (T.G₂ n) ∧ Subsingleton (T.G' n) := by
    letI := T.inst₁ n
    letI := T.inst₂ n
    letI := T.inst' n
    have mv := (T.mv_bij n).1
    have zero₂ (y : T.G₂ n) : y = 0 := by
      obtain ⟨x, hx⟩ := T.bottom_surj₁ n below (T.α₂ n y)
      have pairEq : (x, y) = ((0 : T.G₁ n), (0 : T.G₂ n)) := by
        apply mv
        change T.α₁ n x - T.α₂ n y = T.α₁ n 0 - T.α₂ n 0
        simp [hx]
      exact congrArg Prod.snd pairEq
    have trivial₂ : Subsingleton (T.G₂ n) :=
      ⟨fun y z => (zero₂ y).trans (zero₂ z).symm⟩
    letI trivial' : Subsingleton (T.G' n) := T.bottom_zero₂ n below trivial₂
    refine ⟨⟨?_⟩, trivial₂, trivial'⟩
    intro x y
    have pairEq : (x, (0 : T.G₂ n)) = (y, 0) := mv (Subsingleton.elim _ _)
    exact congrArg Prod.fst pairEq
  have belowCutoff (d : ℕ) : ∀ k < lower + (d : ℤ),
      Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
    induction d with
    | zero => simpa using belowLower
    | succ d ih =>
      intro k hk
      by_cases h : k < lower + (d : ℤ)
      · exact ih k h
      · have he : k = lower + (d : ℤ) := by omega
        subst k
        exact step _ ih
  intro k
  apply belowCutoff ((k - lower).toNat + 1)
  omega

private theorem intNotSubsingleton : ¬ Subsingleton ℤ := by
  intro h
  letI := h
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

private def constantTriple : CofiberHomotopyTriple.{0} where
  G₁ := fun _ => ℤ
  G₂ := fun _ => ℤ
  G' := fun _ => ℤ × ℤ
  inst₁ := fun _ => inferInstance
  inst₂ := fun _ => inferInstance
  inst' := fun _ => inferInstance
  α₁ := fun _ => AddMonoidHom.inl ℤ ℤ
  α₂ := fun _ => AddMonoidHom.inr ℤ ℤ
  mv_bij := by
    intro k
    change Function.Bijective (fun p : ℤ × ℤ => (p.1, (0 : ℤ)) - (0, p.2))
    have eval (p : ℤ × ℤ) : (p.1, (0 : ℤ)) - (0, p.2) = (p.1, -p.2) := by
      change (p.1 - 0, (0 : ℤ) - p.2) = _
      rw [sub_zero, zero_sub]
    have inv : Function.Involutive (fun p : ℤ × ℤ => (p.1, (0 : ℤ)) - (0, p.2)) := by
      intro p
      simp [eval]
    exact inv.bijective
  bottom_surj₁ n below := (intNotSubsingleton (below (n - 1) (by omega)).1).elim
  bottom_zero₂ n below _ := (intNotSubsingleton (below (n - 1) (by omega)).1).elim

theorem OMA.solution : type_of% @OMA.S_mo_212111.main := by
  refine ⟨?_, ⟨?_, ?_⟩, connective_trivial, ?_, ?_⟩
  · intro R₁ R₂ R' _ _ _ f₁ f₂ hf
    let fst := RingHom.fst R₁ R₂
    let snd := RingHom.snd R₁ R₂
    let S : Subring (R₁ × R₂) := (f₁.comp fst).eqLocus (f₂.comp snd)
    let inst : CommRing ↥S := inferInstance
    refine ⟨inst, fst.comp S.subtype, snd.comp S.subtype, ?_, ?_, ?_, ?_⟩
    · intro x
      exact x.2
    · intro b
      obtain ⟨a, ha⟩ := hf (f₂ b)
      exact ⟨⟨(a, b), ha⟩, rfl⟩
    · intro a b hab
      refine ⟨⟨(a, b), hab⟩, ⟨rfl, rfl⟩, ?_⟩
      intro y hy
      exact Subtype.ext (Prod.ext hy.1 hy.2)
    · intro r
      obtain ⟨a, ha⟩ := hf r
      exact ⟨a, 0, by rw [ha, map_zero, sub_zero]⟩
  · intro R R' _ _ f M _ _ M' _ _ B hf m'
    obtain ⟨l, rfl⟩ := B.span m'
    induction l with
    | nil => exact ⟨0, B.map_zero⟩
    | cons p l ih =>
      obtain ⟨r, hr⟩ := hf p.1
      obtain ⟨m, hm⟩ := ih
      exact ⟨r • p.2 + m, by simp only [List.map_cons, List.foldr_cons,
        B.map_add, B.map_smul, hr, hm]⟩
  · intro R R' _ _ f M _ _ M' _ _ B hM
    letI := hM
    have imageZero (m' : M') : m' = 0 := by
      obtain ⟨l, rfl⟩ := B.span m'
      induction l with
      | nil => rfl
      | cons p l ih =>
        have hp : p.2 = 0 := Subsingleton.elim _ _
        simp [hp, B.map_zero, ih]
    exact ⟨fun x y => (imageZero x).trans (imageZero y).symm⟩
  · intro C D F R adj
    exact ⟨{
      η := adj.η
      η_iso := adj.η_iso
      η_nat := adj.η_nat
      ε := adj.ε
      ε_iso := fun Y => adj.ε_iso_of_cofiber_zero Y
        (connective_trivial (adj.cofiber Y) (adj.cofiber_conn Y))
      ε_nat := adj.ε_nat
    }⟩
  · refine ⟨constantTriple, fun _ => ⟨intNotSubsingleton, intNotSubsingleton, ?_⟩⟩
    change ¬ Subsingleton (ℤ × ℤ)
    intro h
    letI := h
    have e := Subsingleton.elim ((0 : ℤ), (0 : ℤ)) (1, 0)
    exact zero_ne_one (congrArg Prod.fst e)
