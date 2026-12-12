import OMAStatements.S_mo_212111
import Mathlib

-- Problem: mo-212111
-- Upstream: https://mathoverflow.net/questions/212111
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_212111

namespace OMA.Aux_mo_212111

theorem vanish (T : CofiberHomotopyTriple) (h : IsConnective T) :
    ∀ k : ℤ, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
  obtain ⟨b, hb⟩ := h
  have bound (m : ℕ) : ∀ k : ℤ, k < b + m →
      Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
    induction m with
    | zero => simpa using hb
    | succ m ih =>
      intro k hk
      have lower : ∀ j < k, Subsingleton (T.G₁ j) ∧ Subsingleton (T.G₂ j) ∧
          Subsingleton (T.G' j) := fun j hj => ih j (by omega)
      let := T.inst₁ k
      let := T.inst₂ k
      let := T.inst' k
      have inj := (T.mv_bij k).1
      have hz (y : T.G₂ k) : y = 0 := by
        obtain ⟨x, hx⟩ := T.bottom_surj₁ k lower (T.α₂ k y)
        exact congrArg Prod.snd (inj (a₁ := (x, y)) (a₂ := (0, 0)) (by simp [hx]))
      have h₂ : Subsingleton (T.G₂ k) := ⟨fun x y => (hz x).trans (hz y).symm⟩
      have h' := T.bottom_zero₂ k lower h₂
      refine ⟨⟨fun x y => ?_⟩, h₂, h'⟩
      exact congrArg Prod.fst (inj (a₁ := (x, 0)) (a₂ := (y, 0)) (Subsingleton.elim _ _))
  exact fun k => bound (k - b + 1).toNat k (by omega)

def exampleTriple : CofiberHomotopyTriple.{0} where
  G₁ _ := ℤ
  G₂ _ := ℤ
  G' _ := ℤ × ℤ
  inst₁ _ := inferInstance
  inst₂ _ := inferInstance
  inst' _ := inferInstance
  α₁ _ := (AddMonoidHom.id ℤ).prod 0
  α₂ _ := (0 : ℤ →+ ℤ).prod (-(AddMonoidHom.id ℤ))
  mv_bij := by
    intro k
    change Function.Bijective (fun p : ℤ × ℤ => (p.1, (0 : ℤ)) - (0, -p.2))
    simp [Prod.mk_sub_mk]
    exact Function.bijective_id
  bottom_surj₁ := by
    intro n h
    exact (not_subsingleton ℤ (h (n-1) (by omega)).1).elim
  bottom_zero₂ := by
    intro n _ h
    exact (not_subsingleton ℤ h).elim

end OMA.Aux_mo_212111

open OMA.Aux_mo_212111

theorem OMA.solution : type_of% @OMA.S_mo_212111.main := by
  refine ⟨?_, ⟨?_, ?_⟩, vanish, ?_, ?_⟩
  · intro A B C _ _ _ f g hf
    let L := RingHom.fst A B
    let R := RingHom.snd A B
    let S := (f.comp L).eqLocus (g.comp R)
    refine ⟨(inferInstance : CommRing S), L.comp S.subtype, R.comp S.subtype,
      fun x => x.property, ?_, ?_, ?_⟩
    · intro b
      obtain ⟨a, ha⟩ := hf (g b)
      exact ⟨⟨(a,b), ha⟩, rfl⟩
    · intro a b hab
      exact ⟨⟨(a,b), hab⟩, ⟨rfl, rfl⟩, fun x hx => Subtype.ext (Prod.ext hx.1 hx.2)⟩
    · intro c
      obtain ⟨a, ha⟩ := hf c
      exact ⟨a, 0, by simp [ha]⟩
  · intro R S _ _ f M _ _ N _ _ B hf y
    obtain ⟨l, rfl⟩ := B.span y
    induction l with
    | nil => exact ⟨0, B.map_zero⟩
    | cons p l ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨r, hr⟩ := hf p.1
      exact ⟨r • p.2 + x, by rw [B.map_add, B.map_smul, hr, hx]; rfl⟩
  · intro R S _ _ f M _ _ N _ _ B h
    have hz (y : N) : y = 0 := by
      obtain ⟨l, rfl⟩ := B.span y
      induction l with
      | nil => rfl
      | cons p l ih =>
        simp only [List.map_cons, List.foldr_cons, ih, Subsingleton.elim p.2 (0 : M),
          B.map_zero, smul_zero, add_zero]
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro C D F R A
    exact ⟨⟨A.η, A.η_iso, A.η_nat, A.ε, fun Y =>
      A.ε_iso_of_cofiber_zero Y (vanish _ (A.cofiber_conn Y)), A.ε_nat⟩⟩
  · exact ⟨exampleTriple, fun _ =>
      ⟨not_subsingleton ℤ, not_subsingleton ℤ, not_subsingleton (ℤ × ℤ)⟩⟩
