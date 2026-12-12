import OMAStatements.S_mo_285640
import Mathlib
-- Credit: @pankajarm

namespace OMA.X186w6C

open OMA.S_mo_285640

theorem part1a (W A : AbelianCharGroup) (ψ : CharGroupIso W A) (I : LocalInvData A)
    (η : W.Carrier → A.Carrier) :
    (IsBijective η ∧ PreservesInv I ψ η) ↔
      ∃ σ : A.Carrier → A.Carrier,
        IsBijective σ ∧ (∀ a : A.Carrier, I.eval (σ a) = I.eval a) ∧
        η = fun ρ => σ (ψ.toFun ρ) := by
  constructor
  · rintro ⟨⟨g, hg1, hg2⟩, hp⟩
    refine ⟨fun a => η (ψ.invFun a), ⟨fun a => ψ.toFun (g a), ?_, ?_⟩, ?_, ?_⟩
    · intro a; simp [hg1, ψ.right_inv]
    · intro a; simp [ψ.left_inv, hg2]
    · intro a; rw [hp, ψ.right_inv]
    · funext ρ; simp [ψ.left_inv]
  · rintro ⟨σ, ⟨g, hg1, hg2⟩, hσ, rfl⟩
    refine ⟨⟨fun a => ψ.invFun (g a), ?_, ?_⟩, ?_⟩
    · intro x; simp [hg1, ψ.left_inv]
    · intro y; simp [ψ.right_inv, hg2]
    · intro ρ; exact hσ _

theorem part1b (W A : AbelianCharGroup) (dec : ∀ x y : A.Carrier, Decidable (x = y))
    (ψ : CharGroupIso W A) (I : LocalInvData A) :
    ((∀ η : W.Carrier → A.Carrier,
          IsBijective η → PreservesInv I ψ η → η = ψ.toFun) ↔
        (∀ a b : A.Carrier, I.eval a = I.eval b → a = b)) := by
  constructor
  · intro h a b hab
    let σ : A.Carrier → A.Carrier := fun x => if x = a then b else if x = b then a else x
    have hσσ : ∀ x, σ (σ x) = x := by
      intro x
      by_cases h1 : x = a
      · subst h1; by_cases h2 : b = x <;> simp [σ, h2]
      · by_cases h2 : x = b
        · subst h2; simp [σ]
        · simp [σ, h1, h2]
    have hσI : ∀ x, I.eval (σ x) = I.eval x := by
      intro x
      by_cases h1 : x = a
      · subst h1; simp [σ, hab]
      · by_cases h2 : x = b
        · subst h2; simp [σ, h1, hab]
        · simp [σ, h1, h2]
    have := (part1a W A ψ I (fun ρ => σ (ψ.toFun ρ))).2 ⟨σ, ⟨σ, hσσ, hσσ⟩, hσI, rfl⟩
    have e := congrFun (h _ this.1 this.2) (ψ.invFun a)
    simp only [ψ.right_inv, σ, if_pos rfl] at e
    exact e.symm
  · intro h η _ hp
    funext ρ
    exact h _ _ (hp ρ)

theorem part2b (η : CharGroupIso archWeightGroup archWeightGroup)
    (hp : PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun) :
    (η.toFun = fun x => x) ∨ (η.toFun = Int.neg) := by
  let f : ℤ → ℤ := η.toFun
  have hadd : ∀ x y : ℤ, f (x + y) = f x + f y := fun x y => η.map_mul x y
  have habs : ∀ x : ℤ, (f x).natAbs = x.natAbs := fun x => hp x
  let F : ℤ →+ ℤ := AddMonoidHom.mk' f hadd
  have hF : ∀ n : ℤ, f n = n * f 1 := by
    intro n
    have := map_zsmul F n 1
    simpa [F] using this
  have h1 : (f 1).natAbs = 1 := habs 1
  rcases Int.natAbs_eq (f 1) with h | h
  · left
    have : f 1 = 1 := by omega
    funext (x : ℤ)
    exact (hF x).trans (by rw [this, mul_one])
  · right
    have : f 1 = -1 := by omega
    funext (x : ℤ)
    exact (hF x).trans (by rw [this, mul_neg_one]; rfl)

def negIso : CharGroupIso archWeightGroup archWeightGroup where
  toFun := Int.neg
  invFun := Int.neg
  left_inv := fun x => Int.neg_neg x
  right_inv := fun x => Int.neg_neg x
  map_mul := fun (x y : ℤ) => by
    show -(x + y) = -x + -y
    omega

theorem negIso_ne : negIso.toFun ≠ fun x => x := by
  intro h
  have := congrFun h (1 : ℤ)
  change (-1 : ℤ) = 1 at this
  omega

theorem negIso_pres : PreservesInv archLEInv (idCharGroupIso archWeightGroup) negIso.toFun := by
  intro (ρ : ℤ)
  show (-ρ).natAbs = ρ.natAbs
  exact Int.natAbs_neg ρ

theorem part3a (W A : AbelianCharGroup) (ψ : CharGroupIso W A) (I : LocalInvData A)
    (T : A.Carrier → Prop)
    (hsep : ∀ a b : A.Carrier,
        (∀ t : A.Carrier, T t → I.eval (A.mul t a) = I.eval (A.mul t b)) → a = b)
    (η : W.Carrier → A.Carrier) (hp : PreservesInv I ψ η)
    (heq : ∀ (t : A.Carrier) (ρ : W.Carrier), T t →
          η (W.mul (ψ.invFun t) ρ) = A.mul t (η ρ)) :
    η = ψ.toFun := by
  funext ρ
  apply hsep
  intro t ht
  rw [← heq t ρ ht, hp, ψ.map_mul, ψ.right_inv]

end OMA.X186w6C

open OMA.S_mo_285640 OMA.X186w6C in
theorem OMA.solution : type_of% @OMA.S_mo_285640.main := by
  refine ⟨fun W A dec ψ I => ⟨fun η => part1a W A ψ I η, part1b W A dec ψ I⟩,
    ⟨⟨negIso, negIso_pres, negIso_ne⟩, part2b, ?_⟩, ?_, ?_⟩
  · intro η hp h1
    rcases part2b η hp with h | h
    · exact h
    · exfalso
      have := congrFun h (1 : ℤ)
      rw [h1] at this
      change (1 : ℤ) = -1 at this
      omega
  · intro W A ψ I T hsep
    refine ⟨fun η hp heq => part3a W A ψ I T hsep η hp heq, ?_⟩
    intro η hp hmul hT
    apply part3a W A ψ I T hsep η hp
    intro t ρ ht
    rw [hmul, hT t ht]
  · refine ⟨?_, ?_⟩
    · intro S hinj η hη
      funext ρ
      apply hinj
      intro v
      rw [hη, S.compat]
    · refine ⟨negIso, fun _ => negIso, negIso_ne, fun _ => negIso_pres, ?_⟩
      intro v ρ
      rfl
