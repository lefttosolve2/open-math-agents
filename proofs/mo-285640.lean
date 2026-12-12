import OMAStatements.S_mo_285640
import Mathlib

/-!
Part 1: an invariant-preserving bijection is `σ ∘ ψ` with `σ = η ∘ ψ⁻¹`; if the invariant is not
injective, composing `ψ` with the transposition of two points of equal invariant gives a second
invariant-preserving bijection. Part 2: an additive bijection of `ℤ` is `x ↦ x * η 1`, and
preserving `natAbs` forces `η 1 = ± 1`; negation is a nontrivial example. Part 3: the twist
equivariance transports the invariant to all twists, which separate points. Part 4: the
compatibility square plus joint injectivity of the restrictions, and negation as a second
global-local family.
-/

open OMA.S_mo_285640 in
theorem OMA.solution : type_of% @OMA.S_mo_285640.main := by
  classical
  let negIso : CharGroupIso archWeightGroup archWeightGroup :=
    ⟨fun (x : Int) => -x, fun (x : Int) => -x, fun (x : Int) => Int.neg_neg x,
      fun (x : Int) => Int.neg_neg x, fun (x y : Int) => Int.neg_add⟩
  have key : ∀ η : CharGroupIso archWeightGroup archWeightGroup,
      PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun →
      (η.toFun = fun x => x) ∨ η.toFun = Int.neg := by
    intro η hη
    obtain ⟨f, hf⟩ : ∃ f : Int → Int, f = η.toFun := ⟨η.toFun, rfl⟩
    have hη' : ∀ x : Int, (f x).natAbs = x.natAbs := fun x => by rw [hf]; exact hη x
    have hm : ∀ x y : Int, f (x + y) = f x + f y := fun x y => by rw [hf]; exact η.map_mul x y
    have h0 : f 0 = 0 := by
      have h2 := hm 0 0
      rw [Int.add_zero] at h2
      omega
    have hlin : ∀ x : Int, f x = x * f 1 := by
      intro x
      induction x using Int.induction_on with
      | zero => rw [h0, Int.zero_mul]
      | succ n ih => rw [hm, ih]; ring
      | pred n ih =>
        have h2 := hm (-(n : Int) - 1) 1
        rw [sub_add_cancel, ih] at h2
        linarith
    have h1 : (f 1).natAbs = 1 := hη' 1
    rcases Int.natAbs_eq_iff.mp h1 with h | h
    · left
      rw [← hf]
      funext x
      rw [hlin x, h]
      simp
    · right
      rw [← hf]
      funext x
      rw [hlin x, h]
      show x * -((1 : Nat) : Int) = -x
      simp
  refine ⟨?_, ⟨⟨negIso, fun x => Int.natAbs_neg x, ?_⟩, key, ?_⟩, ?_, ?_, ?_⟩
  · intro W A _ ψ I
    simp only [OMA.S_mo_285640.IsBijective, OMA.S_mo_285640.PreservesInv]
    refine ⟨fun η => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨⟨g, hg1, hg2⟩, hp⟩
      exact ⟨fun a => η (ψ.invFun a),
        ⟨fun b => ψ.toFun (g b), fun a => by simp only [hg1, ψ.right_inv],
          fun b => by simp only [ψ.left_inv, hg2]⟩,
        fun a => by simp only [hp, ψ.right_inv], funext fun ρ => by simp only [ψ.left_inv]⟩
    · rintro ⟨σ, ⟨σi, hs1, hs2⟩, hσ, rfl⟩
      exact ⟨⟨fun a => ψ.invFun (σi a), fun ρ => by simp only [hs1, ψ.left_inv],
        fun a => by simp only [ψ.right_inv, hs2]⟩, fun ρ => by simp only [hσ]⟩
    · intro h a b hab
      by_contra hne
      have hpres : ∀ ρ, I.eval (Equiv.swap a b (ψ.toFun ρ)) = I.eval (ψ.toFun ρ) := by
        intro ρ
        rcases eq_or_ne (ψ.toFun ρ) a with h1 | h1
        · rw [h1, Equiv.swap_apply_left, hab]
        · rcases eq_or_ne (ψ.toFun ρ) b with h2 | h2
          · rw [h2, Equiv.swap_apply_right, hab]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have h3 := congrFun (h (fun ρ => Equiv.swap a b (ψ.toFun ρ))
        ⟨fun y => ψ.invFun (Equiv.swap a b y),
          fun ρ => by simp only [Equiv.swap_apply_self, ψ.left_inv],
          fun y => by simp only [ψ.right_inv, Equiv.swap_apply_self]⟩ hpres) (ψ.invFun a)
      simp only [ψ.right_inv, Equiv.swap_apply_left] at h3
      exact hne h3.symm
    · intro hinj η _ hp
      funext ρ
      exact hinj _ _ (hp ρ)
  · intro h
    have h2 := congrFun h (1 : Int)
    change (-1 : Int) = 1 at h2
    omega
  · intro η hη h1
    rcases key η hη with h | h
    · exact h
    · rw [h] at h1
      change (-1 : Int) = 1 at h1
      omega
  · intro W A ψ I T hsep
    have twist : ∀ η : W.Carrier → A.Carrier, PreservesInv I ψ η →
        (∀ (t : A.Carrier) (ρ : W.Carrier), T t →
          η (W.mul (ψ.invFun t) ρ) = A.mul t (η ρ)) → η = ψ.toFun := by
      intro η hp heq
      funext ρ
      apply hsep
      intro t ht
      rw [← heq t ρ ht, hp (W.mul (ψ.invFun t) ρ), ψ.map_mul, ψ.right_inv]
    refine ⟨twist, fun η hp hhom hT => twist η hp fun t ρ ht => ?_⟩
    rw [hhom, hT t ht]
  · intro S hinj η hη
    funext ρ
    apply hinj
    intro v
    rw [hη v ρ, S.compat v ρ]
  · refine ⟨negIso, fun _ => negIso, ?_, fun _ x => Int.natAbs_neg x, fun _ _ => rfl⟩
    intro h
    have h2 := congrFun h (1 : Int)
    change (-1 : Int) = 1 at h2
    omega
