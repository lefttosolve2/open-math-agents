import OMAStatements.S_mo_323152
open OMA.S_mo_323152
namespace OMAAux_S_mo_323152

theorem main_aux : ∀ (X : Bord →+ ZMod 32), Function.Surjective X →
 ¬ ∃ (f : C5) (E : Bord → C5 → A), closed f ∧
 (∀ g u v, closed u → closed v → E g (u+v) = E g u + E g v) ∧
 (∀ g h, E g (delta h) = 0) ∧ (∀ g, E g f = (X g).cast)  := by
  intro X hX
  rintro ⟨f, E, hf, hadd, hdel, hE⟩
  obtain ⟨g, hg⟩ := hX 1
  have hsmul : ∀ k : ℕ, closed (k • f) := by
    intro k x a b c d e
    have h := congrArg (fun t => (k : A) * t) (hf x a b c d e)
    simp only [mul_zero] at h
    simp only [Pi.smul_apply, nsmul_eq_mul]
    linear_combination h
  have h0 : closed (0 : C5) := by
    have := hsmul 0
    simpa using this
  have hE0 : E g 0 = 0 := by
    have := hadd g 0 0 h0 h0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have hEk : ∀ k : ℕ, E g (k • f) = k • E g f := by
    intro k
    induction k with
    | zero => simp [hE0]
    | succ k ih =>
      rw [succ_nsmul, hadd g _ _ (hsmul k) hf, ih, succ_nsmul]
  let h : C4 := fun p q r s => -∑ e : G, f p q r s e
  have key : (8 : ℕ) • f = delta h := by
    funext x a b c d
    have hs : ∑ e : G, (f a b c d e - f (x+a) b c d e + f x (a+b) c d e - f x a (b+c) d e
        + f x a b (c+d) e - f x a b c (d+e) + f x a b c d) = 0 :=
      Finset.sum_eq_zero (fun e _ => hf x a b c d e)
    have hshift : ∑ e : G, f x a b c (d+e) = ∑ e : G, f x a b c e :=
      Equiv.sum_comp (Equiv.addLeft d) (fun e => f x a b c e)
    have hcard : ∑ _e : G, f x a b c d = (8 : ℕ) • f x a b c d := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift, hcard] at hs
    simp only [Pi.smul_apply, delta, h]
    linear_combination hs
  have h8 := hEk 8
  rw [key, hdel, hE, hg] at h8
  revert h8
  rw [ZMod.cast_one (by norm_num : 16 ∣ 32)]
  decide
end OMAAux_S_mo_323152

theorem OMA.solution : type_of% @OMA.S_mo_323152.main := by exact @OMAAux_S_mo_323152.main_aux
