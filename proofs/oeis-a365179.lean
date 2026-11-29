import OMAStatements.S_oeis_a365179

-- Problem: oeis-a365179
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a365179.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A365179

abbrev C₂ := Multiplicative (ZMod 2)

lemma square_one (c : C₂) : c ^ 2 = 1 := by
  have h : ∀ x : C₂, x ^ 2 = 1 := by decide
  exact h c

lemma odd_power {K : Type*} [Group K] {x : K} (hx : x ^ 2 = 1)
    {n : ℕ} (hn : Odd n) : x ^ n = x := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ, pow_mul, hx, one_pow, one_mul]

variable {G : Type} [Group G]

lemma first_factor (h : Odd (Nat.card G)) (f : MulAut (G × C₂)) (g : G) :
    f (g, 1) = ((f (g, 1)).1, 1) := by
  have hg : ((g, 1) : G × C₂) ^ Nat.card G = 1 := by
    exact Prod.ext (pow_card_eq_one' (x := g)) (one_pow _)
  have hm := congrArg Prod.snd (map_pow f ((g, 1) : G × C₂) (Nat.card G))
  rw [hg, map_one] at hm
  change 1 = (f (g, 1)).2 ^ Nat.card G at hm
  exact Prod.ext rfl ((odd_power (square_one _) h).symm.trans hm.symm)

lemma second_factor (h : Odd (Nat.card G)) (f : MulAut (G × C₂)) (c : C₂) :
    f (1, c) = (1, c) := by
  have hc : ((1, c) : G × C₂) ^ 2 = 1 :=
    Prod.ext (one_pow _) (square_one c)
  have hm := congrArg Prod.fst (map_pow f ((1, c) : G × C₂) 2)
  rw [hc, map_one] at hm
  change 1 = (f (1, c)).1 ^ 2 at hm
  have hf : (f (1, c)).1 = 1 :=
    (odd_power hm.symm h).symm.trans pow_card_eq_one'
  apply Prod.ext hf
  by_cases he : c = 1
  · subst c
    change (f 1).2 = 1
    simp
  · have hd : (f (1, c)).2 ≠ 1 := by
      intro h1
      have hpair : f (1, c) = f 1 := (Prod.ext hf h1).trans (map_one f).symm
      exact he (congrArg Prod.snd (f.injective hpair))
    have unique : ∀ a b : C₂, a ≠ 1 → b ≠ 1 → a = b := by decide
    exact unique _ _ hd he

theorem aut_card (h : Odd (Nat.card G)) :
    Nat.card (MulAut (G × C₂)) = Nat.card (MulAut G) := by
  let extend (e : MulAut G) : MulAut (G × C₂) := e.prodCongr (MulEquiv.refl C₂)
  apply Nat.card_congr
  apply Equiv.symm
  apply Equiv.ofBijective extend
  constructor
  · intro e d hed
    ext g
    exact congrArg (fun f : MulAut (G × C₂) => (f (g, 1)).1) hed
  · intro f
    let e : MulAut G := {
      toFun := fun g => (f (g, 1)).1
      invFun := fun g => (f.symm (g, 1)).1
      left_inv := by
        intro g
        change (f.symm ((f (g, 1)).1, 1)).1 = g
        rw [← first_factor h f g, f.symm_apply_apply]
      right_inv := by
        intro g
        change (f ((f.symm (g, 1)).1, 1)).1 = g
        rw [← first_factor h f.symm g, f.apply_symm_apply]
      map_mul' := by
        intro x y
        simpa using congrArg Prod.fst (map_mul f ((x, 1) : G × C₂) (y, 1))
    }
    refine ⟨e, ?_⟩
    apply MulEquiv.ext
    rintro ⟨g, c⟩
    change ((f (g, 1)).1, c) = f (g, c)
    calc
      _ = f (g, 1) * f (1, c) := by
        rw [first_factor h f g, second_factor h f c]
        simp
      _ = _ := by rw [← map_mul]; simp

end A365179

open OMA.S_oeis_a365179

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365179.main) := by
  intro h
  have ha : a 2 = 2187 := by
    norm_num [a, Nat.nth_prime_one_eq_three]
  obtain ⟨G, grp, fin, _, hG⟩ := (h.1 2 (by decide)).1
  let _ : Group G := grp
  let _ : Finite G := fin
  have classify := (h.2 2 (by decide)).1
  have order_of_group (K : Type) [Group K] [Finite K]
      (hk : Nat.card (MulAut K) = a 2) : Nat.card K = 729 := by
    have ho := classify K hk
    change Nat.card K = a 2 / Nat.nth Nat.Prime 1 at ho
    simpa [ha, Nat.nth_prime_one_eq_three] using ho
  have hg := order_of_group G hG
  have hodd : Odd (Nat.card G) := ⟨364, by rw [hg]; decide⟩
  have hH := order_of_group (G × A365179.C₂) ((A365179.aut_card hodd).trans hG)
  have hc : Nat.card A365179.C₂ = 2 := by
    change Nat.card (ZMod 2) = 2
    simp
  rw [Nat.card_prod, hg, hc] at hH
  norm_num at hH
