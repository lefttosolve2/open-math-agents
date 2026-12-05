import OMAStatements.S_mo_323152

-- Problem: Twisted spin-bordism invariant and a possible Postnikov square from $d=2$ to $d=5$
-- Upstream: formal-conjectures statements/mo-323152.lean:0 (declaration OMA.S_mo_323152.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_323152

private lemma closed_add {u v : C5} (hu : closed u) (hv : closed v) : closed (u + v) := by
  intro x a b c d e
  have h1 := hu x a b c d e
  have h2 := hv x a b c d e
  change (u a b c d e + v a b c d e) - (u (x + a) b c d e + v (x + a) b c d e) +
      (u x (a + b) c d e + v x (a + b) c d e) - (u x a (b + c) d e + v x a (b + c) d e) +
      (u x a b (c + d) e + v x a b (c + d) e) - (u x a b c (d + e) + v x a b c (d + e)) +
      (u x a b c d + v x a b c d) = 0
  calc
    _ = (u a b c d e - u (x + a) b c d e + u x (a + b) c d e - u x a (b + c) d e +
          u x a b (c + d) e - u x a b c (d + e) + u x a b c d) +
        (v a b c d e - v (x + a) b c d e + v x (a + b) c d e - v x a (b + c) d e +
          v x a b (c + d) e - v x a b c (d + e) + v x a b c d) := by ring
    _ = 0 + 0 := by rw [h1, h2]
    _ = 0 := add_zero 0

private lemma eight_mul_eq_delta {f : C5} (hf : closed f) :
    ∃ h : C4, ((f + f) + (f + f)) + ((f + f) + (f + f)) = delta h := by
  let h : C4 := fun a b c d => -(∑ y : G, f a b c d y)
  refine ⟨h, ?_⟩
  funext a b c d e
  have hsum : (∑ y : G, (f b c d e y - f (a + b) c d e y + f a (b + c) d e y -
      f a b (c + d) e y + f a b c (d + e) y - f a b c d (e + y) + f a b c d e)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro y _
    exact hf a b c d e y
  have hshift : (∑ y : G, f a b c d (e + y)) = ∑ y : G, f a b c d y :=
    Equiv.sum_comp (Equiv.addLeft e) (fun y => f a b c d y)
  have hconst : (∑ _y : G, f a b c d e) = (8 : A) * f a b c d e := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card 8]
    simp [nsmul_eq_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift, hconst] at hsum
  change ((f a b c d e + f a b c d e) + (f a b c d e + f a b c d e)) +
      ((f a b c d e + f a b c d e) + (f a b c d e + f a b c d e)) =
      delta h a b c d e
  simp only [delta, h]
  have h8 : ((f a b c d e + f a b c d e) + (f a b c d e + f a b c d e)) +
      ((f a b c d e + f a b c d e) + (f a b c d e + f a b c d e)) =
      (8 : A) * f a b c d e := by ring
  rw [h8]
  linear_combination hsum

theorem OMA.solution : type_of% @OMA.S_mo_323152.main := by
  intro X hX
  rintro ⟨f, E, hf, hadd, hdel, hval⟩
  obtain ⟨g, hg⟩ := hX 1
  obtain ⟨h, hh⟩ := eight_mul_eq_delta hf
  have hf2 : closed (f + f) := closed_add hf hf
  have hf4 : closed ((f + f) + (f + f)) := closed_add hf2 hf2
  have hE1 : E g f = ((1 : ZMod 32).cast : A) := by rw [hval g, hg]
  have hE2 : E g (f + f) = E g f + E g f := hadd g f f hf hf
  have hE4 : E g ((f + f) + (f + f)) = E g (f + f) + E g (f + f) := hadd g (f + f) (f + f) hf2 hf2
  have hE8 : E g (((f + f) + (f + f)) + ((f + f) + (f + f))) =
      E g ((f + f) + (f + f)) + E g ((f + f) + (f + f)) :=
    hadd g ((f + f) + (f + f)) ((f + f) + (f + f)) hf4 hf4
  have h0 : E g (((f + f) + (f + f)) + ((f + f) + (f + f))) = 0 := by
    rw [hh, hdel g h]
  rw [hE8, hE4, hE2, hE1] at h0
  have hne : ((((1 : ZMod 32).cast : A) + (1 : ZMod 32).cast) +
      ((1 : ZMod 32).cast + (1 : ZMod 32).cast)) +
      (((1 : ZMod 32).cast + (1 : ZMod 32).cast) +
      ((1 : ZMod 32).cast + (1 : ZMod 32).cast)) ≠ 0 := by decide
  exact hne h0
