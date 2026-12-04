import OMAStatements.S_mo_488582

namespace OMA.X_mo_488582
open OMA.S_mo_488582

theorem fiber_card (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (y : Gn p n) :
    (Finset.univ.filter (fun c : Gn p (n + 1) => redG p n c = y)).card = p := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hsurj : Function.Surjective (redG p n) := ZMod.castHom_surjective _
  have heq : ∀ z : Gn p n, (Finset.univ.filter (fun c : Gn p (n + 1) => redG p n c = z)).card =
      (Finset.univ.filter (fun c : Gn p (n + 1) => redG p n c = 0)).card := fun z =>
    AddMonoidHom.card_fiber_eq_of_mem_range (redG p n).toAddMonoidHom (hsurj z) (hsurj 0)
  have htot := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Gn p (n + 1))))
    (t := (Finset.univ : Finset (Gn p n))) (f := redG p n) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, ZMod.card] at htot
  have h2 : ∀ z ∈ (Finset.univ : Finset (Gn p n)),
      (Finset.univ.filter (fun c : Gn p (n + 1) => redG p n c = z)).card =
      (Finset.univ.filter (fun c : Gn p (n + 1) => redG p n c = 0)).card := fun z _ => heq z
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at htot
  have hpn : 0 < p ^ n := pow_pos hp.out.pos n
  exact (heq y).trans (Nat.eq_of_mul_eq_mul_left hpn (htot.symm.trans (pow_succ p n)))

end OMA.X_mo_488582

open OMA.X_mo_488582 OMA.S_mo_488582 in
theorem OMA.solution : type_of% @OMA.S_mo_488582.main := by
  intro p hp n x
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, smul_add]
  | single a r =>
    simp [cor, proj, Finset.smul_sum]
    have hfil : (Finset.univ.filter fun x : An p (n + 1) => redA p n x = a) =
        (Finset.univ.filter fun c : Gn p (n + 1) => redG p n c = a.1) ×ˢ
          (Finset.univ.filter fun d : Gn p (n + 1) => redG p n d = a.2) := by
      ext ⟨c, d⟩; simp [redA, Prod.ext_iff]
    rw [hfil, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro c _
    simp only [res, AddMonoidHom.coe_fst]
    rw [Finset.sum_const, fiber_card]
    rw [← nsmul_eq_mul, AddMonoidAlgebra.smul_single]
