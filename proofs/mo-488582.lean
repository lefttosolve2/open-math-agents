import OMAStatements.S_mo_488582
import Mathlib

open OMA.S_mo_488582

theorem OMA.fib (p n : ℕ) [Fact p.Prime] (y : ZMod (p ^ n)) :
    (Finset.univ.filter (fun c : ZMod (p ^ (n + 1)) => redG p n c = y)).card = p := by
  have hs := ZMod.ringHom_surjective (redG p n)
  have heq : ∀ z : ZMod (p ^ n),
      (Finset.univ.filter (fun c : ZMod (p ^ (n + 1)) => redG p n c = z)).card =
      (Finset.univ.filter (fun c : ZMod (p ^ (n + 1)) => redG p n c = 0)).card := fun z =>
    AddMonoidHom.card_fiber_eq_of_mem_range (redG p n).toAddMonoidHom (hs z) (hs 0)
  have htot : (Finset.univ : Finset (ZMod (p ^ (n + 1)))).card =
      ∑ z : ZMod (p ^ n), (Finset.univ.filter (fun c : ZMod (p ^ (n + 1)) => redG p n c = z)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  simp only [heq, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at htot
  rw [heq]
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  exact (Nat.eq_of_mul_eq_mul_left hp (htot.symm.trans (pow_succ p n)))

theorem OMA.key (p n : ℕ) [Fact p.Prime] (a : An p n) :
    ∑ b ∈ Finset.univ.filter (fun b => redA p n b = a), AddMonoidAlgebra.single b.1 (1 : ℤ_[p]) =
      (p : ℤ_[p]) • ∑ c ∈ Finset.univ.filter (fun c => redG p n c = a.1),
        AddMonoidAlgebra.single c (1 : ℤ_[p]) := by
  have h : Finset.univ.filter (fun b => redA p n b = a) =
      (Finset.univ.filter (fun c => redG p n c = a.1)) ×ˢ
        (Finset.univ.filter (fun c => redG p n c = a.2)) := by
    ext b
    simp [redA, Prod.ext_iff]
  rw [h, Finset.sum_product]
  simp only [Finset.sum_const, OMA.fib, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Nat.cast_smul_eq_nsmul]

theorem OMA.solution : type_of% @OMA.S_mo_488582.main := by
  intro p _ n x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, smul_add, hf, hg]
  | single a r =>
    have h1 : cor p (redA p n) (AddMonoidAlgebra.single a r) = r • ∑ x ∈ Finset.univ.filter (fun x => redA p n x = a), AddMonoidAlgebra.single x (1 : ℤ_[p]) := by
      simp [cor]
    have h2 : ∀ (y : An p (n + 1)) (r : ℤ_[p]), proj p (res p (n + 1)) (AddMonoidAlgebra.single y r) = AddMonoidAlgebra.single y.1 r := by
      intro y r
      simp [proj, res]
    have h3 : proj p (res p n) (AddMonoidAlgebra.single a r) = AddMonoidAlgebra.single a.1 r := by
      simp [proj, res]
    have h4 : cor p (redG p n) (AddMonoidAlgebra.single a.1 r) = r • ∑ x ∈ Finset.univ.filter (fun x => redG p n x = a.1), AddMonoidAlgebra.single x (1 : ℤ_[p]) := by
      simp [cor]
    rw [h1, h3, h4, map_smul, map_sum]
    simp only [h2]
    rw [OMA.key, smul_comm]
