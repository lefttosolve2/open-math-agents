import OMAStatements.S_mo_488582
import Mathlib

/-!
Both sides are linear in `x`, so we check them on basis elements `single (a, b) r`.
The fibre of `(a, b)` under coordinatewise reduction is the product of the fibres of `a`
and of `b`; every fibre of the surjective reduction `ZMod (p^(n+1)) → ZMod (p^n)` has `p`
elements (all fibres have the same size and there are `p^n` of them). Projecting to the
first coordinate thus multiplies the sum over the fibre of `a` by `p`.
-/

open OMA.S_mo_488582 in
theorem OMA.solution : type_of% @OMA.S_mo_488582.main := by
  intro p _ n x
  have hp : p.Prime := Fact.out
  have hfib : ∀ b : ZMod (p ^ n),
      (Finset.univ.filter (fun g : ZMod (p ^ (n + 1)) => redG p n g = b)).card = p := by
    have hs := ZMod.ringHom_surjective (redG p n)
    have hall : ∀ b : ZMod (p ^ n),
        (Finset.univ.filter (fun g : ZMod (p ^ (n + 1)) => redG p n g = b)).card =
          (Finset.univ.filter (fun g : ZMod (p ^ (n + 1)) => redG p n g = 0)).card :=
      fun b => AddMonoidHom.card_fiber_eq_of_mem_range (redG p n) (hs b) (hs 0)
    have htot := Finset.card_eq_sum_card_fiberwise (f := redG p n)
      (s := (Finset.univ : Finset (ZMod (p ^ (n + 1)))))
      (t := (Finset.univ : Finset (ZMod (p ^ n)))) (fun _ _ => Finset.mem_univ _)
    rw [Finset.sum_congr rfl (fun b _ => hall b), Finset.sum_const, Finset.card_univ,
      Finset.card_univ, ZMod.card, ZMod.card, smul_eq_mul] at htot
    intro b
    rw [hall b]
    refine (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos n) ?_).symm
    rw [← pow_succ]
    exact htot
  have hcor : ∀ {X Y : Type} [Fintype X] [DecidableEq Y] (π : X → Y) (y : Y) (c : ℤ_[p]),
      cor p π (AddMonoidAlgebra.single y c) =
        c • ∑ x ∈ Finset.univ.filter (fun x => π x = y), AddMonoidAlgebra.single x (1 : ℤ_[p]) := by
    intro X Y _ _ π y c
    rw [OMA.S_mo_488582.cor, LinearMap.comp_apply]
    exact Finsupp.linearCombination_single ℤ_[p] c y
  have hproj : ∀ {X Y : Type} (f : X → Y) (x : X) (c : ℤ_[p]),
      proj p f (AddMonoidAlgebra.single x c) = AddMonoidAlgebra.single (f x) c :=
    fun f x c => AddMonoidAlgebra.mapDomainLinearMap_single f c x
  have hres : ∀ (m : ℕ) (u v : ZMod (p ^ m)), res p m (u, v) = u := fun _ _ _ => rfl
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | single m r =>
    obtain ⟨a, b⟩ := m
    have hfilt : Finset.univ.filter (fun x : An p (n + 1) => redA p n x = (a, b)) =
        (Finset.univ.filter (fun g : ZMod (p ^ (n + 1)) => redG p n g = a)) ×ˢ
          (Finset.univ.filter (fun g : ZMod (p ^ (n + 1)) => redG p n g = b)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      exact Prod.ext_iff
    rw [hcor, map_smul, map_sum, hproj, hres, hcor, hfilt, Finset.sum_product]
    simp only [hproj, hres, Finset.sum_const, hfib]
    rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    exact smul_comm _ _ _
