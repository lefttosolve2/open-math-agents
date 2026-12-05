import OMAStatements.S_mo_488582

namespace OMA.P_mo_488582

open OMA.S_mo_488582

theorem fiber_card (p : ℕ) [Fact p.Prime] (n : ℕ) (b : Gn p n) :
    (Finset.univ.filter (fun y : Gn p (n + 1) => redG p n y = b)).card = p := by
  have hsurj : Function.Surjective (redG p n) := ZMod.ringHom_surjective (redG p n)
  have heq : ∀ c : Gn p n,
      (Finset.univ.filter (fun y : Gn p (n + 1) => redG p n y = c)).card =
        (Finset.univ.filter (fun y : Gn p (n + 1) => redG p n y = b)).card := fun c =>
    AddMonoidHom.card_fiber_eq_of_mem_range (redG p n) (hsurj c) (hsurj b)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := redG p n)
    (s := (Finset.univ : Finset (Gn p (n + 1)))) (t := (Finset.univ : Finset (Gn p n)))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.sum_congr rfl (fun c _ => heq c), Finset.sum_const, Finset.card_univ,
    Finset.card_univ, ZMod.card, ZMod.card, smul_eq_mul] at hsum
  have h2 : p ^ n * p = p ^ n * (Finset.univ.filter (fun y : Gn p (n + 1) => redG p n y = b)).card := by
    rw [← pow_succ]
    exact hsum
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  exact (Nat.eq_of_mul_eq_mul_left hp h2).symm

theorem key (p : ℕ) [Fact p.Prime] (n : ℕ) (a b : Gn p n) :
    ∑ x ∈ Finset.univ.filter (fun x : An p (n + 1) => redA p n x = (a, b)),
        AddMonoidAlgebra.single (res p (n + 1) x) (1 : ℤ_[p]) =
      (p : ℤ_[p]) • ∑ g ∈ Finset.univ.filter (fun g : Gn p (n + 1) => redG p n g = a),
        AddMonoidAlgebra.single g (1 : ℤ_[p]) := by
  have hfilt : Finset.univ.filter (fun x : An p (n + 1) => redA p n x = (a, b)) =
      (Finset.univ.filter (fun g : Gn p (n + 1) => redG p n g = a)) ×ˢ
        (Finset.univ.filter (fun g : Gn p (n + 1) => redG p n g = b)) := by
    ext ⟨x, y⟩
    simp [redA, Prod.ext_iff]
  rw [hfilt, Finset.sum_product]
  simp only [res, AddMonoidHom.coe_fst, Finset.sum_const, fiber_card]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Nat.cast_smul_eq_nsmul]

theorem main_proof (p : ℕ) [Fact p.Prime] (n : ℕ) (x : AddMonoidAlgebra ℤ_[p] (An p n)) :
    proj p (res p (n + 1)) (cor p (redA p n) x) =
      (p : ℤ_[p]) • cor p (redG p n) (proj p (res p n) x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | single m r =>
    obtain ⟨a, b⟩ := m
    simp only [cor, proj, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.linearCombination_single, map_smul, map_sum,
      AddMonoidAlgebra.mapDomainLinearMap_single]
    rw [key, smul_comm]
    rfl

end OMA.P_mo_488582

theorem OMA.solution : type_of% @OMA.S_mo_488582.main :=
  fun p _ n x => OMA.P_mo_488582.main_proof p n x
