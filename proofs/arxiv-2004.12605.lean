import OMAStatements.S_arxiv_2004_12605

open OMA.S_arxiv_2004_12605

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12605.main := by
  intro G _ p hp' x y
  clear hp'
  dsimp only
  intro h
  let z := rightCommutator x y
  have hconj (i : ℕ) : (y^i)⁻¹*z*y^i = z := by
    rw [mul_assoc, (h.pow_right i).eq, ← mul_assoc]
    group
    rfl
  have hp : rightCommutator x (y^p) = z^p := by
    induction p with
    | zero => simp [rightCommutator]
    | succ n ih =>
      rw [pow_succ y]
      calc
        rightCommutator x (y^n*y) = z*(y⁻¹*rightCommutator x (y^n)*y) := by
          dsimp only [z,rightCommutator]
          rw [mul_inv_rev]
          group
        _ = z^n*z := by
          rw [ih,mul_assoc y⁻¹,(h.pow_left n).eq,← mul_assoc y⁻¹,inv_mul_cancel,one_mul]
          exact (Commute.refl z).pow_right n |>.eq
        _ = _ := (pow_succ _ _).symm
  have hprod : ((List.range p).map fun i => (y^i)⁻¹*z*y^i).prod = z^p := by
    rw [List.prod_eq_pow_card _ z, List.length_map,List.length_range]
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact hconj i
  exact ⟨hp.trans hprod.symm,hprod⟩
