import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1

-- Step opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R1.H1: hypothesis H1 of reduction opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R1
-- Credit: @josusanmartin
-- In a commutative group the elements with x^n = 1 are closed under products and inverses, so they form a subgroup.

def oma_torsion (G : Type) [Group G] (n : ℕ) (hcomm : ∀ a b : G, a * b = b * a) : Subgroup G where
  carrier := Set.ofPred (fun x : G => x ^ n = 1)
  mul_mem' := by
    intro a b ha hb
    change a ^ n = 1 at ha
    change b ^ n = 1 at hb
    change (a * b) ^ n = 1
    rw [Commute.mul_pow (hcomm a b) n, ha, hb, one_mul]
  one_mem' := by
    change (1 : G) ^ n = 1
    exact one_pow n
  inv_mem' := by
    intro a ha
    change a ^ n = 1 at ha
    change a⁻¹ ^ n = 1
    rw [inv_pow, ha, inv_one]

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1.H1 := by
  intro G _ _ n _ _ _ _ hcomm
  exact ⟨oma_torsion G n hcomm, fun x => Iff.rfl⟩
