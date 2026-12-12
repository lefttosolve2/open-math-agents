import OMAStatements.S_mo_118664

open Finset IncidenceAlgebra OMA.S_mo_118664

noncomputable section

/-- A word fixed by a permutation is constant on each of its cycles. -/
private theorem cycle_coord_eq_fixed {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (T : Finset (Fin (r - 1))) :
    cyclePowerSumCoord σ T = fixedWords σ T := by
  classical
  unfold cyclePowerSumCoord fixedWords
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · intro h i
    exact h (σ i) i ((Equiv.Perm.SameCycle.refl σ i).apply_right.symm)
  · intro h i j hij
    have hpow (k : ℕ) : w ((σ ^ k) i) = w i := by
      induction k with
      | zero => simp
      | succ k ih => simpa [pow_succ', Equiv.Perm.mul_apply, h] using ih
    obtain ⟨k, _, rfl⟩ := hij.exists_pow_eq'
    exact (hpow k).symm

/-- The alternating sum over subsets cancels whenever a cut is available. -/
private theorem powerset_sign_sum {α : Type} [DecidableEq α] (S : Finset α) :
    (∑ V ∈ S.powerset, (-1 : ℂ) ^ V.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha _ =>
    rw [Finset.sum_powerset_insert ha]
    have hneg : (∑ V ∈ S.powerset, (-1 : ℂ) ^ (insert a V).card) =
        -(∑ V ∈ S.powerset, (-1 : ℂ) ^ V.card) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro V hV
      have hav : a ∉ V := fun h => ha (mem_powerset.mp hV h)
      simp [card_insert_of_notMem hav, pow_succ]
    simp [hneg]

/-- Translate an interval of cut sets to the subsets of its available cuts. -/
private theorem interval_sign_sum {α : Type} [DecidableEq α]
    {U T : Finset α} (h : U ⊆ T) :
    (∑ V ∈ Icc U T, (-1 : ℂ) ^ (V \ U).card) = if U = T then 1 else 0 := by
  have cancel (V : Finset α) (hV : V ∈ (T \ U).powerset) : (U ∪ V) \ U = V :=
    union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right (mem_powerset.mp hV))
  rw [Icc_eq_image_powerset h, sum_image]
  · have he : T \ U = ∅ ↔ U = T := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h' => Subset.antisymm h h', fun h' => h'.ge⟩
    calc
      _ = ∑ V ∈ (T \ U).powerset, (-1 : ℂ) ^ V.card :=
        sum_congr rfl fun V hV => by rw [cancel V hV]
      _ = _ := by simpa only [he] using powerset_sign_sum (T \ U)
  · intro V hV W hW he
    change U ∪ V = U ∪ W at he
    rw [← cancel V hV, ← cancel W hW, he]

/-- The signed kernel inverts the refinement relation on cut sets. -/
private def signedKernel {α : Type} [DecidableEq α] : IncidenceAlgebra ℂ (Finset α) :=
  ⟨fun U T => if U ⊆ T then (-1 : ℂ) ^ (T \ U).card else 0,
    fun _ _ h => if_neg h⟩

private theorem signed_mul_zeta {α : Type} [DecidableEq α] :
    (signedKernel * zeta ℂ : IncidenceAlgebra ℂ (Finset α)) = 1 := by
  ext U T
  rw [mul_apply, one_apply]
  by_cases h : U ⊆ T
  · rw [← interval_sign_sum h]
    apply sum_congr rfl
    intro V hV
    have hUV : U ⊆ V := (mem_Icc.mp hV).1
    have hVT : V ≤ T := (mem_Icc.mp hV).2
    simp [signedKernel, hUV, hVT]
  · have he : U ≠ T := fun e => h e.le
    have hempty : Icc U T = ∅ := eq_empty_iff_forall_notMem.mpr fun V hV =>
      h ((mem_Icc.mp hV).1.trans (mem_Icc.mp hV).2)
    simp [hempty, he]

private theorem signed_eq_mu {α : Type} [DecidableEq α] :
    (signedKernel : IncidenceAlgebra ℂ (Finset α)) = mu ℂ :=
  left_inv_eq_right_inv signed_mul_zeta zeta_mul_mu

/-- Store monomial coefficients in the row indexed by the empty cut set. -/
private def bottomRow {α : Type} [DecidableEq α] (f : Finset α → ℂ) :
    IncidenceAlgebra ℂ (Finset α) :=
  ⟨fun U T => if U = ∅ then f T else 0,
    fun U T h => if_neg (show U ≠ ∅ from fun e => h (by simp [e]))⟩

private theorem interval_empty {α : Type} [DecidableEq α] (T : Finset α) :
    Icc ∅ T = Iic T := by
  ext U
  simp

private theorem zeta_row {α : Type} [DecidableEq α]
    (A : IncidenceAlgebra ℂ (Finset α)) (T : Finset α) :
    (A * zeta ℂ : IncidenceAlgebra ℂ (Finset α)) ∅ T = ∑ U ∈ Iic T, A ∅ U := by
  rw [mul_apply, interval_empty]
  exact sum_congr rfl fun U hU => by simp [mem_Iic.mp hU]

private theorem sum_fundamental {α : Type} [Fintype α] [DecidableEq α]
    (c : Finset α → ℂ) (T : Finset α) :
    (∑ D : Finset α, c D * fundamental D T) = ∑ D ∈ Iic T, c D := by
  classical
  simp only [fundamental, mul_ite, mul_one, mul_zero, ← sum_filter]
  congr 1
  ext D
  simp

/-- Interchange the averages over permutations and the sums over cuts. -/
private theorem coefficient_eq_row {r : ℕ} (χ ψ : Equiv.Perm (Fin r) → ℂ)
    (D : Finset (Fin (r - 1))) :
    coefficient χ ψ D =
      (bottomRow (characteristic (χ * ψ)) * signedKernel :
        IncidenceAlgebra ℂ (Finset (Fin (r - 1)))) ∅ D := by
  classical
  trans ∑ U ∈ D.powerset, characteristic (χ * ψ) U * (-1 : ℂ) ^ (D \ U).card
  · unfold coefficient characteristic
    simp_rw [Pi.mul_apply, cycle_coord_eq_fixed, div_mul_eq_mul_div, sum_mul]
    rw [← sum_div, sum_comm]
    congr 1
    apply sum_congr rfl
    intro σ _
    rw [mul_sum]
    exact sum_congr rfl fun U _ => by ring
  · rw [mul_apply, interval_empty, Iic_eq_powerset]
    exact sum_congr rfl fun U hU => by simp [bottomRow, signedKernel, mem_powerset.mp hU]

private theorem expansion (r : ℕ) (χ ψ : Equiv.Perm (Fin r) → ℂ) :
    (∀ T, characteristic (χ * ψ) T =
      ∑ D : Finset (Fin (r - 1)), coefficient χ ψ D * fundamental D T) ∧
    ∀ c : Finset (Fin (r - 1)) → ℂ,
      (∀ T, characteristic (χ * ψ) T =
        ∑ D : Finset (Fin (r - 1)), c D * fundamental D T) →
      c = coefficient χ ψ := by
  classical
  let g := characteristic (χ * ψ)
  let A : IncidenceAlgebra ℂ (Finset (Fin (r - 1))) := bottomRow g * signedKernel
  have hA (D : Finset (Fin (r - 1))) : A ∅ D = coefficient χ ψ D :=
    (coefficient_eq_row χ ψ D).symm
  constructor
  · intro T
    rw [sum_fundamental]
    calc
      g T = (A * zeta ℂ : IncidenceAlgebra ℂ (Finset (Fin (r - 1)))) ∅ T := by
        change g T = (bottomRow g * signedKernel * zeta ℂ :
          IncidenceAlgebra ℂ (Finset (Fin (r - 1)))) ∅ T
        rw [mul_assoc, signed_mul_zeta, mul_one]
        simp [bottomRow]
      _ = ∑ U ∈ Iic T, coefficient χ ψ U := by rw [zeta_row]; simp_rw [hA]
  · intro c hc
    have hcz (T : Finset (Fin (r - 1))) : g T = ∑ D ∈ Iic T, c D := by
      simpa only [sum_fundamental] using hc T
    funext D
    rw [← hA, moebius_inversion_bot c g hcz D]
    change _ = (bottomRow g * signedKernel : IncidenceAlgebra ℂ (Finset (Fin (r - 1)))) ∅ D
    rw [mul_apply, interval_empty, signed_eq_mu]
    exact sum_congr rfl fun U _ => by simp [bottomRow, mul_comm]

/-- The trivial character of the permutation group on the empty set has
unit Frobenius characteristic and unit fundamental coefficient. -/
private theorem empty_partition_product :
    characteristic (r := 0) ((fun _ => 1) * (fun _ => 1)) ∅ = 1 ∧
    coefficient (r := 0) (fun _ => 1) (fun _ => 1) ∅ = 1 := by
  classical
  have hFixed (σ : Equiv.Perm (Fin 0)) : fixedWords σ ∅ = 1 := by
    have hContent (w : Fin 0 → Fin 0) :
        multiplicity w = multiplicity (cutWord (r := 0) ∅) :=
      funext fun i => Fin.elim0 i
    simp [fixedWords, hContent]
  constructor
  · simp [characteristic, cycle_coord_eq_fixed, hFixed]
  · simp [coefficient, hFixed]

theorem OMA.solution : type_of% @OMA.S_mo_118664.main :=
  ⟨expansion, empty_partition_product⟩

end
