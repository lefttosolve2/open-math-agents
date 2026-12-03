import OMAStatements.S_mo_346880

open scoped BigOperators ENNReal
open Finset

namespace OMA.S_mo_346880

private abbrev L1 (n : ℕ) := PiLp (1 : ℝ≥0∞) (fun _ : Fin n => ℝ)
private abbrev LInfty (n : ℕ) := Fin n → ℝ

private noncomputable def entries (n : ℕ) :
    (L1 n →L[ℝ] LInfty n) →ₗ[ℝ] ((Fin n × Fin n) → ℝ) where
  toFun T p := T (PiLp.single 1 p.2 1) p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma sum_coordinate_vectors {n : ℕ} (x : L1 n) :
    ∑ j : Fin n, x j • PiLp.single 1 j (1 : ℝ) = x := by
  apply PiLp.ext
  intro i
  change (WithLp.linearEquiv 1 ℝ (LInfty n) (∑ j, x j • PiLp.single 1 j (1 : ℝ))) i = x i
  simp [Pi.single_apply, smul_eq_mul, mul_ite]

/-- The operator norm from the sum norm to the supremum norm is the largest entry. -/
private noncomputable def entriesIsometry (n : ℕ) :
    (L1 n →L[ℝ] LInfty n) →ₗᵢ[ℝ] ((Fin n × Fin n) → ℝ) where
  toLinearMap := entries n
  norm_map' T := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg T)).2
      rintro ⟨i, j⟩
      change ‖T (PiLp.single 1 j (1 : ℝ)) i‖ ≤ ‖T‖
      have h := T.le_opNorm (PiLp.single 1 j (1 : ℝ))
      simpa only [PiLp.norm_single, norm_one, mul_one] using
        (norm_le_pi_norm (T (PiLp.single 1 j (1 : ℝ))) i).trans h
    · apply T.opNorm_le_bound (norm_nonneg _)
      intro x
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      intro i
      have hx : T x i = ∑ j : Fin n, x j * entries n T (i, j) := by
        nth_rw 1 [← sum_coordinate_vectors x]
        simp [entries, smul_eq_mul]
      rw [hx, PiLp.norm_eq_of_L1, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul, mul_comm ‖x j‖]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (entries n T) (i, j)) (norm_nonneg _)

section FiniteCoordinates
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- A proportional-dimensional coordinate subspace has a unit vector in the sup norm
whose Euclidean norm is bounded independently of the number of coordinates. -/
private lemma bounded_unit_vector (W : Submodule ℝ (ι → ℝ)) (ρ : ℝ) (hρ : 0 < ρ)
    (hd : ρ * Fintype.card ι ≤ Module.finrank ℝ W) :
    ∃ v : W, ‖v‖ = 1 ∧ ρ * (∑ i, ((v : ι → ℝ) i) ^ 2) ≤ 1 := by
  classical
  let e : EuclideanSpace ℝ ι ≃ₗ[ℝ] (ι → ℝ) := WithLp.linearEquiv 2 ℝ _
  let V := W.map e.symm.toLinearMap
  let b := stdOrthonormalBasis ℝ V
  let coords : V →ₗ[ℝ] (ι → ℝ) := e.toLinearMap.comp V.subtype
  let score (i : ι) : ℝ := ∑ j, (coords (b j) i) ^ 2
  have htrace : ∑ i, score i = (Module.finrank ℝ W : ℝ) := by
    unfold score
    rw [sum_comm]
    have hb (j : Fin (Module.finrank ℝ V)) : ∑ i, (coords (b j) i)^2 = 1 := by
      change ∑ i, ((b j : EuclideanSpace ℝ ι) i)^2 = 1
      rw [← EuclideanSpace.real_norm_sq_eq]
      change ‖b j‖ ^ 2 = 1
      rw [b.orthonormal.1 j, one_pow]
    simp_rw [hb, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast e.symm.finrank_map_eq W
  obtain ⟨r, -, hr⟩ := exists_max_image (univ : Finset ι) score univ_nonempty
  have hscore : ρ ≤ score r := by
    by_contra! h
    have hbnd : (∑ i, score i) ≤ (Fintype.card ι : ℝ) * score r := by
      simpa using sum_le_sum (s := (univ : Finset ι)) hr
    rw [htrace] at hbnd
    have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    linarith [mul_lt_mul_of_pos_right h hp]
  let input : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    WithLp.toLp 2 (fun j => coords (b j) r)
  let w := b.repr.symm input
  let v : ι → ℝ := coords w
  have hv : v ∈ W := by
    rcases (Submodule.mem_map.mp w.property) with ⟨z, hz, he⟩
    have hvz : z = v := by
      simpa [coords, v] using congrArg e he
    exact hvz ▸ hz
  have hvr : v r = score r := by
    change coords (b.repr.symm input) r = score r
    rw [← b.sum_repr_symm input]
    simp [input, score, pow_two, smul_eq_mul]
  have hvsum : ∑ i, (v i)^2 = score r := by
    calc
      ∑ i, (v i)^2 = ‖w‖ ^ 2 := by
        change ∑ i, ((w : EuclideanSpace ℝ ι) i)^2 = ‖(w : EuclideanSpace ℝ ι)‖ ^ 2
        exact (EuclideanSpace.real_norm_sq_eq (w : EuclideanSpace ℝ ι)).symm
      _ = ‖input‖ ^ 2 := by rw [show w = b.repr.symm input from rfl, b.repr.symm.norm_map]
      _ = score r := EuclideanSpace.real_norm_sq_eq input
  have hs : score r ≤ ‖v‖ := by
    rw [← hvr]
    exact (le_abs_self (v r)).trans (norm_le_pi_norm v r)
  have hpos : 0 < ‖v‖ := hρ.trans_le (hscore.trans hs)
  refine ⟨‖v‖⁻¹ • (⟨v, hv⟩ : W), ?_, ?_⟩
  · change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hpos.ne']
  · change ρ * (∑ i, (‖v‖⁻¹ * v i)^2) ≤ 1
    simp_rw [mul_pow, ← mul_sum, hvsum, inv_pow, ← div_eq_inv_mul]
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hpos), one_mul]
    exact (mul_le_mul_of_nonneg_right hscore (hρ.trans_le hscore).le).trans
      (by simpa only [pow_two] using pow_le_pow_left₀ (hρ.trans_le hscore).le hs 2)

end FiniteCoordinates

section FiniteCoordinates
variable {ι : Type} [Fintype ι] [Nonempty ι]

private lemma unit_vector_away (Z : Submodule ℝ (ι → ℝ)) (B : Finset ι)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hd : ρ * Fintype.card ι + B.card ≤ Module.finrank ℝ Z) :
    ∃ v : Z, ‖v‖ = 1 ∧ ρ * (∑ i, ((v : ι → ℝ) i) ^ 2) ≤ 1 ∧
      ∀ i ∈ B, (v : ι → ℝ) i = 0 := by
  let f : Z →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun v i => (v : ι → ℝ) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W := f.ker.map Z.subtype
  let e := Submodule.equivMapOfInjective Z.subtype Subtype.val_injective f.ker
  have hr : Module.finrank ℝ f.range ≤ B.card := by
    simpa [Module.finrank_pi] using f.range.finrank_le
  have hsum : (Module.finrank ℝ f.range : ℝ) + (Module.finrank ℝ f.ker : ℝ) =
      Module.finrank ℝ Z := by exact_mod_cast f.finrank_range_add_finrank_ker
  have hr' : (Module.finrank ℝ f.range : ℝ) ≤ B.card := by exact_mod_cast hr
  have hw : ρ * Fintype.card ι ≤ Module.finrank ℝ W := by
    rw [← e.finrank_eq]
    linarith
  obtain ⟨v, hnorm, hsq⟩ := bounded_unit_vector W ρ hρ hw
  obtain ⟨u, hu, he⟩ := Submodule.mem_map.mp v.property
  change (u : ι → ℝ) = (v : ι → ℝ) at he
  refine ⟨u, ?_, ?_, fun i hi => ?_⟩
  · change ‖(u : ι → ℝ)‖ = 1
    rwa [he]
  · rwa [he]
  · exact congrFun (LinearMap.mem_ker.mp hu) ⟨i, hi⟩

omit [Nonempty ι] in
private lemma large_coordinates_card (v : ι → ℝ) (ρ δ : ℝ) (q : ℕ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hq : 1 ≤ q * (ρ * δ^2))
    (hv : ρ * (∑ i, (v i)^2) ≤ 1) :
    (univ.filter (fun i => δ < ‖v i‖)).card ≤ q := by
  classical
  let S := (univ : Finset ι).filter (fun i => δ < ‖v i‖)
  have hcount : (S.card : ℝ) * δ^2 ≤ ∑ i, (v i)^2 := by
    calc
      (S.card : ℝ) * δ^2 = ∑ _i ∈ S, δ^2 := by simp
      _ ≤ ∑ i ∈ S, (v i)^2 := by
        refine sum_le_sum fun i hi => ?_
        have h := (mem_filter.mp hi).2
        simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ hδ.le h.le 2
      _ ≤ ∑ i, (v i)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hmul : 0 < ρ * δ^2 := mul_pos hρ (by positivity)
  have hcard : (S.card : ℝ) ≤ q := (mul_le_mul_iff_left₀ hmul).mp (by
    calc
      (S.card : ℝ) * (ρ * δ^2) = ρ * ((S.card : ℝ) * δ^2) := by ring
      _ ≤ ρ * ∑ i, (v i)^2 := mul_le_mul_of_nonneg_left hcount hρ.le
      _ ≤ 1 := hv
      _ ≤ q * (ρ * δ^2) := hq)
  exact_mod_cast hcard

/-- At each step impose zero coordinates wherever an earlier vector was large.
The cost in dimension is bounded by the Euclidean norm estimate. -/
private lemma choose_vectors (Z : Submodule ℝ (ι → ℝ)) (ρ δ : ℝ) (k q : ℕ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hq : 1 ≤ q * (ρ * δ^2))
    (hd : ρ * Fintype.card ι + (↑(k * q) : ℝ) ≤ Module.finrank ℝ Z) :
    ∃ v : Fin k → Z, (∀ j, ‖v j‖ = 1) ∧
      ∀ i j t, j ≠ t → δ < ‖(v j : ι → ℝ) i‖ → ‖(v t : ι → ℝ) i‖ ≤ δ := by
  classical
  have pick : ∀ (m : ℕ) (B : Finset ι), B.card + m*q ≤ k*q →
      ∃ v : Fin m → Z, (∀ j, ‖v j‖ = 1) ∧
        (∀ j i, i ∈ B → (v j : ι → ℝ) i = 0) ∧
        ∀ i j t, j ≠ t → δ < ‖(v j : ι → ℝ) i‖ → ‖(v t : ι → ℝ) i‖ ≤ δ := by
    intro m
    induction m with
    | zero =>
      intro B _
      exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩
    | succ m ih =>
      intro B hB
      have hB' : (B.card : ℝ) ≤ (↑(k*q) : ℝ) := by
        exact_mod_cast (show B.card ≤ k*q by omega)
      obtain ⟨u, hu, husq, huB⟩ := unit_vector_away Z B ρ hρ (by linarith)
      let S : Finset ι := univ.filter (fun i => δ < ‖(u : ι → ℝ) i‖)
      have hS : S.card ≤ q := large_coordinates_card (u : ι → ℝ) ρ δ q hρ hδ hq husq
      have hnew : (B ∪ S).card + m*q ≤ k*q := by
        have hcard := card_union_le B S
        rw [Nat.succ_mul] at hB
        omega
      obtain ⟨tail, ht, htB, htsep⟩ := ih (B ∪ S) hnew
      refine ⟨Fin.cons u tail, ?_, ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact hu
        | succ j => exact ht j
      · intro j i hi
        cases j using Fin.cases with
        | zero => exact huB i hi
        | succ j => exact htB j i (mem_union_left _ hi)
      · have htS (i : ι) (j : Fin m) (hi : δ < ‖(u : ι → ℝ) i‖) : (tail j : ι → ℝ) i = 0 :=
          htB j i (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hi⟩))
        intro i j t hne hj
        cases j using Fin.cases with
        | zero =>
          cases t using Fin.cases with
          | zero => exact (hne rfl).elim
          | succ t => simpa [htS i t hj] using hδ.le
        | succ j =>
          cases t using Fin.cases with
          | zero =>
            apply le_of_not_gt
            intro hu'
            simp [htS i j hu', not_lt_of_ge hδ.le] at hj
          | succ t => exact htsep i j t (fun h => hne (congrArg Fin.succ h)) hj
  obtain ⟨v, hv, _, hsep⟩ := pick k ∅ (by simp)
  exact ⟨v, hv, hsep⟩

end FiniteCoordinates

private lemma exists_max_coordinate {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    ∃ i, ‖v i‖ = ‖v‖ := by
  obtain ⟨i, -, hi⟩ := exists_max_image (univ : Finset ι) (fun j => ‖v j‖) univ_nonempty
  exact ⟨i, le_antisymm (norm_le_pi_norm v i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (mem_univ _))⟩

/-- The linear combination of unit vectors with disjoint large coordinates has
sup norm between two-thirds and four-thirds of the largest coefficient. -/
private lemma embedding_of_vectors {ι : Type} [Fintype ι] [Nonempty ι]
    (Z : Submodule ℝ (ι → ℝ)) {k : ℕ} (hk : 0 < k) (v : Fin k → Z)
    (hv : ∀ j, ‖v j‖ = 1)
    (hsep : ∀ i j t, j ≠ t → 1 / (3 * (k : ℝ)) < ‖(v j : ι → ℝ) i‖ →
      ‖(v t : ι → ℝ) i‖ ≤ 1 / (3 * (k : ℝ))) : ContainsTwoIsoCopyLInf k Z := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let δ : ℝ := 1 / (3 * (k : ℝ))
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by
    change 1 / (3 * (k : ℝ)) < 1
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hkδ : (k : ℝ) * δ = 1 / 3 := by
    dsimp [δ]
    field_simp
  let L : (Fin k → ℝ) →ₗ[ℝ] Z :=
    { toFun := fun a => ∑ j : Fin k, a j • v j
      map_add' := fun a b => by simp [add_smul, sum_add_distrib]
      map_smul' := fun s a => by simp [mul_smul, smul_sum] }
  refine ⟨L, 2/3, by norm_num, fun a => ?_⟩
  have heval (i : ι) (j : Fin k) : (L a : ι → ℝ) i =
      a j * (v j : ι → ℝ) i + ∑ t ∈ univ.erase j, a t * (v t : ι → ℝ) i := by
    change ((∑ t, a t • v t : Z) : ι → ℝ) i = _
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact (add_sum_erase _ _ (mem_univ j)).symm
  have hrest (i : ι) (j : Fin k) (hi : ∀ t ≠ j, ‖(v t : ι → ℝ) i‖ ≤ δ) :
      ‖∑ t ∈ univ.erase j, a t * (v t : ι → ℝ) i‖ ≤ ‖a‖ / 3 := by
    calc
      _ ≤ ∑ t ∈ univ.erase j, ‖a t * (v t : ι → ℝ) i‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ univ.erase j, ‖a‖ * δ := by
        refine sum_le_sum fun t ht => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm a t) (hi t (mem_erase.mp ht).1)
          (norm_nonneg _) (norm_nonneg _)
      _ ≤ (k : ℝ) * (‖a‖ * δ) := by
        rw [sum_const, nsmul_eq_mul]
        have hcard : ((univ.erase j).card : ℝ) ≤ k := by
          exact_mod_cast ((card_le_card (erase_subset j univ)).trans_eq (by simp))
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (norm_nonneg _) hδ.le)
      _ = ‖a‖ / 3 := by
        calc
          (k : ℝ) * (‖a‖ * δ) = ‖a‖ * ((k : ℝ) * δ) := by ring
          _ = ‖a‖ / 3 := by rw [hkδ]; ring
  constructor
  · obtain ⟨j, hj⟩ := exists_max_coordinate a
    obtain ⟨i, hi⟩ := exists_max_coordinate (v j : ι → ℝ)
    rw [show ‖(v j : ι → ℝ)‖ = 1 from hv j] at hi
    have hl := hrest i j (fun t ht => hsep i j t ht.symm (by rw [hi]; exact hδ1))
    have hb : ‖a‖ ≤ ‖(L a : ι → ℝ) i‖ + ‖a‖ / 3 := by
      calc
        ‖a‖ = ‖a j * (v j : ι → ℝ) i‖ := by rw [norm_mul, hj, hi, mul_one]
        _ = ‖(L a : ι → ℝ) i - ∑ t ∈ univ.erase j, a t * (v t : ι → ℝ) i‖ := by
          rw [heval i j, add_sub_cancel_right]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_right hl _)
    have hnorm := norm_le_pi_norm (L a : ι → ℝ) i
    change (2/3 : ℝ) * ‖a‖ ≤ ‖(L a : ι → ℝ)‖
    linarith
  · change ‖(L a : ι → ℝ)‖ ≤ 2 * (2/3 : ℝ) * ‖a‖
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    have hsmall : ∃ j : Fin k, ∀ t ≠ j, ‖(v t : ι → ℝ) i‖ ≤ δ := by
      by_cases hl : ∃ j, δ < ‖(v j : ι → ℝ) i‖
      · obtain ⟨j, hj⟩ := hl
        exact ⟨j, fun t ht => hsep i j t ht.symm hj⟩
      · exact ⟨⟨0, hk⟩, fun t _ => le_of_not_gt (fun h => hl ⟨t, h⟩)⟩
    obtain ⟨j, hj⟩ := hsmall
    have hl : ‖a j * (v j : ι → ℝ) i‖ ≤ ‖a‖ := by
      rw [norm_mul]
      have hb : ‖(v j : ι → ℝ) i‖ ≤ 1 :=
        (norm_le_pi_norm (v j : ι → ℝ) i).trans (le_of_eq (hv j))
      simpa only [mul_one] using mul_le_mul (norm_le_pi_norm a j) hb
        (norm_nonneg _) (norm_nonneg _)
    rw [heval i j]
    have hb := (norm_add_le _ _).trans (add_le_add hl (hrest i j hj))
    linarith

end OMA.S_mo_346880

open OMA.S_mo_346880

/-- For `X = ℓ₁ⁿ` and `Y = ℓ∞ⁿ`, every subspace of proportional dimension eventually
contains a `2`-isomorphic copy of `ℓ∞ᵏ` for each fixed positive `k`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346880.main) := by
  classical
  rintro ⟨k, d, hk, _, ⟨c, hc, N₀, hgrowth⟩, havoid⟩
  let ρ : ℝ := c / 2
  let δ : ℝ := 1 / (3 * (k : ℝ))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hprod : 0 < ρ * δ^2 := by positivity
  obtain ⟨q, hq⟩ := exists_nat_ge ((ρ * δ^2)⁻¹)
  have hq' : 1 ≤ q * (ρ * δ^2) := by
    simpa only [inv_mul_cancel₀ hprod.ne'] using mul_le_mul_of_nonneg_right hq hprod.le
  obtain ⟨N, hN⟩ := exists_nat_ge ((↑(k*q) : ℝ) / ρ)
  let n := max (max N₀ N) 1
  have hn : 0 < n := (show 0 < (1 : ℕ) by decide).trans_le (le_max_right _ _)
  have hnN : N ≤ n := (le_max_right N₀ N).trans (le_max_left _ _)
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ N).trans (le_max_left _ _)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlarge : (↑(k*q) : ℝ) ≤ ρ * (n : ℝ)^2 := by
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hnN
    have hle := (div_le_iff₀ hρ).mp (hN.trans hNn)
    nlinarith [mul_nonneg hρ.le (show (0 : ℝ) ≤ (n : ℝ)^2 - n by nlinarith)]
  have hn1 : Module.finrank ℝ (L1 n) = n := by
    rw [(WithLp.linearEquiv 1 ℝ (LInfty n)).finrank_eq]
    simp [LInfty]
  have hnInf : Module.finrank ℝ (LInfty n) = n := by simp [LInfty]
  obtain ⟨Z, hZ, hno⟩ := havoid n (L1 n) (LInfty n) hn1 hnInf
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e := entriesIsometry n
  let W := Z.map e.toLinearMap
  let eZ := Submodule.equivMapOfInjective e.toLinearMap e.injective Z
  have hW : ρ * Fintype.card (Fin n × Fin n) + (↑(k*q) : ℝ) ≤ Module.finrank ℝ W := by
    rw [← eZ.finrank_eq, hZ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hd := hgrowth n hnN₀
    dsimp [ρ] at hlarge ⊢
    nlinarith
  obtain ⟨v, hv, hsep⟩ := choose_vectors W ρ δ k q hρ hδ hq' hW
  obtain ⟨T, a, ha, hT⟩ := embedding_of_vectors W hk v hv hsep
  apply hno
  refine ⟨eZ.symm.toLinearMap.comp T, a, ha, fun x => ?_⟩
  have he (z : Z) : ‖eZ z‖ = ‖z‖ := e.norm_map z.val
  have hsymm (w : W) : ‖eZ.symm w‖ = ‖w‖ := by
    calc
      _ = ‖eZ (eZ.symm w)‖ := (he _).symm
      _ = ‖w‖ := by rw [eZ.apply_symm_apply]
  change a * ‖x‖ ≤ ‖eZ.symm (T x)‖ ∧ ‖eZ.symm (T x)‖ ≤ 2 * a * ‖x‖
  rw [hsymm]
  exact hT x

