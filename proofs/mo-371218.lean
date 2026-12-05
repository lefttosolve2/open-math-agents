import OMAStatements.S_mo_371218

open scoped BigOperators

theorem OMA.S_mo_371218.cover_has_modular_zero_sum {p m k : ℕ} [NeZero p]
    (v : Fin k → Fin m → ZMod p)
    (hcover : ∀ x : Fin m → ZMod p, ∃ i, v i ⬝ᵥ x = 0) :
    ∃ s : Finset (Fin k), s.Nonempty ∧ (∑ i ∈ s, v i) = 0 := by
  classical
  let χ (y : Fin m → ZMod p) : AddChar (Fin m → ZMod p) ℂ :=
    { toFun := fun x => ZMod.stdAddChar (y ⬝ᵥ x)
      map_zero_eq_one' := by rw [dotProduct_zero, AddChar.map_zero_eq_one]
      map_add_eq_mul' := fun x z => by rw [dotProduct_add, AddChar.map_add_eq_mul] }
  have hsum (y : Fin m → ZMod p) (hy : y ≠ 0) : ∑ x, χ y x = 0 := by
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro h
    apply hy
    funext j
    have hvalue : χ y (Pi.single j 1) = 1 := by rw [h, AddChar.zero_apply]
    change ZMod.stdAddChar (y ⬝ᵥ Pi.single j 1) = 1 at hvalue
    rw [dotProduct_single_one, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at hvalue
    exact ZMod.injective_stdAddChar hvalue
  have hprod (s : Finset (Fin k)) (x : Fin m → ZMod p) :
      (∏ i ∈ s, χ (v i) x) = χ (∑ i ∈ s, v i) x := by
    have hsym (y : Fin m → ZMod p) : χ y x = χ x y :=
      congrArg (fun z : ZMod p => ZMod.stdAddChar z) (dotProduct_comm y x)
    simp only [hsym]
    change _ = (χ x).toMonoidHom (Multiplicative.ofAdd (∑ i ∈ s, v i))
    simp only [ofAdd_sum, map_prod, AddChar.toMonoidHom_apply, toAdd_ofAdd]
  by_contra! h
  let term (s : Finset (Fin k)) := (-1 : ℂ) ^ s.card * (∑ x, χ (∑ i ∈ s, v i) x)
  -- Expand the products that vanish by the covering hypothesis, then exchange the sums.
  have htotal : ∑ s : Finset (Fin k), term s = 0 := calc
    _ = ∑ s : Finset (Fin k), ∑ x : Fin m → ZMod p,
          (-1 : ℂ) ^ s.card * χ (∑ i ∈ s, v i) x := by
      simp only [term, Finset.mul_sum]
    _ = ∑ x : Fin m → ZMod p, ∏ i, (1 - χ (v i) x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.prod_sub, Finset.powerset_univ, Finset.prod_const_one, mul_one, hprod]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      obtain ⟨i, hi⟩ := hcover x
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      change 1 - ZMod.stdAddChar (v i ⬝ᵥ x) = 0
      rw [hi, AddChar.map_zero_eq_one, sub_self]
  have hterm (s : Finset (Fin k)) (hs : s ≠ ∅) : term s = 0 := by
    dsimp only [term]
    rw [hsum _ (h s (Finset.nonempty_iff_ne_empty.mpr hs)), mul_zero]
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _) (fun s _ hs => hterm s hs)] at htotal
  have hcard : (Fintype.card (Fin m → ZMod p) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply hcard
  simpa [term, χ] using htotal

theorem OMA.solution : type_of% @OMA.S_mo_371218.main := by
  intro p m n k hp a b L hb hcover hbound
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨s, hs, hmod⟩ :=
    OMA.S_mo_371218.cover_has_modular_zero_sum (fun i j => (a i j : ZMod p)) hcover
  have hzero (j : Fin m) : ∑ i ∈ s, a i j = 0 := by
    have hlo : (∑ i : Fin k, min (a i j) 0) ≤ ∑ i ∈ s, a i j :=
      (Finset.sum_le_sum_of_subset_of_nonpos' (Finset.subset_univ s)
        (fun i _ _ => min_le_right (a i j) 0)).trans
        (Finset.sum_le_sum fun i _ => min_le_left (a i j) 0)
    have hhi : (∑ i ∈ s, a i j) ≤ ∑ i : Fin k, max (a i j) 0 :=
      (Finset.sum_le_sum fun i _ => le_max_left (a i j) 0).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          (fun i _ _ => le_max_right (a i j) 0))
    have hdvd : (p : ℤ) ∣ ∑ i ∈ s, a i j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [Int.cast_sum, Finset.sum_apply, Pi.zero_apply] using congrFun hmod j
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
    rw [Int.natAbs_natCast, ← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]
    exact abs_lt.mpr ⟨(hbound j).1.trans_le hlo, hhi.trans_lt (hbound j).2⟩
  refine ⟨s, hs, hzero, ?_⟩
  simp only [hb, ← map_sum]
  have hreal : (∑ i ∈ s, fun j : Fin m => (a i j : ℝ)) = 0 := by
    funext j
    simpa only [Finset.sum_apply, Int.cast_sum, Int.cast_zero, Pi.zero_apply] using
      congrArg (fun z : ℤ => (z : ℝ)) (hzero j)
  rw [hreal, map_zero]
