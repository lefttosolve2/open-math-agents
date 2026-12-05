import OMAStatements.S_mo_295285

open Equiv
open OMA.S_mo_295285

lemma P5numOrbits_pos (a b : Perm (Fin 5)) : 0 < numOrbits a b := by
  unfold numOrbits
  rw [Finset.card_pos]
  exact ⟨reach a b (0 : Fin 5), Finset.mem_image.mpr
    ⟨(0 : Fin 5), Finset.mem_univ _, rfl⟩⟩

lemma P5numOrbits_le (a b : Perm (Fin 5)) : numOrbits a b ≤ 5 := by
  unfold numOrbits
  calc
    (Finset.univ.image (reach a b)).card ≤ (Finset.univ : Finset (Fin 5)).card :=
      Finset.card_image_le
    _ = 5 := by simp

def P5orbitFin (π s : Perm (Fin 5)) : Fin 5 :=
  ⟨numOrbits s (s⁻¹ * π) - 1, by
    have hp : 0 < numOrbits s (s⁻¹ * π) := P5numOrbits_pos s (s⁻¹ * π)
    have hl : numOrbits s (s⁻¹ * π) ≤ 5 := P5numOrbits_le s (s⁻¹ * π)
    omega⟩

lemma P5orbitFin_val_add_one (π s : Perm (Fin 5)) :
    (P5orbitFin π s).val + 1 = numOrbits s (s⁻¹ * π) := by
  unfold P5orbitFin
  have hp : 0 < numOrbits s (s⁻¹ * π) := P5numOrbits_pos s (s⁻¹ * π)
  exact Nat.sub_add_cancel hp

lemma P5orbitFin_eq_iff (π s : Perm (Fin 5)) (k : Fin 5) :
    P5orbitFin π s = k ↔ numOrbits s (s⁻¹ * π) = k.val + 1 := by
  constructor
  · intro h
    have hv : (P5orbitFin π s).val = k.val := congrArg Fin.val h
    have hadd := P5orbitFin_val_add_one π s
    omega
  · intro h
    apply Fin.ext
    have hadd := P5orbitFin_val_add_one π s
    omega

def P5pos (r : Fin 7) (k : Fin 5) : Fin 35 :=
  @finProdFinEquiv 7 5 (r, k)

def P5coeff (i : Fin 35) : ℕ :=
  let p : Fin 7 × Fin 5 := (@finProdFinEquiv 7 5).symm i
  factCount (rep p.1) (p.2.val + 1)

def P5targetCoeff (i : Fin 35) : ℕ :=
  let p : Fin 7 × Fin 5 := (@finProdFinEquiv 7 5).symm i
  table p.1 p.2

lemma P5row_sum (r : Fin 7) :
    (∑ s : Perm (Fin 5),
      1000 ^ (P5pos r (P5orbitFin (rep r) s)).val) =
    ∑ k : Fin 5,
      factCount (rep r) (k.val + 1) * 1000 ^ (P5pos r k).val := by
  rw [← Finset.sum_fiberwise' (Finset.univ : Finset (Perm (Fin 5)))
    (fun s => P5orbitFin (rep r) s)
    (fun k : Fin 5 => 1000 ^ (P5pos r k).val)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_const]
  rw [Nat.nsmul_eq_mul]
  have hfilter :
      (Finset.univ.filter fun s : Perm (Fin 5) => P5orbitFin (rep r) s = k) =
        (Finset.univ.filter fun s : Perm (Fin 5) =>
          numOrbits s (s⁻¹ * rep r) = k.val + 1) := by
    apply Finset.filter_congr
    intro s hs
    exact P5orbitFin_eq_iff (rep r) s k
  rw [hfilter]
  rfl

def P5packedContribution (s : Perm (Fin 5)) : ℕ :=
  ∑ r : Fin 7, 1000 ^ (P5pos r (P5orbitFin (rep r) s)).val

def P5packedTotal : ℕ :=
  ∑ s : Perm (Fin 5), P5packedContribution s

lemma P5packedTotal_rows :
    P5packedTotal =
      ∑ r : Fin 7, ∑ k : Fin 5,
        factCount (rep r) (k.val + 1) * 1000 ^ (P5pos r k).val := by
  unfold P5packedTotal P5packedContribution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  exact P5row_sum r

def P5pairSummand (p : Fin 7 × Fin 5) : ℕ :=
  factCount (rep p.1) (p.2.val + 1) * 1000 ^ (P5pos p.1 p.2).val

lemma P5packedTotal_expansion :
    P5packedTotal = ∑ i : Fin 35, P5coeff i * 1000 ^ i.val := by
  rw [P5packedTotal_rows]
  calc
    (∑ r : Fin 7, ∑ k : Fin 5,
        factCount (rep r) (k.val + 1) * 1000 ^ (P5pos r k).val) =
      ∑ p : Fin 7 × Fin 5, P5pairSummand p := by
        exact (Fintype.sum_prod_type (fun p : Fin 7 × Fin 5 => P5pairSummand p)).symm
    _ = ∑ i : Fin 35, P5coeff i * 1000 ^ i.val := by
        exact Fintype.sum_equiv (@finProdFinEquiv 7 5) P5pairSummand
          (fun i : Fin 35 => P5coeff i * 1000 ^ i.val) (fun p => by
            simp [P5pairSummand, P5coeff, P5pos])

lemma P5ofDigits_coeff :
    Nat.ofDigits 1000 (List.ofFn P5coeff) =
      ∑ i : Fin 35, P5coeff i * 1000 ^ i.val := by
  simp only [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.get_ofFn,
    List.length_ofFn, Fin.val_cast, List.sum_ofFn, Fin.cast_cast, Fin.cast_refl, id_eq]

lemma P5factCount_lt (π : Perm (Fin 5)) (k : ℕ) : factCount π k < 1000 := by
  unfold factCount
  calc
    (Finset.univ.filter (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * π) = k)).card ≤
        (Finset.univ : Finset (Perm (Fin 5))).card :=
      Finset.card_filter_le _ _
    _ = 120 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      norm_num [Nat.factorial]
    _ < 1000 := by norm_num

lemma P5coeff_lt (i : Fin 35) : P5coeff i < 1000 := by
  unfold P5coeff
  exact P5factCount_lt _ _

lemma P5targetCoeff_lt (i : Fin 35) : P5targetCoeff i < 1000 := by
  fin_cases i <;> decide +kernel

def P5packedValue : ℕ :=
  120000000000024096000000000012108000000006042072000000004036080000002018052048001010035050024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma P5packedTotal_value : P5packedTotal = P5packedValue := by
  decide +kernel

lemma P5target_ofDigits :
    Nat.ofDigits 1000 (List.ofFn P5targetCoeff) = P5packedValue := by
  decide +kernel

lemma P5coeff_eq_target : P5coeff = P5targetCoeff := by
  apply List.ofFn_injective
  apply Nat.ofDigits_inj_of_len_eq (by norm_num : 1 < 1000)
  · simp
  · rw [List.forall_mem_ofFn_iff]
    intro i
    exact P5coeff_lt i
  · rw [List.forall_mem_ofFn_iff]
    intro i
    exact P5targetCoeff_lt i
  · calc
      Nat.ofDigits 1000 (List.ofFn P5coeff) = P5packedTotal := by
        rw [P5ofDigits_coeff, ← P5packedTotal_expansion]
      _ = P5packedValue := P5packedTotal_value
      _ = Nat.ofDigits 1000 (List.ofFn P5targetCoeff) := P5target_ofDigits.symm

lemma P5main_counts (r : Fin 7) (k : Fin 5) :
    factCount (rep r) (k.val + 1) = table r k := by
  have h := congrFun P5coeff_eq_target (P5pos r k)
  simpa [P5coeff, P5targetCoeff, P5pos] using h

theorem OMA.solution : type_of% @OMA.S_mo_295285.main := by
  intro r k
  exact P5main_counts r k
