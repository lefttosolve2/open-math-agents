import OMAStatements.S_mo_474725

namespace OMA.S_mo_474725

open Finset

private lemma exists_choice_of_coeff_prod_ne_zero {m : ℕ} (h : Fin m → ℕ) :
    ∀ (s : Finset (Fin m)) (μ ν : ℕ → ℕ),
      (∏ j ∈ s, splitColumn (h j)).coeff (μ, ν) ≠ 0 →
      ∃ c : Fin m → ℕ, (∀ j ∈ s, c j ≤ h j) ∧
        (∑ j ∈ s, column (c j)) = μ ∧ (∑ j ∈ s, column (h j - c j)) = ν := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro μ ν hcoeff
    rw [Finset.prod_empty] at hcoeff
    rw [AddMonoidAlgebra.one_def] at hcoeff
    change (Finsupp.single (0 : (ℕ → ℕ) × (ℕ → ℕ)) (1 : ℤ)) (μ, ν) ≠ 0 at hcoeff
    rw [Finsupp.single_apply] at hcoeff
    have hzero : (0 : (ℕ → ℕ) × (ℕ → ℕ)) = (μ, ν) := by
      by_contra hne
      simp [hne] at hcoeff
    have hμ : (0 : ℕ → ℕ) = μ := congrArg Prod.fst hzero
    have hν : (0 : ℕ → ℕ) = ν := congrArg Prod.snd hzero
    refine ⟨fun _ => 0, fun _ hx => (notMem_empty _ hx).elim, ?_, ?_⟩
    · simp [hμ]
    · simp [hν]
  | insert a s ha ih =>
    intro μ ν hcoeff
    rw [Finset.prod_insert ha] at hcoeff
    nth_rw 1 [splitColumn] at hcoeff
    rw [Finset.sum_mul] at hcoeff
    have hcoeff_sum : ∀ (t : Finset (Fin (h a + 1))) (g : BasisAlgebra),
        (∑ i ∈ t, AddMonoidAlgebra.single (column i.val, column (h a - i.val)) (1 : ℤ) * g).coeff (μ, ν) =
        ∑ i ∈ t, (AddMonoidAlgebra.single (column i.val, column (h a - i.val)) (1 : ℤ) * g).coeff (μ, ν) := by
      intro t g
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
        simp
    rw [hcoeff_sum Finset.univ (∏ j ∈ s, splitColumn (h j))] at hcoeff
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    rw [AddMonoidAlgebra.coeff_mul] at hi
    obtain ⟨p, hp, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    obtain ⟨q, hq, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hp_eq : p = (column i.val, column (h a - i.val)) := by
      by_contra hne
      simp [Finsupp.single_apply, Ne.symm hne] at hterm
    have hq_nz : (∏ j ∈ s, splitColumn (h j)).coeff q ≠ 0 := by
      intro hq0
      simp [hq0] at hterm
    have hpq : p + q = (μ, ν) := by
      by_contra hne
      simp [hne] at hterm
    rw [hp_eq] at hpq
    obtain ⟨c, hc_le, hcμ, hcν⟩ := ih q.1 q.2 hq_nz
    refine ⟨Function.update c a i.val, ?_, ?_, ?_⟩
    · intro j hj
      rw [Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · simp only [Function.update_self]
        exact Nat.lt_succ_iff.mp i.isLt
      · have hja : j ≠ a := fun hEq => ha (hEq ▸ hj)
        simp only [Function.update_of_ne hja]
        exact hc_le j hj
    · rw [Finset.sum_insert ha, Function.update_self]
      have hsum_eq : ∑ j ∈ s, column (Function.update c a i.val j) = ∑ j ∈ s, column (c j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hja : j ≠ a := fun hEq => ha (hEq ▸ hj)
        rw [Function.update_of_ne hja]
      rw [hsum_eq, hcμ]
      exact congrArg Prod.fst hpq
    · rw [Finset.sum_insert ha, Function.update_self]
      have hsum_eq : ∑ j ∈ s, column (h j - Function.update c a i.val j) =
          ∑ j ∈ s, column (h j - c j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hja : j ≠ a := fun hEq => ha (hEq ▸ hj)
        rw [Function.update_of_ne hja]
      rw [hsum_eq, hcν]
      exact congrArg Prod.snd hpq

private def singleEntry (hc h0 r t : ℕ) : ℕ :=
  if hc + t = r ∧ hc + t < h0 then 1 else 0

private lemma singleEntry_zero_of_le {hc h0 r t R : ℕ}
    (hh : h0 < R) (hr : R ≤ r ∨ R ≤ t) : singleEntry hc h0 r t = 0 := by
  unfold singleEntry
  split_ifs with h
  · exfalso
    rcases hr with hr | ht <;> omega
  · rfl

private lemma singleEntry_row_sum {hc h0 r R : ℕ} (hch : hc ≤ h0) (hh : h0 < R) :
    column hc r + ∑ t ∈ Finset.range R, singleEntry hc h0 r t = column h0 r := by
  unfold column singleEntry
  by_cases hrc : r < hc
  · have hr0 : r < h0 := lt_of_lt_of_le hrc hch
    have hsum : ∑ t ∈ Finset.range R, (if hc + t = r ∧ hc + t < h0 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with h
      · omega
      · rfl
    simp [hrc, hr0, hsum]
  · by_cases hr0 : r < h0
    · have hmem : r - hc ∈ Finset.range R := by
        rw [Finset.mem_range]
        omega
      have hsum : ∑ t ∈ Finset.range R, (if hc + t = r ∧ hc + t < h0 then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single (r - hc)]
        · split_ifs with h
          · rfl
          · omega
        · intro t _ hne
          split_ifs with h
          · omega
          · rfl
        · intro hnot
          exact (hnot hmem).elim
      simp [hrc, hr0, hsum]
    · have hsum : ∑ t ∈ Finset.range R, (if hc + t = r ∧ hc + t < h0 then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        split_ifs with h
        · omega
        · rfl
      simp [hrc, hr0, hsum]

private lemma singleEntry_col_sum {hc h0 t R : ℕ} (hh : h0 < R) :
    ∑ r ∈ Finset.range R, singleEntry hc h0 r t = column (h0 - hc) t := by
  unfold column singleEntry
  by_cases ht : t < h0 - hc
  · have hmem : hc + t ∈ Finset.range R := by
      rw [Finset.mem_range]
      omega
    have hsum : ∑ r ∈ Finset.range R, (if hc + t = r ∧ hc + t < h0 then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (hc + t)]
      · split_ifs with h
        · rfl
        · omega
      · intro r _ hne
        split_ifs with h
        · omega
        · rfl
      · intro hnot
        exact (hnot hmem).elim
    simp [ht, hsum]
  · have hsum : ∑ r ∈ Finset.range R, (if hc + t = r ∧ hc + t < h0 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with h
      · omega
      · rfl
    simp [ht, hsum]

private lemma singleEntry_col_prefix {hc h0 r t : ℕ} (_hch : hc ≤ h0) :
    column hc r + ∑ s ∈ Finset.range t, singleEntry hc h0 r s =
      if r < hc ∨ (r < h0 ∧ r < hc + t) then 1 else 0 := by
  unfold column singleEntry
  by_cases hrc : r < hc
  · have hsum : ∑ s ∈ Finset.range t, (if hc + s = r ∧ hc + s < h0 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      split_ifs with h
      · omega
      · rfl
    simp [hrc, hsum]
  · by_cases hr0 : r < h0
    · by_cases hrt : r < hc + t
      · have hmem : r - hc ∈ Finset.range t := by
          rw [Finset.mem_range]
          omega
        have hsum : ∑ s ∈ Finset.range t, (if hc + s = r ∧ hc + s < h0 then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single (r - hc)]
          · split_ifs with h
            · rfl
            · omega
          · intro s _ hne
            split_ifs with h
            · omega
            · rfl
          · intro hnot
            exact (hnot hmem).elim
        simp [hrc, hr0, hrt, hsum]
      · have hsum : ∑ s ∈ Finset.range t, (if hc + s = r ∧ hc + s < h0 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          rw [Finset.mem_range] at hs
          split_ifs with h
          · omega
          · rfl
        simp [hrc, hr0, hrt, hsum]
    · have hsum : ∑ s ∈ Finset.range t, (if hc + s = r ∧ hc + s < h0 then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        split_ifs with h
        · omega
        · rfl
      simp [hrc, hr0, hsum]

private lemma singleEntry_col_strict {hc h0 r t : ℕ} (hch : hc ≤ h0) :
    column hc (r + 1) + ∑ s ∈ Finset.range (t + 1), singleEntry hc h0 (r + 1) s ≤
      column hc r + ∑ s ∈ Finset.range t, singleEntry hc h0 r s := by
  rw [singleEntry_col_prefix hch, singleEntry_col_prefix hch]
  split_ifs <;> omega

private lemma singleEntry_lattice_prefix {hc h0 r t : ℕ} :
    ∑ i ∈ Finset.range r, singleEntry hc h0 i t =
      if hc + t < r ∧ hc + t < h0 then 1 else 0 := by
  unfold singleEntry
  by_cases hcond : hc + t < r ∧ hc + t < h0
  · have hmem : hc + t ∈ Finset.range r := by
      rw [Finset.mem_range]
      exact hcond.1
    rw [Finset.sum_eq_single (hc + t)]
    · simp [hcond]
    · intro i _ hne
      split_ifs with h
      · omega
      · rfl
    · intro hnot
      exact (hnot hmem).elim
  · have hsum : ∑ i ∈ Finset.range r, (if hc + t = i ∧ hc + t < h0 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      split_ifs with h
      · omega
      · rfl
    simp [hcond, hsum]

private lemma singleEntry_lattice_mono {hc h0 r t : ℕ} :
    ∑ i ∈ Finset.range (r + 1), singleEntry hc h0 i (t + 1) ≤
      ∑ i ∈ Finset.range r, singleEntry hc h0 i t := by
  rw [singleEntry_lattice_prefix, singleEntry_lattice_prefix]
  split_ifs <;> omega

end OMA.S_mo_474725

theorem OMA.solution : type_of% @OMA.S_mo_474725.main := by
  intro m h μ ν hcoeff
  unfold OMA.S_mo_474725.jackZeroCoeff at hcoeff
  obtain ⟨c, hc_le, hcμ, hcν⟩ :=
    OMA.S_mo_474725.exists_choice_of_coeff_prod_ne_zero h Finset.univ μ ν hcoeff
  have hc_all : ∀ j : Fin m, c j ≤ h j := fun j => hc_le j (Finset.mem_univ j)
  let R : ℕ := (∑ j : Fin m, h j) + 1
  let A : ℕ → ℕ → ℕ := fun r t => ∑ j : Fin m, OMA.S_mo_474725.singleEntry (c j) (h j) r t
  have hh_lt : ∀ j : Fin m, h j < R := fun j => by
    have hle : h j ≤ ∑ k : Fin m, h k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  refine ⟨R, R, A, ?_, ?_, ?_, ?_, ?_⟩
  · intro r t hrt
    refine Finset.sum_eq_zero fun j _ => ?_
    exact OMA.S_mo_474725.singleEntry_zero_of_le (hh_lt j) hrt
  · intro r
    rw [← hcμ]
    simp only [A, Finset.sum_apply, OMA.S_mo_474725.heightSum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact OMA.S_mo_474725.singleEntry_row_sum (hc_all j) (hh_lt j)
  · intro t
    rw [← hcν]
    simp only [A, Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact OMA.S_mo_474725.singleEntry_col_sum (hh_lt j)
  · intro r t
    rw [← hcμ]
    simp only [A, Finset.sum_apply]
    rw [Finset.sum_comm (s := Finset.range (t + 1)), Finset.sum_comm (s := Finset.range t),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    exact OMA.S_mo_474725.singleEntry_col_strict (hc_all j)
  · intro r t
    simp only [A]
    rw [Finset.sum_comm (s := Finset.range (r + 1)), Finset.sum_comm (s := Finset.range r)]
    refine Finset.sum_le_sum fun j _ => ?_
    exact OMA.S_mo_474725.singleEntry_lattice_mono
