import OMAStatements.S_oeis_a182319

namespace OMA.Aux182319
open Finset
open OMA.S_oeis_a182319

abbrev R := PowerSeries (Polynomial ℚ)

noncomputable def q : R := 1 + PowerSeries.X
noncomputable def u : R := PowerSeries.X * t
noncomputable def P (m : ℕ) : R := ∏ i ∈ Finset.range m, (q ^ i * (1 + u) - 1)

def ones {m : ℕ} (M : Fin m → Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin m × Fin m => M p.1 p.2 = true)).card
def diag {m : ℕ} (M : Fin m → Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i => M i i = true)).card
def S (m : ℕ) : Finset (Fin m → Fin m → Bool) :=
  Finset.univ.filter (fun M => (∀ i j, M i j = true → i ≤ j) ∧ (∀ i, ∃ j, M i j = true))

lemma alt_prod (j : ℕ) :
    (-1 : R) ^ j * ∏ i ∈ Finset.Icc 1 j, (1 - q ^ i * (1 + u)) =
      ∏ i ∈ Finset.range j, (q ^ (i + 1) * (1 + u) - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ← ih]
    ring

lemma P_succ (j : ℕ) : P (j + 1) = u * ∏ i ∈ Finset.range j, (q ^ (i + 1) * (1 + u) - 1) := by
  unfold P
  rw [Finset.prod_range_succ']
  ring

lemma G_eq (J : ℕ) : G J = ∑ j ∈ Finset.range J, P (j + 1) := by
  unfold G
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [P_succ, ← alt_prod]
  rfl

lemma X_dvd_factor (i : ℕ) : (PowerSeries.X : R) ∣ q ^ i * (1 + u) - 1 := by
  rw [PowerSeries.X_dvd_iff]
  simp [q, u]

lemma coeff_P_zero {n m : ℕ} (h : n < m) : PowerSeries.coeff n (P m) = 0 := by
  have hd : (PowerSeries.X : R) ^ m ∣ P m := by
    have := Finset.prod_dvd_prod_of_dvd (s := Finset.range m) (fun _ => (PowerSeries.X : R))
      (fun i => q ^ i * (1 + u) - 1) (fun i _ => X_dvd_factor i)
    simpa [P] using this
  exact PowerSeries.X_pow_dvd_iff.mp hd n h

noncomputable def c {m : ℕ} (i j : Fin m) : R := if i = j then u else PowerSeries.X

lemma wt_eq {m : ℕ} (M : Fin m → Fin m → Bool) :
    (PowerSeries.X : R) ^ ones M * t ^ diag M =
      ∏ i, ∏ j, (if M i j = true then c i j else (1 : R)) := by
  have h1 : (PowerSeries.X : R) ^ ones M =
      ∏ i : Fin m, ∏ j : Fin m, (if M i j = true then (PowerSeries.X : R) else 1) := by
    unfold ones
    rw [← Finset.prod_const, Finset.prod_filter]
    exact Fintype.prod_prod_type' (fun i j => if M i j = true then (PowerSeries.X : R) else 1)
  have h2 : (t : R) ^ diag M =
      ∏ i : Fin m, ∏ j : Fin m, (if (M i j = true ∧ i = j) then (t : R) else 1) := by
    unfold diag
    rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      exact fun h => hj h.2.symm
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hM : M i j = true
  · by_cases hij : i = j
    · subst hij
      simp [hM, c, u]
    · simp [hM, hij, c]
  · simp [hM]

lemma row_prod {m : ℕ} (i : Fin m) :
    ∏ j : Fin m, (if i ≤ j then 1 + c i j else (1 : R)) = q ^ (m - 1 - (i : ℕ)) * (1 + u) := by
  have h : ∀ j : Fin m, (if i ≤ j then 1 + c i j else (1 : R)) =
      (if j = i then 1 + u else 1) * (if i < j then q else 1) := by
    intro j
    by_cases h1 : j = i
    · subst h1
      simp [c]
    · by_cases h2 : i < j
      · have h3 : i ≤ j := h2.le
        have h4 : ¬ i = j := fun h => h1 h.symm
        simp [c, q, h1, h2, h3, h4]
      · have h3 : ¬ i ≤ j := fun h => h2 (lt_of_le_of_ne h (fun h' => h1 h'.symm))
        simp [h1, h2, h3]
  have e1 : ∏ j : Fin m, (if j = i then 1 + u else (1 : R)) = 1 + u := by simp
  have e2 : ∏ j : Fin m, (if i < j then q else (1 : R)) = q ^ (m - 1 - (i : ℕ)) := by
    rw [← Finset.prod_filter (fun j : Fin m => i < j) (fun _ => q), Finset.prod_const,
      Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib, e1, e2, mul_comm]

lemma row_sum {m : ℕ} (i : Fin m) :
    ∑ r ∈ (Finset.univ : Finset (Fin m → Bool)).filter
        (fun r => (∀ j, r j = true → i ≤ j) ∧ ∃ j, r j = true),
      ∏ j, (if r j = true then c i j else (1 : R)) = q ^ (m - 1 - (i : ℕ)) * (1 + u) - 1 := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin m → Bool), A = Fintype.piFinset
      (fun j : Fin m => if i ≤ j then (Finset.univ : Finset Bool) else {false}) := ⟨_, rfl⟩
  have hz : (fun _ => false : Fin m → Bool) ∈ A := by
    rw [hA, Fintype.mem_piFinset]
    intro j
    by_cases h : i ≤ j <;> simp [h]
  have hfil : (Finset.univ : Finset (Fin m → Bool)).filter
        (fun r => (∀ j, r j = true → i ≤ j) ∧ ∃ j, r j = true) = A.erase (fun _ => false) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hA,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, j, hj⟩
      refine ⟨fun h => ?_, fun j => ?_⟩
      · simp [h] at hj
      · by_cases h : i ≤ j
        · simp [h]
        · have hr' : r j = false := by
            cases hr : r j
            · rfl
            · exact absurd (h1 j hr) h
          simp [h, hr']
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => ?_, ?_⟩
      · by_contra h
        have h3 := h2 j
        simp [h] at h3
        simp [h3] at hj
      · by_contra hne
        apply h1
        funext j
        cases hr : r j
        · rfl
        · exact absurd ⟨j, hr⟩ hne
  have key := Finset.prod_univ_sum
    (fun j : Fin m => if i ≤ j then (Finset.univ : Finset Bool) else {false})
    (fun j b => if b = true then c i j else (1 : R))
  have hsum : ∑ r ∈ A, ∏ j, (if r j = true then c i j else (1 : R)) =
      ∏ j : Fin m, (if i ≤ j then 1 + c i j else (1 : R)) := by
    rw [hA]
    refine key.symm.trans ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : i ≤ j
    · rw [if_pos h, if_pos h, Fintype.sum_bool]
      simp [add_comm]
    · rw [if_neg h, if_neg h, Finset.sum_singleton]
      simp
  have hadd := Finset.add_sum_erase A
    (fun r : Fin m → Bool => ∏ j, (if r j = true then c i j else (1 : R))) hz
  rw [hfil, ← row_prod, ← hsum, ← hadd]
  simp

lemma S_sum (m : ℕ) :
    ∑ M ∈ S m, (PowerSeries.X : R) ^ ones M * t ^ diag M = P m := by
  have hS : S m = Fintype.piFinset (fun i : Fin m =>
      (Finset.univ : Finset (Fin m → Bool)).filter
        (fun r => (∀ j, r j = true → i ≤ j) ∧ ∃ j, r j = true)) := by
    ext M
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, h2 i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  have key := Finset.prod_univ_sum
    (fun i : Fin m => (Finset.univ : Finset (Fin m → Bool)).filter
        (fun r => (∀ j, r j = true → i ≤ j) ∧ ∃ j, r j = true))
    (fun i r => ∏ j, (if r j = true then c i j else (1 : R)))
  rw [hS, Finset.sum_congr rfl (fun M _ => wt_eq M)]
  refine key.symm.trans ?_
  refine (Finset.prod_congr rfl fun i _ => row_sum i).trans ?_
  exact (Fin.prod_univ_eq_prod_range (fun k => q ^ (m - 1 - k) * (1 + u) - 1) m).trans
    (Finset.prod_range_reflect (fun k => q ^ k * (1 + u) - 1) m)

lemma coeff_wt (n a b : ℕ) :
    PowerSeries.coeff n ((PowerSeries.X : R) ^ a * t ^ b) =
      if a = n then (Polynomial.X : Polynomial ℚ) ^ b else 0 := by
  have ht : (t : R) ^ b = PowerSeries.C (Polynomial.X ^ b) := by
    unfold t
    rw [map_pow]
  rw [ht, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
  by_cases h : a = n
  · subst h
    simp
  · split_ifs
    all_goals first | rfl | (exfalso; omega)

lemma diag_le {m : ℕ} (M : Fin m → Fin m → Bool) : diag M ≤ ones M := by
  unfold diag ones
  apply Finset.card_le_card_of_injOn (fun i => (i, i))
  · intro i hi
    simpa using hi
  · intro a _ b _ h
    simpa using h

lemma per_m (n m : ℕ) :
    PowerSeries.coeff n (P m) = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((((Finset.univ : Finset (Fin m → Fin m → Bool)).filter (fun M =>
      (∀ i j, M i j = true → i ≤ j) ∧ (∀ i, ∃ j, M i j = true) ∧
      (Finset.univ.filter (fun p : Fin m × Fin m => M p.1 p.2 = true)).card = n ∧
      (Finset.univ.filter (fun i => M i i = true)).card = k)).card : ℕ) : ℚ) *
        Polynomial.X ^ k := by
  have step1 : PowerSeries.coeff n (P m) =
      ∑ M ∈ S m, (if ones M = n then (Polynomial.X : Polynomial ℚ) ^ diag M else 0) := by
    rw [← S_sum m, map_sum]
    exact Finset.sum_congr rfl fun M _ => coeff_wt n _ _
  have step2 : ∑ M ∈ S m, (if ones M = n then (Polynomial.X : Polynomial ℚ) ^ diag M else 0) =
      ∑ M ∈ (S m).filter (fun M => ones M = n), (Polynomial.X : Polynomial ℚ) ^ diag M :=
    (Finset.sum_filter _ _).symm
  have hmaps : ∀ M ∈ (S m).filter (fun M => ones M = n), diag M ∈ Finset.range (n + 1) := by
    intro M hM
    rw [Finset.mem_range]
    have h1 := diag_le M
    have h2 := (Finset.mem_filter.mp hM).2
    omega
  have step3 := Finset.sum_fiberwise_of_maps_to hmaps
    (fun M => (Polynomial.X : Polynomial ℚ) ^ diag M)
  rw [step1, step2, ← step3]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ M ∈ ((S m).filter (fun M => ones M = n)).filter (fun M => diag M = k),
      (Polynomial.X : Polynomial ℚ) ^ diag M = Polynomial.X ^ k :=
    fun M hM => by rw [(Finset.mem_filter.mp hM).2]
  have hc : ((Finset.univ : Finset (Fin m → Fin m → Bool)).filter (fun M =>
      (∀ i j, M i j = true → i ≤ j) ∧ (∀ i, ∃ j, M i j = true) ∧
      (Finset.univ.filter (fun p : Fin m × Fin m => M p.1 p.2 = true)).card = n ∧
      (Finset.univ.filter (fun i => M i i = true)).card = k)) =
      ((S m).filter (fun M => ones M = n)).filter (fun M => diag M = k) := by
    ext M
    have hSm : M ∈ S m ↔ ((∀ i j, M i j = true → i ≤ j) ∧ (∀ i, ∃ j, M i j = true)) := by
      unfold S
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSm]
    simp only [ones, diag]
    tauto
  rw [hc, Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, map_natCast]

end OMA.Aux182319

open OMA.Aux182319 OMA.S_oeis_a182319 in
theorem OMA.solution : type_of% @OMA.S_oeis_a182319.main := by
  intro n hn J hJ
  rw [OMA.Aux182319.G_eq, map_sum]
  have h1 : ∑ j ∈ Finset.range J, PowerSeries.coeff n (P (j + 1)) =
      ∑ j ∈ Finset.range n, PowerSeries.coeff n (P (j + 1)) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hJ)
    intro j _ hj
    apply coeff_P_zero
    simp only [Finset.mem_range, not_lt] at hj
    omega
  have h2 : ∑ j ∈ Finset.range n, PowerSeries.coeff n (P (j + 1)) =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (P m) := by
    have h := Finset.sum_range_succ' (fun m => PowerSeries.coeff n (P m)) n
    have hP : P 0 = 1 := by simp [P]
    have h0 : PowerSeries.coeff n (P 0) = 0 := by
      rw [hP, PowerSeries.coeff_one, if_neg (by omega)]
    simp only [h0, add_zero] at h
    exact h.symm
  rw [h1, h2, Finset.sum_congr rfl (fun m _ => per_m n m), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← map_sum]
  simp only [T, Nat.cast_sum]
