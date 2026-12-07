import FormalConjectures.GreensOpenProblems.«31»

open Finset

private lemma sum_ge (D : Finset ℕ) (hD : ∀ x ∈ D, 1 ≤ x) :
    D.card * (D.card + 1) ≤ 2 * ∑ x ∈ D, x := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    have h1 : ∀ x ∈ s, 1 ≤ x := fun x hx => hD x (mem_insert_of_mem hx)
    have hsm : s.card + 1 ≤ m := by
      have : insert m s ⊆ Icc 1 m := fun x hx => mem_Icc.2 ⟨hD x hx, (mem_insert.1 hx).elim le_of_eq fun hx' => (hm x hx').le⟩
      simpa [card_insert_of_notMem (fun h => lt_irrefl m (hm m h))] using card_le_card this
    rw [card_insert_of_notMem (fun h => lt_irrefl m (hm m h)), sum_insert (fun h => lt_irrefl m (hm m h))]
    nlinarith [ih h1]

private lemma lindstrom (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [subset_empty.1 (by simpa using hA)]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  set k := A.card; set u : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ); set r : ℕ := ⌊u⌋₊ + 1
  have hu : 0 ≤ u := by positivity
  have hr_gt : u < r := by push_cast [r]; exact Nat.lt_floor_add_one u
  have hr_le : (r : ℝ) ≤ u + 1 := by push_cast [r]; linarith [Nat.floor_le hu]
  by_cases hkr : k ≤ r
  · linarith [show (k : ℝ) ≤ r from Nat.cast_le.2 hkr, Real.sqrt_nonneg (N : ℝ)]
  let e := A.orderIsoOfFin rfl
  let a (i : ℕ) : ℕ := if h : i < k then (e ⟨i, h⟩ : ℕ) else 0
  have hm {i j : ℕ} (hij : i < j) (hj : j < k) : a i < a j := by
    simp only [a, dif_pos (hij.trans hj), dif_pos hj]; exact e.strictMono (Fin.mk_lt_mk.2 hij)
  let P := (Icc 1 r).sigma fun d => range (k - d)
  let f (p : Σ _ : ℕ, ℕ) : ℕ := a (p.2 + p.1) - a p.2
  have hinj : Set.InjOn f (P : Set _) := by
    rintro ⟨d₁, j₁⟩ h1 ⟨d₂, j₂⟩ h2 heq
    simp only [mem_coe, P, mem_sigma, mem_Icc, mem_range] at h1 h2
    have h1' : j₁ + d₁ < k := by omega
    have h2' : j₂ + d₂ < k := by omega
    simp only [f, a, dif_pos h1', dif_pos (by omega : j₁ < k), dif_pos h2', dif_pos (by omega : j₂ < k)] at heq
    have hp := Finset.IsSidon.eq_of_tsub hS (e ⟨j₁ + d₁, h1'⟩).2 (e ⟨j₁, by omega⟩).2
      (e ⟨j₂ + d₂, h2'⟩).2 (e ⟨j₂, by omega⟩).2 (e.strictMono (Fin.mk_lt_mk.2 (by omega)))
      (e.strictMono (Fin.mk_lt_mk.2 (by omega))) heq
    have e1 : j₁ + d₁ = j₂ + d₂ := congrArg Fin.val (e.injective (Subtype.ext hp.1))
    have e2 : j₁ = j₂ := congrArg Fin.val (e.injective (Subtype.ext hp.2))
    exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
  have htri : 2 * ∑ d ∈ Icc 1 r, d = r * (r + 1) := by
    induction r with | zero => simp | succ m ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring
  have hPcard : P.card = r * k - r * (r + 1) / 2 := by
    rw [card_sigma]; simp only [card_range]
    have h1 : ∑ d ∈ Icc 1 r, (k - d) + ∑ d ∈ Icc 1 r, d = r * k := by
      rw [← sum_add_distrib, sum_congr rfl fun d hd => Nat.sub_add_cancel (by have := (mem_Icc.1 hd).2; omega)]
      simp [Nat.card_Icc]
    rw [Nat.eq_sub_of_add_eq h1, show ∑ d ∈ Icc 1 r, d = r * (r + 1) / 2 by omega]
  have hlow := sum_ge (P.image f) fun x hx => by
    obtain ⟨⟨d, j⟩, hp, rfl⟩ := mem_image.1 hx
    simp only [P, mem_sigma, mem_Icc, mem_range] at hp
    have := hm (show j < j + d by omega) (by omega); dsimp [f]; omega
  rw [card_image_of_injOn hinj, sum_image hinj] at hlow
  have hup : ∑ p ∈ P, f p ≤ (r * (r + 1) / 2) * N := by
    rw [sum_sigma]
    have heach d (hd : d ∈ Icc 1 r) : ∑ j ∈ range (k - d), f ⟨d, j⟩ ≤ d * N := by
      have ⟨hd1, hdr⟩ := mem_Icc.1 hd
      have hadd : ∑ j ∈ range (k - d), f ⟨d, j⟩ + ∑ j ∈ range (k - d), a j = ∑ i ∈ Ico d k, a i := by
        dsimp only [f]
        rw [← sum_add_distrib, sum_congr rfl fun j hj => Nat.sub_add_cancel (hm (by omega) (by rw [mem_range] at hj; omega)).le,
          ← Nat.Ico_zero_eq_range, sum_Ico_add' a 0 (k - d) d, zero_add, Nat.sub_add_cancel (by omega)]
      have h1 := sum_range_add_sum_Ico a (show k - d ≤ k by omega)
      have h2 := sum_range_add_sum_Ico a (show d ≤ k by omega)
      have hbd : ∑ i ∈ Ico (k - d) k, a i ≤ d * N :=
        (sum_le_sum fun i hi => by
          have hik : i < k := (mem_Ico.1 hi).2
          simp only [a, dif_pos hik]; exact (mem_Icc.1 (hA (e ⟨i, hik⟩).2)).2).trans_eq (by simp [Nat.card_Ico]; omega)
      omega
    calc _ ≤ ∑ d ∈ Icc 1 r, d * N := sum_le_sum heach
      _ = (∑ d ∈ Icc 1 r, d) * N := (sum_mul ..).symm
      _ = (r * (r + 1) / 2) * N := by congr 1; omega
  have hev : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
  have hnat : P.card * (P.card + 1) ≤ r * (r + 1) * N := by
    have : 2 * (r * (r + 1) / 2 * N) = r * (r + 1) * N := by rw [← mul_assoc, Nat.mul_div_cancel' hev]
    linarith
  have hPr : (P.card : ℝ) = r * k - r * ((r : ℝ) + 1) / 2 := by
    have hle : r * (r + 1) / 2 ≤ r * k := Nat.div_le_of_le_mul (by nlinarith [show r + 1 ≤ k by omega])
    rw [hPcard, Nat.cast_sub hle, Nat.cast_div hev (by norm_num)]; push_cast; ring
  have hsq : (P.card : ℝ) ^ 2 ≤ r * ((r : ℝ) + 1) * N := by
    have : (P.card : ℝ) * (P.card + 1) ≤ r * ((r : ℝ) + 1) * N := by exact_mod_cast hnat
    nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
  by_contra! hgt
  have hu2 : u ^ 2 = (N : ℝ).sqrt := by
    dsimp [u]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hNr.le]; norm_num
  have hrr : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hPgt : (r : ℝ) * ((N : ℝ).sqrt + u / 2) < P.card := by rw [hPr]; nlinarith
  have hPsq : (r : ℝ) ^ 2 * ((N : ℝ) + u * (N : ℝ).sqrt + u ^ 2 / 4) < (P.card : ℝ) ^ 2 := by
    have : ((r : ℝ) * ((N : ℝ).sqrt + u / 2)) ^ 2 < (P.card : ℝ) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (r : ℝ) * ((N : ℝ).sqrt + u / 2) by positivity]
    have : ((r : ℝ) * ((N : ℝ).sqrt + u / 2)) ^ 2 = (r : ℝ) ^ 2 * ((N : ℝ) + u * (N : ℝ).sqrt + u ^ 2 / 4) := by
      linear_combination (r : ℝ) ^ 2 * Real.sq_sqrt hNr.le
    linarith
  have hru : (N : ℝ) < r * u * (N : ℝ).sqrt := by
    have : (N : ℝ) = u * u * (N : ℝ).sqrt := by
      calc (N : ℝ) = (N : ℝ).sqrt ^ 2 := (Real.sq_sqrt hNr.le).symm
        _ = u ^ 2 * (N : ℝ).sqrt := by rw [sq, hu2]
        _ = u * u * (N : ℝ).sqrt := by ring
    nlinarith [Real.rpow_pos_of_pos hNr 4⁻¹, Real.sqrt_pos.2 hNr]
  nlinarith [show (0 : ℝ) ≤ (r : ℝ) ^ 2 * (u ^ 2 / 4) by positivity]

theorem OMA.solution : type_of% @Green31.green_31.variants.upper_li69 := by
  refine ⟨1, Filter.Eventually.of_forall fun N => ?_⟩
  dsimp only [Green31.F, Finset.maxSidonSubsetCard]
  exact (Nat.cast_le (α := ℝ).2 (Finset.sup_le fun B hB => by
    rw [mem_filter, mem_powerset] at hB
    exact Nat.le_floor (lindstrom N B hB.1 hB.2))).trans (Nat.floor_le (by positivity))
