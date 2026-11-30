import OMAStatements.S_mo_22697

namespace OMA.S_mo_22697

-- Lattice axis, endpoint decomposition, and Catalan induction developed with an-3, lg-6, and log-lead.
theorem axisSeg {d : ℕ} (hd : 0<d) : ∃ e : ℕ → (Fin d → ℤ),
    Function.Injective e ∧ (∀ n, latticeNorm (e n)=n) ∧
    (∀ n i, i≤n → latticeNorm (e n - e i)=n-i) := by
  let j : Fin d := ⟨0, hd⟩
  let e : ℕ → (Fin d → ℤ) := fun n i => if i = j then (n : ℤ) else 0
  have len : ∀ n, latticeNorm (e n) = n := by
    intro n
    unfold latticeNorm
    rw [Finset.sum_eq_single j]
    · simp [e]
    · intro k _ hk; simp [e, hk]
    · simp
  refine ⟨e, fun {n i} h => (len n).symm.trans ((congrArg latticeNorm h).trans (len i)), len, ?_⟩
  intro n i hi
  unfold latticeNorm
  rw [Finset.sum_eq_single j]
  · have hv : (e n - e i) j = ((n-i : ℕ) : ℤ) := by
      change e n j - e i j = _
      simp only [e, if_pos rfl]
      omega
    rw [hv]; simp
  · intro k _ hk; simp [Pi.sub_apply, e, hk]
  · simp

/- Splice inside OMA.S_mo_22697; import Mathlib and open scoped BigOperators. -/
theorem interior (a : ℕ → ℝ) (K : ℝ)
    (h : ∀ n : ℕ, (∑ i ∈ Finset.range (n+1), a i * a (n-i)) ≤ K * a n) :
    ∀ n : ℕ, (∑ i ∈ Finset.range (n+1), a (i+1) * a (n+1-i)) ≤
      (K-2*a 0) * a (n+2) := by
  intro n
  have hh := h (n+2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hh
  have hsub (i : ℕ) : n + 2 - (i + 1) = n + 1 - i := by omega
  simp only [Nat.sub_zero, Nat.sub_self, hsub] at hh
  linarith only [hh]

theorem lowerCatalan (a : ℕ → ℝ) (hpos : ∀ n, 0 < a n) (L : ℝ) (hL : 0 < L)
    (hrec : ∀ n : ℕ, (∑ i ∈ Finset.range (n+1), a (i+1) * a (n+1-i)) ≤ L * a (n+2)) :
    ∀ n, (catalan n : ℝ) * a 1 ^ (n+1) ≤ L^n * a (n+1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [catalan]
    | succ n =>
      have hc : catalan (n+1) = ∑ i ∈ Finset.range (n+1), catalan i * catalan (n-i) :=
        (catalan_succ n).trans (Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n-i)) (n+1))
      change (catalan (n+1) : ℝ) * a 1 ^ (n+2) ≤ L^(n+1) * a (n+2)
      rw [hc, Nat.cast_sum, Finset.sum_mul]
      calc
        _ ≤ ∑ i ∈ Finset.range (n+1), L^n * (a (i+1) * a (n+1-i)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have hj : n-i < n+1 := by omega
          have ha : 0 ≤ a 1 := (hpos 1).le
          have hb : 0 ≤ L := hL.le
          have H := mul_le_mul (ih i hi') (ih (n-i) hj)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha _))
            (mul_nonneg (pow_nonneg hb _) (hpos (i+1)).le)
          have he : n+2 = (i+1) + ((n-i)+1) := by omega
          have hf : i+(n-i) = n := by omega
          have hg : (n-i)+1 = n+1-i := by omega
          calc
            _ = ((catalan i : ℝ) * a 1 ^ (i+1)) *
                ((catalan (n-i) : ℝ) * a 1 ^ ((n-i)+1)) := by
                  rw [Nat.cast_mul, he, pow_add]; ring
            _ ≤ _ := H
            _ = (L^i * L^(n-i)) * (a (i+1) * a (n+1-i)) := by rw [hg]; ring
            _ = L^n * (a (i+1) * a (n+1-i)) := by rw [← pow_add, hf]
        _ = L^n * ∑ i ∈ Finset.range (n+1), a (i+1) * a (n+1-i) := by rw [Finset.mul_sum]
        _ ≤ L^n * (L * a (n+2)) := mul_le_mul_of_nonneg_left (hrec n) (pow_nonneg hL.le _)
        _ = L^(n+1) * a (n+2) := by rw [pow_succ]; ring


theorem radialConclusion (a : ℕ → ℝ) (K : ℝ) (ha : ∀ n, 0 < a n) (hK : 0 < K)
    (hgeo : ∀ n : ℕ, (∑ i ∈ Finset.range (n+1), a i * a (n-i)) ≤ K * a n) :
    2 * a 0 < K ∧ (∀ n : ℕ, a 1 / K ≤ a (n+1) / a n) ∧
    ∀ n : ℕ, (catalan n : ℝ) * a 1 ^ (n+1) / (K-2*a 0)^n ≤ a (n+1) := by
  have hrec := interior a K hgeo
  have hrec0 := hrec 0
  simp only [zero_add, Finset.sum_range_one, Nat.sub_zero] at hrec0
  have hL : 0 < K - 2 * a 0 := by
    by_contra! hn
    have hc := mul_nonpos_of_nonpos_of_nonneg hn (ha 2).le
    have hp := mul_pos (ha 1) (ha 1)
    exact (not_lt_of_ge (le_trans hrec0 hc)) hp
  refine ⟨sub_pos.mp hL, ?_, ?_⟩
  · intro n
    have H := (Finset.single_le_sum (f := fun i : ℕ => a i * a ((n+1)-i))
      (fun i _ => mul_nonneg (ha _).le (ha _).le)
      (show 1 ∈ Finset.range ((n+1)+1) from Finset.mem_range.mpr (by omega))).trans (hgeo (n+1))
    apply (div_le_div_iff₀ hK (ha n)).2
    simpa only [Nat.add_sub_cancel_right, mul_comm K] using H
  · intro n
    apply (div_le_iff₀ (pow_pos hL n)).2
    simpa only [mul_comm (a (n+1))] using lowerCatalan a ha _ hL hrec n

end OMA.S_mo_22697

open OMA.S_mo_22697
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_22697.main := by
  classical
  intro d hd g K hpos hK _hs hconv hbound
  let a : ℕ → ℝ := fun n => g (n : ℝ≥0)
  have ha (n : ℕ) : 0 < a n := hpos _
  obtain ⟨e, heinj, he, hseg⟩ := axisSeg hd
  have hgeo (n : ℕ) : (∑ i ∈ Finset.range (n+1), a i * a (n-i)) ≤ K * a n := by
    let F : (Fin d → ℤ) → ℝ := fun z => g (latticeNorm (e n - z)) * g (latticeNorm (z - 0))
    have hsF : Summable F := hconv (e n) 0
    have hh := (hsF.sum_le_tsum ((Finset.range (n+1)).image e) (fun z _ =>
      mul_nonneg (hpos _).le (hpos _).le)).trans (hbound (e n) 0)
    rw [Finset.sum_image (fun x _ y _ h => heinj h)] at hh
    calc
      _ = ∑ i ∈ Finset.range (n+1), F (e i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hh' := Finset.mem_range.mp hi
        simp [F, a, sub_zero, he, hseg n i (by omega), mul_comm]
      _ ≤ K * a n := by simpa only [F, sub_zero, he, a] using hh
  simpa only [a, Nat.cast_zero, Nat.cast_one] using radialConclusion a K ha hK hgeo
