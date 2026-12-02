import OMAStatements.S_mo_22697

open Finset OMA.S_mo_22697

namespace OMA.X_mo_22697

private theorem norm_spike {d : ℕ} (i : Fin d) (x y : ℤ) :
    latticeNorm (Pi.single i x - Pi.single i y) = (x-y).natAbs := by
  unfold latticeNorm
  rw [← Pi.single_sub]
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

end OMA.X_mo_22697

open OMA.X_mo_22697

theorem OMA.solution : type_of% @OMA.S_mo_22697.main := by
  intro d hd g K hg hK _ hsum hconv
  classical
  let a (n : ℕ) : ℝ := g n
  have ha (n : ℕ) : 0 < a n := hg _
  let i : Fin d := ⟨0,hd⟩
  let v : ℕ ↪ (Fin d → ℤ) := ⟨fun n => Pi.single i (n : ℤ), by
    intro m n h
    have he := congrFun h i
    simp at he
    exact he⟩
  have hnorm (j k : ℕ) : latticeNorm (v j - v k) = ((j : ℤ) - (k : ℤ)).natAbs :=
    norm_spike i j k
  have hnorm' (j k : ℕ) (hjk : k ≤ j) : latticeNorm (v j - v k) = j-k := by
    rw [hnorm]
    omega
  have hline (n : ℕ) : (∑ i ∈ range (n+1), a i * a (n-i)) ≤ K * a n := by
    let f (z : Fin d → ℤ) := g (latticeNorm (v n-z)) * g (latticeNorm (z-v 0))
    have h := (hsum (v n) (v 0)).sum_le_tsum ((range (n+1)).map v)
      (fun z _ => (mul_pos (hg _) (hg _)).le)
    have h' := h.trans (hconv (v n) (v 0))
    change (∑ z ∈ (range (n+1)).map v, f z) ≤ K * g (latticeNorm (v n - v 0)) at h'
    rw [Finset.sum_map, hnorm' n 0 (Nat.zero_le _), Nat.sub_zero] at h'
    convert h' using 1
    apply sum_congr rfl
    intro j hj
    simp only [f, a, hnorm' n j (by have := mem_range.mp hj; omega),
      hnorm' j 0 (Nat.zero_le _), Nat.sub_zero, mul_comm]
  have hInterior (n : ℕ) :
      (∑ i ∈ range (n+1), a (i+1) * a (n-i+1)) ≤ (K-2*a 0)*a (n+2) := by
    have h := hline (n+2)
    rw [sum_range_succ, sum_range_succ'] at h
    simp only [Nat.sub_self, Nat.sub_zero, zero_add] at h
    have he : (∑ i ∈ range (n+1), a (i+1)*a (n+2-(i+1))) =
        ∑ i ∈ range (n+1), a (i+1)*a (n-i+1) := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [show n+2-(j+1)=n-j+1 by omega]
    rw [he] at h
    linarith
  let D := K - 2 * a 0
  have hD : 0 < D := by
    have h := hInterior 0
    simp only [sum_range_one, zero_add, Nat.zero_sub] at h
    exact pos_of_mul_pos_left ((mul_pos (ha 1) (ha 1)).trans_le h) (ha _).le
  refine ⟨by dsimp [D] at hD; simpa [a] using sub_pos.mp hD, ?_, ?_⟩
  · intro n
    have hb : a 1 * a n ≤ K * a (n+1) := by
      apply le_trans _ (hline (n+1))
      have h := single_le_sum (f := fun i => a i * a (n+1-i))
        (fun i _ => (mul_pos (ha _) (ha _)).le) (show 1 ∈ range (n+1+1) by simp)
      simpa using h
    have h' : a 1 / K ≤ a (n+1) / a n :=
      (div_le_div_iff₀ hK (ha n)).mpr (by simpa [mul_comm] using hb)
    simpa [a] using h'
  · suffices h : ∀ n : ℕ, (catalan n : ℝ) * a 1 ^ (n+1) / D^n ≤ a (n+1) by simpa [a,D] using h
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => simp
      | succ n =>
        have he : (∑ j : Fin (n+1), (catalan j.val : ℝ) * (catalan (n-j.val) : ℝ)) =
            (catalan (n+1) : ℝ) := by simp only [catalan_succ, Nat.cast_sum, Nat.cast_mul]
        apply (div_le_iff₀ (pow_pos hD (n+1))).2
        have hrec := hInterior n
        rw [← Fin.sum_univ_eq_sum_range] at hrec
        have hb : (catalan (n+1) : ℝ) * a 1 ^ (n+2) / D^n ≤
            ∑ j : Fin (n+1), a (j.val+1) * a (n-j.val+1) := by
          rw [← he, sum_mul, sum_div]
          apply sum_le_sum
          intro j _
          have hj := j.isLt
          have h₁ := ih j.val (by omega)
          have h₂ := ih (n-j.val) (by omega)
          have hpos : 0 ≤ (catalan (n-j.val) : ℝ) * a 1 ^ (n-j.val+1) / D^(n-j.val) :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (ha 1).le _)) (pow_nonneg hD.le _)
          calc
            _ = ((catalan j.val : ℝ) * a 1^(j.val+1) / D^j.val) *
                ((catalan (n-j.val) : ℝ) * a 1^(n-j.val+1) / D^(n-j.val)) := by
              rw [div_mul_div_comm, ← pow_add, show j.val + (n-j.val) = n by omega,
                show n+2 = (j.val+1)+(n-j.val+1) by omega, pow_add]
              ring
            _ ≤ _ := mul_le_mul h₁ h₂ hpos (ha _).le
        have H := (div_le_iff₀ (pow_pos hD n)).mp (hb.trans hrec)
        calc
          _ ≤ _ := H
          _ = _ := by rw [pow_succ]; ring
