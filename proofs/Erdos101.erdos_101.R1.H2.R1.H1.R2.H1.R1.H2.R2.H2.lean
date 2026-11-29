import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R2

open MvPolynomial

lemma totalDegree_pderiv_le {σ R : Type*} [CommSemiring R] (i : σ) (F : MvPolynomial σ R) :
    (pderiv i F).totalDegree ≤ F.totalDegree := by
  classical
  refine Finset.sup_le ?_
  intro m hm
  have hcoeff : coeff m (pderiv i F) ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hcoeff
  have hne : coeff (m + Finsupp.single i 1) F ≠ 0 := left_ne_zero_of_mul hcoeff
  have hle : ((m + Finsupp.single i 1).sum fun _ e => e) ≤ F.totalDegree :=
    le_totalDegree (mem_support_iff.mpr hne)
  have hsum :
      ((m + Finsupp.single i 1).sum fun _ e => e) =
        m.sum (fun _ e => e) + (Finsupp.single i 1).sum (fun _ e => e) :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hsing : (Finsupp.single i 1).sum (fun _ e => e) = 1 :=
    Finsupp.sum_single_index rfl
  have : m.sum (fun _ e => e) + 1 ≤ F.totalDegree := by
    simpa [hsum, hsing] using hle
  exact Nat.le_of_succ_le this

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R2.H2 :=
  fun F => totalDegree_pderiv_le (1 : Fin 2) F
