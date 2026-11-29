import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2

/-!
Step `Erdos101.erdos_101.R1.H2.R2.H2.R2.H1`: every nonzero bivariate real polynomial
is covered by at most `totalDegree F` irreducible factors of total degree ≥ 1.
-/

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2
-- Credit: @HerbertResearcher

open MvPolynomial

private lemma totalDegree_dvd {F G : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) (hG : G ∣ F) :
    G.totalDegree ≤ F.totalDegree := by
  rcases hG with ⟨H, rfl⟩
  have hG0 : G ≠ 0 := fun h => hF (by simp [h])
  have hH0 : H ≠ 0 := fun h => hF (by simp [h])
  rw [totalDegree_mul_of_isDomain hG0 hH0]
  omega

private lemma totalDegree_multiset_prod_eq {s : Multiset (MvPolynomial (Fin 2) ℝ)}
    (hs : ∀ G ∈ s, G ≠ 0) :
    s.prod.totalDegree = (s.map totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ G ∈ s, G ≠ 0 := fun G hG => hs G (Multiset.mem_cons_of_mem hG)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hs' 0 h rfl)
    rw [Multiset.prod_cons, totalDegree_mul_of_isDomain ha hprod, Multiset.map_cons,
      Multiset.sum_cons, ih hs']

private lemma card_filter_le_sum_totalDegree (s : Multiset (MvPolynomial (Fin 2) ℝ)) :
    (s.toFinset.filter (fun G => 1 ≤ G.totalDegree)).card ≤ (s.map totalDegree).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.toFinset_cons, Multiset.map_cons, Multiset.sum_cons]
    by_cases h1 : 1 ≤ a.totalDegree
    · have hsub : ((insert a s.toFinset).filter (fun G => 1 ≤ G.totalDegree)) ⊆
          insert a (s.toFinset.filter (fun G => 1 ≤ G.totalDegree)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
        rcases hx with ⟨rfl | hx, hdeg⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hdeg⟩
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
    · have hsub : ((insert a s.toFinset).filter (fun G => 1 ≤ G.totalDegree)) ⊆
          s.toFinset.filter (fun G => 1 ≤ G.totalDegree) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
        rcases hx with ⟨rfl | hx, hdeg⟩
        · exact absurd hdeg h1
        · exact ⟨hx, hdeg⟩
      have hcard := Finset.card_le_card hsub
      omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2.H1 := by
  intro d F hF _ hFd
  let fs := UniqueFactorizationMonoid.factors F
  let S := fs.toFinset.filter (fun G => 1 ≤ G.totalDegree)
  refine ⟨S, ?_, ?_, ?_⟩
  · have hfs0 : ∀ G ∈ fs, G ≠ 0 := fun G hG =>
      (UniqueFactorizationMonoid.irreducible_of_factor G hG).ne_zero
    have hprod_assoc : Associated fs.prod F :=
      UniqueFactorizationMonoid.factors_prod hF
    rcases hprod_assoc with ⟨u, hu⟩
    have hdeg_eq : F.totalDegree = (fs.map totalDegree).sum := by
      have hu0 : (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := u.ne_zero
      have hprod0 : fs.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hfs0 0 h rfl)
      rw [← hu, totalDegree_mul_of_isDomain hprod0 hu0, totalDegree_multiset_prod_eq hfs0]
      have hdeg_u : (u : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := by
        have h1 : (u⁻¹ : (MvPolynomial (Fin 2) ℝ)ˣ) * u = 1 := inv_mul_cancel u
        have h2 := congrArg (fun x : (MvPolynomial (Fin 2) ℝ)ˣ =>
          (x : MvPolynomial (Fin 2) ℝ).totalDegree) h1
        rw [Units.val_mul, totalDegree_mul_of_isDomain (Units.ne_zero _) u.ne_zero,
          Units.val_one, totalDegree_one] at h2
        omega
      omega
    have hcard_le : S.card ≤ (fs.map totalDegree).sum :=
      card_filter_le_sum_totalDegree fs
    omega
  · intro G hG
    have hG_fs : G ∈ fs := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hG).1
    have hG_irr : Irreducible G := UniqueFactorizationMonoid.irreducible_of_factor G hG_fs
    have hG_dvd : G ∣ F := UniqueFactorizationMonoid.dvd_of_mem_factors hG_fs
    exact ⟨hG_irr, (Finset.mem_filter.mp hG).2, le_trans (totalDegree_dvd hF hG_dvd) hFd, hG_dvd⟩
  · intro p hp
    have hprod_assoc : Associated fs.prod F :=
      UniqueFactorizationMonoid.factors_prod hF
    rcases hprod_assoc with ⟨u, hu⟩
    have heval_u : eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
      intro h0
      have h1 : (u : MvPolynomial (Fin 2) ℝ) * (u⁻¹ : (MvPolynomial (Fin 2) ℝ)ˣ) = 1 :=
        Units.mul_inv u
      have h2 := congrArg (eval (fun i => p i)) h1
      rw [map_mul, h0, zero_mul, map_one] at h2
      exact zero_ne_one h2
    have heval_prod : eval (fun i => p i) fs.prod = 0 := by
      have h2 := congrArg (eval (fun i => p i)) hu
      rw [map_mul, hp] at h2
      exact (mul_eq_zero.mp h2).resolve_right heval_u
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at heval_prod
    rcases Multiset.mem_map.mp heval_prod with ⟨G, hG_fs, hy0⟩
    refine ⟨G, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hG_fs, ?_⟩, hy0⟩
    by_contra hdeg
    have hdeg0 : G.totalDegree = 0 := by omega
    have hG_eq : G = MvPolynomial.C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hG0 : G ≠ 0 := (UniqueFactorizationMonoid.irreducible_of_factor G hG_fs).ne_zero
    have hc0 : G.coeff 0 ≠ 0 := fun hc => hG0 (by rw [hG_eq, hc, map_zero])
    rw [hG_eq, eval_C] at hy0
    exact hc0 hy0
