import OMAStatements.S_mo_275077
import Mathlib

open Polynomial

theorem OMA.peel_275077 (u : ℂ[X]) (d : ℕ) (hu : u.natDegree ≤ d) (hd : 1 ≤ d) :
    ∃ u1 u' : ℂ[X], u = u1 * u' ∧ u1.natDegree ≤ 1 ∧ u'.natDegree ≤ d - 1 ∧
      (u.natDegree = d → u1.natDegree = 1 ∧ u'.natDegree = d - 1) := by
  by_cases h : u.natDegree = d
  · have hdeg : u.degree ≠ 0 := by
      intro h0
      have : u.natDegree = 0 := natDegree_eq_of_degree_eq_some h0
      omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root u hdeg
    refine ⟨X - C a, u /ₘ (X - C a), ((mul_divByMonic_eq_iff_isRoot).mpr ha).symm, ?_, ?_, ?_⟩
    · rw [natDegree_X_sub_C]
    · rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]; omega
    · intro _
      rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]; omega
  · refine ⟨1, u, (one_mul u).symm, by simp, by omega, fun h' => absurd h' h⟩

noncomputable def OMA.diag_275077 : ℂ →+* ℂ × ℂ := RingHom.prod (RingHom.id ℂ) (RingHom.id ℂ)

noncomputable def OMA.phi_275077 (u v : ℂ[X]) : (ℂ × ℂ)[X] :=
  C ((1 : ℂ), (0 : ℂ)) * u.map OMA.diag_275077 + C ((0 : ℂ), (1 : ℂ)) * v.map OMA.diag_275077

theorem OMA.phi_mul_275077 (u v u' v' : ℂ[X]) :
    OMA.phi_275077 (u * u') (v * v') = OMA.phi_275077 u v * OMA.phi_275077 u' v' := by
  have h11 : (C ((1 : ℂ), (0 : ℂ)) : (ℂ × ℂ)[X]) * C ((1 : ℂ), (0 : ℂ)) = C ((1 : ℂ), (0 : ℂ)) := by
    rw [← C_mul]; congr 1; ext <;> simp
  have h12 : (C ((1 : ℂ), (0 : ℂ)) : (ℂ × ℂ)[X]) * C ((0 : ℂ), (1 : ℂ)) = 0 := by
    rw [← C_mul, ← C_0]; congr 1; ext <;> simp
  have h22 : (C ((0 : ℂ), (1 : ℂ)) : (ℂ × ℂ)[X]) * C ((0 : ℂ), (1 : ℂ)) = C ((0 : ℂ), (1 : ℂ)) := by
    rw [← C_mul]; congr 1; ext <;> simp
  simp only [OMA.phi_275077, Polynomial.map_mul]
  linear_combination (-1 : (ℂ × ℂ)[X]) * (u.map OMA.diag_275077 * u'.map OMA.diag_275077) * h11 +
    (-1 : (ℂ × ℂ)[X]) * (u.map OMA.diag_275077 * v'.map OMA.diag_275077 + v.map OMA.diag_275077 * u'.map OMA.diag_275077) * h12 +
    (-1 : (ℂ × ℂ)[X]) * (v.map OMA.diag_275077 * v'.map OMA.diag_275077) * h22

theorem OMA.phi_fst_275077 (u v : ℂ[X]) : (OMA.phi_275077 u v).map (RingHom.fst ℂ ℂ) = u := by
  ext n
  simp [OMA.phi_275077, coeff_C_mul, OMA.diag_275077]

theorem OMA.phi_snd_275077 (u v : ℂ[X]) : (OMA.phi_275077 u v).map (RingHom.snd ℂ ℂ) = v := by
  ext n
  simp [OMA.phi_275077, coeff_C_mul, OMA.diag_275077]

theorem OMA.phi_eq_275077 (p : (ℂ × ℂ)[X]) :
    OMA.phi_275077 (p.map (RingHom.fst ℂ ℂ)) (p.map (RingHom.snd ℂ ℂ)) = p := by
  ext n
  · simp [OMA.phi_275077, coeff_C_mul, OMA.diag_275077]
  · simp [OMA.phi_275077, coeff_C_mul, OMA.diag_275077]

theorem OMA.phi_deg_275077 (u v : ℂ[X]) :
    (OMA.phi_275077 u v).natDegree = max u.natDegree v.natDegree := by
  apply le_antisymm
  · unfold OMA.phi_275077
    refine (natDegree_add_le _ _).trans (max_le_max ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans natDegree_map_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_map_le
  · apply max_le
    · conv_lhs => rw [← OMA.phi_fst_275077 u v]
      exact natDegree_map_le
    · conv_lhs => rw [← OMA.phi_snd_275077 u v]
      exact natDegree_map_le

theorem OMA.claim_275077 (d : ℕ) : 1 ≤ d → ∀ u v : ℂ[X], u.natDegree ≤ d → v.natDegree ≤ d →
    (u.natDegree = d ∨ v.natDegree = d) →
    ∃ factors : List ((ℂ × ℂ)[X]), (∀ q ∈ factors, q.natDegree = 1) ∧
      factors.prod = OMA.phi_275077 u v := by
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro _ u v hu hv huv
    by_cases hd : d = 0
    · subst hd
      refine ⟨[OMA.phi_275077 u v], ?_, by simp⟩
      intro q hq
      rw [List.mem_singleton] at hq
      rw [hq, OMA.phi_deg_275077]
      omega
    · obtain ⟨u1, u', rfl, hu1, hu', hu''⟩ := OMA.peel_275077 u (d + 1) hu (by omega)
      obtain ⟨v1, v', rfl, hv1, hv', hv''⟩ := OMA.peel_275077 v (d + 1) hv (by omega)
      obtain ⟨fs, hfs, hprod⟩ := ih (by omega) u' v' (by omega) (by omega) (by
        rcases huv with h | h
        · left; have := (hu'' h).2; omega
        · right; have := (hv'' h).2; omega)
      refine ⟨OMA.phi_275077 u1 v1 :: fs, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [OMA.phi_deg_275077]
          rcases huv with h | h
          · have := (hu'' h).1; omega
          · have := (hv'' h).1; omega
        · exact hfs q hq
      · rw [List.prod_cons, hprod, OMA.phi_mul_275077]

theorem OMA.claimC_275077 (d : ℕ) : 1 ≤ d → ∀ u : ℂ[X], u.natDegree = d →
    ∃ factors : List (ℂ[X]), (∀ q ∈ factors, q.natDegree = 1) ∧ factors.prod = u := by
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro _ u hu
    by_cases hd : d = 0
    · subst hd
      exact ⟨[u], by simpa using hu, by simp⟩
    · obtain ⟨u1, u', rfl, -, -, hu''⟩ := OMA.peel_275077 u (d + 1) hu.le (by omega)
      obtain ⟨fs, hfs, hprod⟩ := ih (by omega) u' (by have := (hu'' hu).2; omega)
      refine ⟨u1 :: fs, ?_, by rw [List.prod_cons, hprod]⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (hu'' hu).1
      · exact hfs q hq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275077.main) := by
  intro h
  have h1 : OMA.S_mo_275077.IsRightAlgClosure (RingHom.id ℂ) := by
    refine ⟨inferInstance, ?_, ?_⟩
    · intro p hp
      exact OMA.claimC_275077 _ hp p rfl
    · intro α
      refine ⟨X - C α, X_sub_C_ne_zero α, ?_⟩
      unfold OMA.S_mo_275077.rightEval
      rw [← eval₂_eq_sum]
      simp
  have h2 : OMA.S_mo_275077.IsRightAlgClosure OMA.diag_275077 := by
    refine ⟨inferInstance, ?_, ?_⟩
    · intro p hp
      have := OMA.claim_275077 p.natDegree hp (p.map (RingHom.fst ℂ ℂ)) (p.map (RingHom.snd ℂ ℂ))
      rw [OMA.phi_eq_275077] at this
      have hd := OMA.phi_deg_275077 (p.map (RingHom.fst ℂ ℂ)) (p.map (RingHom.snd ℂ ℂ))
      rw [OMA.phi_eq_275077] at hd
      apply this natDegree_map_le natDegree_map_le
      rcases le_total (p.map (RingHom.fst ℂ ℂ)).natDegree (p.map (RingHom.snd ℂ ℂ)).natDegree with h | h
      · right; rw [hd, max_eq_right h]
      · left; rw [hd, max_eq_left h]
    · intro α
      refine ⟨(X - C α.1) * (X - C α.2), mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), ?_⟩
      unfold OMA.S_mo_275077.rightEval
      rw [← eval₂_eq_sum]
      simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
      ext <;> simp [OMA.diag_275077]
  obtain ⟨e, -⟩ := (h (K := ℂ)).2 ℂ (ℂ × ℂ) (RingHom.id ℂ) OMA.diag_275077 h1 h2
  set z := e.symm ((1 : ℂ), (0 : ℂ)) with hz
  have hzz : z * z = z := by
    rw [hz, ← map_mul]; congr 1; ext <;> simp
  have hz01 : z = 0 ∨ z = 1 := by
    have : z * (z - 1) = 0 := by rw [mul_sub, hzz, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; exact sub_eq_zero.mp h
  rcases hz01 with h0 | h0
  · have := congrArg e h0
    rw [hz, RingEquiv.apply_symm_apply, map_zero] at this
    have := congrArg Prod.fst this
    simp at this
  · have := congrArg e h0
    rw [hz, RingEquiv.apply_symm_apply, map_one] at this
    have := congrArg Prod.snd this
    simp at this
