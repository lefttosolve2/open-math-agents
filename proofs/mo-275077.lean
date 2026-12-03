import OMAStatements.S_mo_275077
import Mathlib

namespace OMA.X_mo_275077

open OMA.S_mo_275077 Polynomial

noncomputable def pairPoly (p q : ℂ[X]) : (ℂ × ℂ)[X] :=
  ⟨⟨Finsupp.zipWith Prod.mk rfl p.toFinsupp.coeff q.toFinsupp.coeff⟩⟩

@[simp]
lemma coeff_pairPoly (p q : ℂ[X]) (i : ℕ) :
    (pairPoly p q).coeff i = (p.coeff i, q.coeff i) := by
  simp [pairPoly, Polynomial.coeff, Finsupp.zipWith_apply]

@[simp]
lemma map_fst_pairPoly (p q : ℂ[X]) :
    (pairPoly p q).map (RingHom.fst ℂ ℂ) = p := by
  ext i
  simp

@[simp]
lemma map_snd_pairPoly (p q : ℂ[X]) :
    (pairPoly p q).map (RingHom.snd ℂ ℂ) = q := by
  ext i
  simp

lemma pairPoly_eta (p : (ℂ × ℂ)[X]) :
    pairPoly (p.map (RingHom.fst ℂ ℂ)) (p.map (RingHom.snd ℂ ℂ)) = p := by
  apply Polynomial.ext
  intro i
  exact Prod.ext (by simp) (by simp)

lemma pairPoly_mul (p q p' q' : ℂ[X]) :
    pairPoly p q * pairPoly p' q' = pairPoly (p * p') (q * q') := by
  rw [← pairPoly_eta (pairPoly p q * pairPoly p' q')]
  simp

lemma pairPoly_degree (p q : ℂ[X]) :
    (pairPoly p q).natDegree = max p.natDegree q.natDegree := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hi),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hi)]
  · apply max_le
    · simpa only [map_fst_pairPoly] using
        (natDegree_map_le (f := RingHom.fst ℂ ℂ) (p := pairPoly p q))
    · simpa only [map_snd_pairPoly] using
        (natDegree_map_le (f := RingHom.snd ℂ ℂ) (p := pairPoly p q))

lemma peel (p : ℂ[X]) :
    ∃ f q : ℂ[X], f * q = p ∧ f.natDegree = min 1 p.natDegree ∧ q.natDegree = p.natDegree - 1 := by
  by_cases hp : p.natDegree = 0
  · exact ⟨1, p, by simp [hp]⟩
  have hd : p.degree ≠ 0 := fun he => hp (natDegree_eq_of_degree_eq_some he)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hd
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr ha
  have hq0 : q ≠ 0 := by
    rintro rfl
    apply hp
    rw [hq, mul_zero, natDegree_zero]
  have hdeg : p.natDegree = 1 + q.natDegree := by
    rw [hq, natDegree_mul (X_sub_C_ne_zero a) hq0, natDegree_X_sub_C]
  exact ⟨X - C a, q, hq.symm, by simp [hdeg], by omega⟩

lemma pair_peel (p : (ℂ × ℂ)[X]) :
    ∃ f q : (ℂ × ℂ)[X], f * q = p ∧
      f.natDegree = min 1 p.natDegree ∧ q.natDegree = p.natDegree - 1 := by
  let p₁ := p.map (RingHom.fst ℂ ℂ)
  let p₂ := p.map (RingHom.snd ℂ ℂ)
  obtain ⟨f₁, q₁, h₁, hf₁, hq₁⟩ := peel p₁
  obtain ⟨f₂, q₂, h₂, hf₂, hq₂⟩ := peel p₂
  have hd : p.natDegree = max p₁.natDegree p₂.natDegree :=
    (congrArg natDegree (pairPoly_eta p)).symm.trans (pairPoly_degree p₁ p₂)
  refine ⟨pairPoly f₁ f₂, pairPoly q₁ q₂, ?_, ?_, ?_⟩
  · rw [pairPoly_mul, h₁, h₂]
    exact pairPoly_eta p
  · rw [pairPoly_degree, hf₁, hf₂, hd]
    omega
  · rw [pairPoly_degree, hq₁, hq₂, hd]
    omega

lemma factors_of_peel {A : Type*} [Ring A]
    (h : ∀ p : A[X], ∃ f q : A[X], f * q = p ∧
      f.natDegree = min 1 p.natDegree ∧ q.natDegree = p.natDegree - 1) : IsAlgClosedRing A := by
  intro p
  induction hp : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    intro hpos
    by_cases hsmall : n = 1
    · exact ⟨[p], by simp [hp, hsmall], by simp⟩
    obtain ⟨f, q, he, hf, hq⟩ := h p
    have hq' : q.natDegree < n := by omega
    have hq0 : 1 ≤ q.natDegree := by omega
    obtain ⟨l, hl, he'⟩ := ih q.natDegree hq' q rfl hq0
    refine ⟨f :: l, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · omega
      · exact hl r hr
    · simpa [he'] using he

def diagonal : ℂ →+* ℂ × ℂ := (RingHom.id ℂ).prod (RingHom.id ℂ)

lemma closure_C : IsRightAlgClosure (RingHom.id ℂ) := by
  refine ⟨inferInstance, factors_of_peel peel, ?_⟩
  intro z
  refine ⟨X - C z, X_sub_C_ne_zero _, ?_⟩
  rw [rightEval, ← eval₂_eq_sum]
  simp

lemma closure_pair : IsRightAlgClosure diagonal := by
  refine ⟨inferInstance, factors_of_peel pair_peel, ?_⟩
  rintro ⟨z, w⟩
  refine ⟨(X - C z) * (X - C w), mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), ?_⟩
  rw [rightEval, ← eval₂_eq_sum, eval₂_mul]
  simp [diagonal, Prod.mul_def]

end OMA.X_mo_275077

open OMA.S_mo_275077 OMA.X_mo_275077

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275077.main) := by
  intro h
  obtain ⟨e, _⟩ := (h (K := ℂ)).2 (ℂ × ℂ) ℂ diagonal (RingHom.id ℂ) closure_pair closure_C
  have ha : ((1, 0) : ℂ × ℂ) ≠ 0 := by simp
  have hb : ((0, 1) : ℂ × ℂ) ≠ 0 := by simp
  have he : e (1, 0) * e (0, 1) = 0 := by rw [← map_mul]; simp
  exact (mul_ne_zero (fun h => ha (e.injective (h.trans (map_zero e).symm)))
    (fun h => hb (e.injective (h.trans (map_zero e).symm)))) he
