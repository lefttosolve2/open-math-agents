import OMAStatements.S_mo_275077
import Mathlib

open Polynomial

namespace OMA.Sol275077

open OMA.S_mo_275077

/-- Every complex polynomial of positive degree is a degree one polynomial times a product of
degree one polynomials. -/
lemma exists_linear_factors (p : ℂ[X]) (hp : 1 ≤ p.natDegree) :
    ∃ q : ℂ[X], ∃ l : List ℂ[X], q.natDegree = 1 ∧ (∀ r ∈ l, r.natDegree = 1) ∧
      q * l.prod = p := by
  have hs : p.Splits := IsAlgClosed.splits p
  have hcard : p.natDegree = p.roots.card := hs.natDegree_eq_card_roots
  have hne : p.roots ≠ 0 := by
    intro h
    rw [h] at hcard
    simp at hcard
    omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, hs'⟩ := Multiset.exists_cons_of_mem hx
  have hlc : p.leadingCoeff ≠ 0 := by
    intro h
    rw [leadingCoeff_eq_zero] at h
    rw [h] at hp
    simp at hp
  have key := hs.eq_prod_roots
  rw [hs', Multiset.map_cons, Multiset.prod_cons] at key
  refine ⟨C p.leadingCoeff * (X - C x), (s.map (fun a => X - C a)).toList, ?_, ?_, ?_⟩
  · rw [natDegree_C_mul hlc, natDegree_X_sub_C]
  · intro r hr
    rw [Multiset.mem_toList, Multiset.mem_map] at hr
    obtain ⟨a, -, rfl⟩ := hr
    exact natDegree_X_sub_C a
  · rw [Multiset.prod_toList, mul_assoc]
    exact key.symm

lemma exists_linear_factors' (b : ℂ[X]) :
    ∃ q : ℂ[X], ∃ l : List ℂ[X], q.natDegree ≤ 1 ∧ (∀ r ∈ l, r.natDegree = 1) ∧
      q * l.prod = b := by
  by_cases h : 1 ≤ b.natDegree
  · obtain ⟨q, l, hq, hl, h⟩ := exists_linear_factors b h
    exact ⟨q, l, hq.le, hl, h⟩
  · exact ⟨b, [], by omega, by simp, by simp⟩

/-- The diagonal embedding of the complex numbers into the product ring. -/
def diag : ℂ →+* ℂ × ℂ := RingHom.prod (RingHom.id ℂ) (RingHom.id ℂ)

/-- Glue two complex polynomials along a pair of complementary idempotents. -/
noncomputable def J (e e' : ℂ × ℂ) (a b : ℂ[X]) : (ℂ × ℂ)[X] :=
  C e * a.map diag + C e' * b.map diag

lemma J_comm (e e' : ℂ × ℂ) (a b : ℂ[X]) : J e e' a b = J e' e b a := add_comm _ _

lemma J_mul {e e' : ℂ × ℂ} (he : e * e = e) (he' : e' * e' = e') (hee' : e * e' = 0)
    (a b a' b' : ℂ[X]) : J e e' a b * J e e' a' b' = J e e' (a * a') (b * b') := by
  have h1 : (C e : (ℂ × ℂ)[X]) * C e = C e := by rw [← C_mul, he]
  have h2 : (C e' : (ℂ × ℂ)[X]) * C e' = C e' := by rw [← C_mul, he']
  have h3 : (C e : (ℂ × ℂ)[X]) * C e' = 0 := by rw [← C_mul, hee', C_0]
  simp only [J, Polynomial.map_mul]
  linear_combination (a.map diag * a'.map diag) * h1 + (b.map diag * b'.map diag) * h2
    + (a.map diag * b'.map diag + b.map diag * a'.map diag) * h3

lemma J_one {e e' : ℂ × ℂ} (hsum : e + e' = 1) : J e e' 1 1 = 1 := by
  simp only [J, Polynomial.map_one, mul_one]
  rw [← C_add, hsum, C_1]

lemma natDegree_J_le (e e' : ℂ × ℂ) (a b : ℂ[X]) (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 1) :
    (J e e' a b).natDegree ≤ 1 := by
  unfold J
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ha)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hb)

lemma coeff_J (e e' : ℂ × ℂ) (a b : ℂ[X]) (n : ℕ) :
    (J e e' a b).coeff n = e * diag (a.coeff n) + e' * diag (b.coeff n) := by
  simp [J, coeff_C_mul, coeff_map]

lemma natDegree_J_eq {e e' : ℂ × ℂ} (he : e * e = e) (hee' : e * e' = 0)
    (hne : ∀ c : ℂ, c ≠ 0 → e * diag c ≠ 0) (a b : ℂ[X]) (ha : a.natDegree = 1)
    (hb : b.natDegree ≤ 1) : (J e e' a b).natDegree = 1 := by
  apply le_antisymm (natDegree_J_le e e' a b ha.le hb)
  apply le_natDegree_of_ne_zero
  rw [coeff_J]
  intro h
  have ha1 : a.coeff 1 ≠ 0 := by
    intro h0
    have h1 : a.leadingCoeff = 0 := by rw [leadingCoeff, ha]; exact h0
    rw [leadingCoeff_eq_zero] at h1
    rw [h1] at ha
    simp at ha
  apply hne _ ha1
  have h2 : e * (e * diag (a.coeff 1) + e' * diag (b.coeff 1)) = 0 := by rw [h, mul_zero]
  rw [mul_add, ← mul_assoc, ← mul_assoc, he, hee', zero_mul, add_zero] at h2
  exact h2

lemma prod_map_J_left {e e' : ℂ × ℂ} (he : e * e = e) (he' : e' * e' = e') (hee' : e * e' = 0)
    (hsum : e + e' = 1) (l : List ℂ[X]) :
    (l.map (fun a => J e e' a 1)).prod = J e e' l.prod 1 := by
  induction l with
  | nil => simp [J_one hsum]
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, J_mul he he' hee', List.prod_cons, mul_one]

lemma prod_map_J_right {e e' : ℂ × ℂ} (he : e * e = e) (he' : e' * e' = e') (hee' : e * e' = 0)
    (hsum : e + e' = 1) (l : List ℂ[X]) :
    (l.map (fun a => J e e' 1 a)).prod = J e e' 1 l.prod := by
  induction l with
  | nil => simp [J_one hsum]
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, J_mul he he' hee', List.prod_cons, mul_one]

lemma exists_factors_J {e e' : ℂ × ℂ} (he : e * e = e) (he' : e' * e' = e') (hee' : e * e' = 0)
    (hsum : e + e' = 1) (hne : ∀ c : ℂ, c ≠ 0 → e * diag c ≠ 0)
    (hne' : ∀ c : ℂ, c ≠ 0 → e' * diag c ≠ 0) (a b : ℂ[X]) (ha : 1 ≤ a.natDegree) :
    ∃ factors : List (ℂ × ℂ)[X],
      (∀ q ∈ factors, q.natDegree = 1) ∧ factors.prod = J e e' a b := by
  have he'e : e' * e = 0 := by rw [mul_comm]; exact hee'
  obtain ⟨q, l, hq, hl, rfl⟩ := exists_linear_factors a ha
  obtain ⟨q', l', hq', hl', rfl⟩ := exists_linear_factors' b
  refine ⟨J e e' q q' :: (l.map (fun r => J e e' r 1) ++ l'.map (fun r => J e e' 1 r)), ?_, ?_⟩
  · intro r hr
    rw [List.mem_cons, List.mem_append, List.mem_map, List.mem_map] at hr
    rcases hr with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact natDegree_J_eq he hee' hne q q' hq hq'
    · exact natDegree_J_eq he hee' hne r 1 (hl r hr) (by simp)
    · rw [J_comm]
      exact natDegree_J_eq he' he'e hne' r 1 (hl' r hr) (by simp)
  · rw [List.prod_cons, List.prod_append, prod_map_J_left he he' hee' hsum,
      prod_map_J_right he he' hee' hsum, J_mul he he' hee', J_mul he he' hee', mul_one, one_mul]

lemma eq_J (p : (ℂ × ℂ)[X]) :
    p = J (1, 0) (0, 1) (p.map (RingHom.fst ℂ ℂ)) (p.map (RingHom.snd ℂ ℂ)) := by
  refine Polynomial.ext fun n => ?_
  rw [coeff_J]
  refine Prod.ext ?_ ?_ <;> simp [diag, coeff_map]

lemma algClosed_complex : IsAlgClosedRing ℂ := by
  intro p hp
  obtain ⟨q, l, hq, hl, h⟩ := exists_linear_factors p hp
  refine ⟨q :: l, ?_, by rw [List.prod_cons, h]⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hq
  · exact hl r hr

lemma algClosed_prod : IsAlgClosedRing (ℂ × ℂ) := by
  intro p hp
  have hc : p.coeff p.natDegree ≠ 0 := by
    intro h
    have h1 : p.leadingCoeff = 0 := h
    rw [leadingCoeff_eq_zero] at h1
    rw [h1] at hp
    simp at hp
  have h12 : 1 ≤ (p.map (RingHom.fst ℂ ℂ)).natDegree ∨
      1 ≤ (p.map (RingHom.snd ℂ ℂ)).natDegree := by
    by_contra hcon
    obtain ⟨hcon1, hcon2⟩ := not_or.mp hcon
    apply hc
    refine Prod.ext ?_ ?_
    · have h1 := coeff_eq_zero_of_natDegree_lt
        (show (p.map (RingHom.fst ℂ ℂ)).natDegree < p.natDegree by omega)
      simpa [coeff_map] using h1
    · have h1 := coeff_eq_zero_of_natDegree_lt
        (show (p.map (RingHom.snd ℂ ℂ)).natDegree < p.natDegree by omega)
      simpa [coeff_map] using h1
  have i1 : ((1, 0) : ℂ × ℂ) * (1, 0) = (1, 0) := by simp
  have i2 : ((0, 1) : ℂ × ℂ) * (0, 1) = (0, 1) := by simp
  have i3 : ((1, 0) : ℂ × ℂ) * (0, 1) = 0 := by simp
  have i4 : ((0, 1) : ℂ × ℂ) * (1, 0) = 0 := by simp
  have i5 : ((1, 0) : ℂ × ℂ) + (0, 1) = 1 := by simp
  have i6 : ((0, 1) : ℂ × ℂ) + (1, 0) = 1 := by simp
  have n1 : ∀ c : ℂ, c ≠ 0 → ((1, 0) : ℂ × ℂ) * diag c ≠ 0 := by
    intro c hc h
    have h1 := congrArg Prod.fst h
    simp [diag] at h1
    exact hc h1
  have n2 : ∀ c : ℂ, c ≠ 0 → ((0, 1) : ℂ × ℂ) * diag c ≠ 0 := by
    intro c hc h
    have h1 := congrArg Prod.snd h
    simp [diag] at h1
    exact hc h1
  rcases h12 with h | h
  · obtain ⟨factors, hf, hprod⟩ := exists_factors_J i1 i2 i3 i5 n1 n2
      (p.map (RingHom.fst ℂ ℂ)) (p.map (RingHom.snd ℂ ℂ)) h
    exact ⟨factors, hf, hprod.trans (eq_J p).symm⟩
  · obtain ⟨factors, hf, hprod⟩ := exists_factors_J i2 i1 i4 i6 n2 n1
      (p.map (RingHom.snd ℂ ℂ)) (p.map (RingHom.fst ℂ ℂ)) h
    exact ⟨factors, hf, hprod.trans ((J_comm _ _ _ _).trans (eq_J p).symm)⟩

lemma rightEval_eq {K L : Type*} [Ring K] [Ring L] (f : K →+* L) (p : K[X]) (α : L) :
    rightEval f p α = p.eval₂ f α := by
  rw [eval₂_eq_sum]
  rfl

lemma rightAlg_id : IsRightAlgebraic (RingHom.id ℂ) := by
  intro α
  refine ⟨X - C α, X_sub_C_ne_zero α, ?_⟩
  rw [rightEval_eq]
  simp

lemma rightAlg_diag : IsRightAlgebraic diag := by
  intro α
  refine ⟨(X - C α.1) * (X - C α.2), mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), ?_⟩
  rw [rightEval_eq, eval₂_mul]
  simp only [eval₂_sub, eval₂_X, eval₂_C]
  refine Prod.ext ?_ ?_ <;> simp [diag]

lemma no_iso (e : ℂ ≃+* ℂ × ℂ) : False := by
  have h : e.symm (1, 0) * e.symm (0, 1) = 0 := by
    rw [← map_mul]
    simp
  rcases mul_eq_zero.mp h with h | h
  · have h1 := congrArg e h
    simp at h1
  · have h1 := congrArg e h
    simp at h1

end OMA.Sol275077

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275077.main) := by
  intro h
  obtain ⟨-, huniq⟩ := @h ℂ _
  obtain ⟨e, -⟩ := huniq ℂ (ℂ × ℂ) (RingHom.id ℂ) OMA.Sol275077.diag
    ⟨inferInstance, OMA.Sol275077.algClosed_complex, OMA.Sol275077.rightAlg_id⟩
    ⟨inferInstance, OMA.Sol275077.algClosed_prod, OMA.Sol275077.rightAlg_diag⟩
  exact OMA.Sol275077.no_iso e
