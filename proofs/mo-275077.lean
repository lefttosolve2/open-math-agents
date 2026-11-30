import OMAStatements.S_mo_275077
import Mathlib

namespace P_mo_275077

open Polynomial
open OMA.S_mo_275077

private lemma complex_split_linear_aux :
    ∀ n : ℕ, 1 ≤ n → ∀ p : Polynomial ℂ, p.natDegree = n →
      ∃ l : List (Polynomial ℂ),
        l.length = n ∧ (∀ q ∈ l, q.natDegree = 1) ∧ l.prod = p := by
  intro n
  induction n with
  | zero =>
    intro h0
    omega
  | succ k ih =>
    intro _ p hp
    cases k with
    | zero =>
      refine ⟨[p], rfl, ?_, by simp⟩
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact hp
    | succ m =>
      have hdeg : p.degree ≠ 0 := by
        intro h0
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        omega
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
      have hdvd : Polynomial.X - Polynomial.C r ∣ p := Polynomial.dvd_iff_isRoot.mpr hr
      obtain ⟨q, hq⟩ := hdvd
      have hp0 : p ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hp
        omega
      have hlin : (Polynomial.X - Polynomial.C r : Polynomial ℂ) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero r
      have hq0 : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact hp0 hq
      have hqdeg : q.natDegree = m + 1 := by
        have h1 : p.natDegree = (Polynomial.X - Polynomial.C r).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul hlin hq0]
        rw [Polynomial.natDegree_X_sub_C] at h1
        omega
      obtain ⟨l, hlen, hl1, hlprod⟩ := ih (by omega) q hqdeg
      refine ⟨(Polynomial.X - Polynomial.C r) :: l, by simp [hlen], ?_, ?_⟩
      · intro f hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact Polynomial.natDegree_X_sub_C r
        · exact hl1 f hf
      · simp [hlprod, ← hq]

private lemma pad_linear (p : Polynomial ℂ) (d : ℕ) (hd : 1 ≤ d) (hle : p.natDegree ≤ d) :
    ∃ l : List (Polynomial ℂ),
      l.length = d ∧ (∀ q ∈ l, q.natDegree ≤ 1) ∧ l.prod = p := by
  by_cases h0 : p.natDegree = 0
  · refine ⟨Polynomial.C (p.coeff 0) :: List.replicate (d - 1) 1, ?_, ?_, ?_⟩
    · simp; omega
    · intro q hq
      simp only [List.mem_cons, List.mem_replicate] at hq
      rcases hq with rfl | ⟨_, rfl⟩
      · simp
      · simp
    · simp only [List.prod_cons, List.prod_replicate, one_pow, mul_one]
      exact (Polynomial.eq_C_of_natDegree_eq_zero h0).symm
  · have hpos : 1 ≤ p.natDegree := by omega
    obtain ⟨m, hmlen, hm1, hmprod⟩ := complex_split_linear_aux p.natDegree hpos p rfl
    refine ⟨m ++ List.replicate (d - p.natDegree) 1, ?_, ?_, ?_⟩
    · simp [hmlen]; omega
    · intro q hq
      simp only [List.mem_append, List.mem_replicate] at hq
      rcases hq with hq | ⟨_, rfl⟩
      · exact le_of_eq (hm1 q hq)
      · simp
    · simp [hmprod]

private noncomputable def linPair (q₁ q₂ : Polynomial ℂ) : Polynomial (ℂ × ℂ) :=
  Polynomial.C (q₁.coeff 1, q₂.coeff 1) * Polynomial.X + Polynomial.C (q₁.coeff 0, q₂.coeff 0)

private lemma eq_lin_of_natDegree_le_one (q : Polynomial ℂ) (hq : q.natDegree ≤ 1) :
    Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) = q := by
  ext n
  rcases n with _ | _ | k
  · simp
  · simp
  · have hgt : q.natDegree < k + 2 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma map_fst_linPair (q₁ q₂ : Polynomial ℂ) (h₁ : q₁.natDegree ≤ 1) :
    (linPair q₁ q₂).map (RingHom.fst ℂ ℂ) = q₁ := by
  unfold linPair
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    RingHom.coe_fst]
  exact eq_lin_of_natDegree_le_one q₁ h₁

private lemma map_snd_linPair (q₁ q₂ : Polynomial ℂ) (h₂ : q₂.natDegree ≤ 1) :
    (linPair q₁ q₂).map (RingHom.snd ℂ ℂ) = q₂ := by
  unfold linPair
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    RingHom.coe_snd]
  exact eq_lin_of_natDegree_le_one q₂ h₂

private lemma natDegree_linPair (q₁ q₂ : Polynomial ℂ)
    (h : q₁.natDegree = 1 ∨ q₂.natDegree = 1) :
    (linPair q₁ q₂).natDegree = 1 := by
  have hne : (q₁.coeff 1, q₂.coeff 1) ≠ (0 : ℂ × ℂ) := by
    intro heq
    have h1 : q₁.coeff 1 = 0 := congrArg Prod.fst heq
    have h2 : q₂.coeff 1 = 0 := congrArg Prod.snd heq
    rcases h with hd | hd
    · have hlc : q₁.leadingCoeff ≠ 0 := by
        intro hc
        have hq0 : q₁ = 0 := Polynomial.leadingCoeff_eq_zero.mp hc
        rw [hq0, Polynomial.natDegree_zero] at hd
        omega
      rw [Polynomial.leadingCoeff, hd] at hlc
      exact hlc h1
    · have hlc : q₂.leadingCoeff ≠ 0 := by
        intro hc
        have hq0 : q₂ = 0 := Polynomial.leadingCoeff_eq_zero.mp hc
        rw [hq0, Polynomial.natDegree_zero] at hd
        omega
      rw [Polynomial.leadingCoeff, hd] at hlc
      exact hlc h2
  have hle : (linPair q₁ q₂).natDegree ≤ 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro n hn
    unfold linPair
    rcases n with _ | _ | k
    · omega
    · omega
    · simp
  have hge : 1 ≤ (linPair q₁ q₂).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    unfold linPair
    simp [hne]
  omega

private lemma zipWith_map_fst (l₁ l₂ : List (Polynomial ℂ)) (hlen : l₁.length = l₂.length)
    (h₁ : ∀ q ∈ l₁, q.natDegree ≤ 1) :
    (List.zipWith linPair l₁ l₂).map (Polynomial.map (RingHom.fst ℂ ℂ)) = l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b s =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      congr 1
      · exact map_fst_linPair a b (h₁ a (by simp))
      · exact ih s (by simpa using hlen) (fun q hq => h₁ q (by simp [hq]))

private lemma zipWith_map_snd (l₁ l₂ : List (Polynomial ℂ)) (hlen : l₁.length = l₂.length)
    (h₂ : ∀ q ∈ l₂, q.natDegree ≤ 1) :
    (List.zipWith linPair l₁ l₂).map (Polynomial.map (RingHom.snd ℂ ℂ)) = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a t ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b s =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      congr 1
      · exact map_snd_linPair a b (h₂ b (by simp))
      · exact ih s (by simpa using hlen) (fun q hq => h₂ q (by simp [hq]))

private lemma mem_zipWith_natDegree (l₁ l₂ : List (Polynomial ℂ))
    (h : (∀ q ∈ l₁, q.natDegree = 1) ∨ (∀ q ∈ l₂, q.natDegree = 1)) :
    ∀ f ∈ List.zipWith linPair l₁ l₂, f.natDegree = 1 := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    cases l₂ with
    | nil => simp
    | cons b s =>
      intro f hf
      simp only [List.zipWith_cons_cons, List.mem_cons] at hf
      rcases hf with rfl | hf
      · apply natDegree_linPair
        rcases h with h1 | h2
        · exact Or.inl (h1 a (by simp))
        · exact Or.inr (h2 b (by simp))
      · apply ih s _ f hf
        rcases h with h1 | h2
        · exact Or.inl (fun q hq => h1 q (by simp [hq]))
        · exact Or.inr (fun q hq => h2 q (by simp [hq]))

private lemma poly_prod_ext (r p : Polynomial (ℂ × ℂ))
    (h1 : r.map (RingHom.fst ℂ ℂ) = p.map (RingHom.fst ℂ ℂ))
    (h2 : r.map (RingHom.snd ℂ ℂ) = p.map (RingHom.snd ℂ ℂ)) :
    r = p := by
  ext n
  · have := congrArg (fun f => f.coeff n) h1
    simpa [Polynomial.coeff_map] using this
  · have := congrArg (fun f => f.coeff n) h2
    simpa [Polynomial.coeff_map] using this

private lemma map_list_prod (φ : ℂ × ℂ →+* ℂ) (l : List (Polynomial (ℂ × ℂ))) :
    l.prod.map φ = (l.map (Polynomial.map φ)).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma isAlgClosedRing_complex : IsAlgClosedRing ℂ := by
  intro p hp
  obtain ⟨l, _, hl1, hlprod⟩ := complex_split_linear_aux p.natDegree hp p rfl
  exact ⟨l, hl1, hlprod⟩

private lemma isAlgClosedRing_complex_prod : IsAlgClosedRing (ℂ × ℂ) := by
  intro p hp
  set p₁ := p.map (RingHom.fst ℂ ℂ)
  set p₂ := p.map (RingHom.snd ℂ ℂ)
  have hmax : 1 ≤ p₁.natDegree ∨ 1 ≤ p₂.natDegree := by
    have hp0 : p ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hp
      omega
    have hlc : p.coeff p.natDegree ≠ (0 : ℂ × ℂ) := Polynomial.leadingCoeff_ne_zero.mpr hp0
    by_cases h1 : (p.coeff p.natDegree).1 ≠ 0
    · left
      have hge : p.natDegree ≤ p₁.natDegree := by
        apply Polynomial.le_natDegree_of_ne_zero
        simpa [p₁, Polynomial.coeff_map] using h1
      omega
    · right
      push Not at h1
      have h2 : (p.coeff p.natDegree).2 ≠ 0 := by
        intro h2
        exact hlc (Prod.ext h1 h2)
      have hge : p.natDegree ≤ p₂.natDegree := by
        apply Polynomial.le_natDegree_of_ne_zero
        simpa [p₂, Polynomial.coeff_map] using h2
      omega
  by_cases hcmp : p₂.natDegree ≤ p₁.natDegree
  · have h1pos : 1 ≤ p₁.natDegree := by omega
    obtain ⟨l₁, hl1len, hl1deg, hl1prod⟩ := complex_split_linear_aux p₁.natDegree h1pos p₁ rfl
    obtain ⟨l₂, hl2len, hl2deg, hl2prod⟩ := pad_linear p₂ p₁.natDegree h1pos hcmp
    refine ⟨List.zipWith linPair l₁ l₂, ?_, ?_⟩
    · exact mem_zipWith_natDegree l₁ l₂ (Or.inl hl1deg)
    · apply poly_prod_ext
      · rw [map_list_prod, zipWith_map_fst l₁ l₂ (by omega) (fun q hq => le_of_eq (hl1deg q hq)),
          hl1prod]
      · rw [map_list_prod, zipWith_map_snd l₁ l₂ (by omega) hl2deg, hl2prod]
  · have h2pos : 1 ≤ p₂.natDegree := by omega
    have hle12 : p₁.natDegree ≤ p₂.natDegree := by omega
    obtain ⟨l₂, hl2len, hl2deg, hl2prod⟩ := complex_split_linear_aux p₂.natDegree h2pos p₂ rfl
    obtain ⟨l₁, hl1len, hl1deg, hl1prod⟩ := pad_linear p₁ p₂.natDegree h2pos hle12
    refine ⟨List.zipWith linPair l₁ l₂, ?_, ?_⟩
    · exact mem_zipWith_natDegree l₁ l₂ (Or.inr hl2deg)
    · apply poly_prod_ext
      · rw [map_list_prod, zipWith_map_fst l₁ l₂ (by omega) hl1deg, hl1prod]
      · rw [map_list_prod, zipWith_map_snd l₁ l₂ (by omega) (fun q hq => le_of_eq (hl2deg q hq)),
          hl2prod]

private lemma isRightAlgClosure_id : IsRightAlgClosure (RingHom.id ℂ) := by
  refine ⟨inferInstance, isAlgClosedRing_complex, ?_⟩
  intro α
  refine ⟨Polynomial.X - Polynomial.C α, Polynomial.X_sub_C_ne_zero α, ?_⟩
  have heq : rightEval (RingHom.id ℂ) (Polynomial.X - Polynomial.C α) α =
      (Polynomial.X - Polynomial.C α).eval α := by
    unfold rightEval
    rw [Polynomial.eval_eq_sum]
    rfl
  rw [heq]
  simp

private def diagHom : ℂ →+* ℂ × ℂ :=
  RingHom.prod (RingHom.id ℂ) (RingHom.id ℂ)

private lemma rightEval_diag_fst (p : Polynomial ℂ) (x : ℂ × ℂ) :
    (rightEval diagHom p x).1 = p.eval x.1 := by
  unfold rightEval
  rw [Polynomial.sum, Polynomial.eval_eq_sum, Polynomial.sum]
  change (RingHom.fst ℂ ℂ) (∑ n ∈ p.support, diagHom (p.coeff n) * x ^ n) = _
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  simp [diagHom]

private lemma rightEval_diag_snd (p : Polynomial ℂ) (x : ℂ × ℂ) :
    (rightEval diagHom p x).2 = p.eval x.2 := by
  unfold rightEval
  rw [Polynomial.sum, Polynomial.eval_eq_sum, Polynomial.sum]
  change (RingHom.snd ℂ ℂ) (∑ n ∈ p.support, diagHom (p.coeff n) * x ^ n) = _
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  simp [diagHom]

private lemma isRightAlgClosure_diag : IsRightAlgClosure diagHom := by
  refine ⟨inferInstance, isAlgClosedRing_complex_prod, ?_⟩
  intro x
  refine ⟨(Polynomial.X - Polynomial.C x.1) * (Polynomial.X - Polynomial.C x.2),
    mul_ne_zero (Polynomial.X_sub_C_ne_zero x.1) (Polynomial.X_sub_C_ne_zero x.2), ?_⟩
  apply Prod.ext
  · rw [rightEval_diag_fst]
    simp
  · rw [rightEval_diag_snd]
    simp

private lemma not_ringEquiv_complex_prod : IsEmpty (ℂ ≃+* ℂ × ℂ) := by
  refine ⟨fun e => ?_⟩
  let x : ℂ := e.symm (1, 0)
  let y : ℂ := e.symm (0, 1)
  have hx : x ≠ 0 := by
    intro h0
    have h1 : e x = e 0 := congrArg e h0
    simp [x] at h1
  have hy : y ≠ 0 := by
    intro h0
    have h1 : e y = e 0 := congrArg e h0
    simp [y] at h1
  have hxy : x * y = 0 := by
    apply e.injective
    rw [map_mul, map_zero]
    simp [x, y]
  exact mul_ne_zero hx hy hxy

end P_mo_275077

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275077.main) := by
  intro hmain
  have huniq := (hmain (K := ℂ)).2 ℂ (ℂ × ℂ) (RingHom.id ℂ) P_mo_275077.diagHom
    P_mo_275077.isRightAlgClosure_id P_mo_275077.isRightAlgClosure_diag
  obtain ⟨e, _⟩ := huniq
  exact P_mo_275077.not_ringEquiv_complex_prod.false e
