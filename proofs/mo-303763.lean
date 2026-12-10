import OMAStatements.S_mo_303763
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proof of mo-303763: Deciding Positivity of Real Cyclotomic Numbers via Sturm-Tarski Sequences
-/

open scoped Polynomial

namespace OMA.S_mo_303763

/-! ### Section 1: Basic properties of `signVariations` -/

private lemma signVariationsAux_zero {F : Type*} [LinearOrder F] [Zero F] (prev : F) (xs : List F) :
    signVariationsAux prev (0 :: xs) = signVariationsAux prev xs := by
  simp [signVariationsAux]

private lemma signVariationsAux_nonzero {F : Type*} [LinearOrder F] [Zero F]
    (prev x : F) (hx : x ≠ 0) (xs : List F) :
    signVariationsAux prev (x :: xs) =
      (if (prev < 0 ∧ 0 < x) ∨ (0 < prev ∧ x < 0) then 1 else 0) +
        signVariationsAux x xs := by
  simp [signVariationsAux, hx]

private lemma signVariations_cons_nonzero {F : Type*} [LinearOrder F] [Zero F]
    (x : F) (hx : x ≠ 0) (xs : List F) :
    signVariations (x :: xs) = signVariationsAux x xs := by
  simp [signVariations, hx]

private lemma opp_sign_iff_mul_neg {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x y : F) : ((x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0)) ↔ x * y < 0 := by
  constructor
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact mul_neg_of_neg_of_pos hx hy
    · exact mul_neg_of_pos_of_neg hx hy
  · intro h
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · left; refine ⟨hx, ?_⟩
      by_contra hy
      push Not at hy
      have : 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos hx.le hy
      linarith
    · simp at h
    · right; refine ⟨hx, ?_⟩
      by_contra hy
      push Not at hy
      have : 0 ≤ x * y := mul_nonneg hx.le hy
      linarith

private lemma signVariations_cons_cons_nonzero {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (xs : List F) :
    signVariations (x :: y :: xs) =
      (if x * y < 0 then 1 else 0) + signVariations (y :: xs) := by
  rw [signVariations_cons_nonzero x hx, signVariationsAux_nonzero x y hy,
    signVariations_cons_nonzero y hy]
  congr 1
  simp [opp_sign_iff_mul_neg]

private lemma signVariationsAux_map_mul {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (c : F) (hc : c ≠ 0) :
    ∀ (prev : F) (xs : List F),
      signVariationsAux (c * prev) (xs.map (c * ·)) = signVariationsAux prev xs
  | _, [] => rfl
  | prev, x :: xs => by
      simp only [List.map_cons]
      by_cases hx : x = 0
      · subst hx
        simp [signVariationsAux]
        exact signVariationsAux_map_mul c hc prev xs
      · have hcx : c * x ≠ 0 := mul_ne_zero hc hx
        rw [signVariationsAux_nonzero _ _ hcx, signVariationsAux_nonzero _ _ hx]
        have hmul : (c * prev) * (c * x) < 0 ↔ prev * x < 0 := by
          have hc2 : 0 < c * c := mul_self_pos.mpr hc
          have heq : (c * prev) * (c * x) = (c * c) * (prev * x) := by ring
          rw [heq]
          constructor
          · intro h
            by_contra hge
            push Not at hge
            have : 0 ≤ (c * c) * (prev * x) := mul_nonneg hc2.le hge
            linarith
          · intro h
            exact mul_neg_of_pos_of_neg hc2 h
        simp only [opp_sign_iff_mul_neg, hmul]
        congr 1
        exact signVariationsAux_map_mul c hc x xs

private lemma signVariations_map_mul {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (c : F) (hc : c ≠ 0) :
    ∀ (xs : List F), signVariations (xs.map (c * ·)) = signVariations xs
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons]
      by_cases hx : x = 0
      · subst hx
        simp [signVariations]
        exact signVariations_map_mul c hc xs
      · have hcx : c * x ≠ 0 := mul_ne_zero hc hx
        rw [signVariations_cons_nonzero _ hcx, signVariations_cons_nonzero _ hx]
        exact signVariationsAux_map_mul c hc x xs

private lemma signVariationsAux_triple_inv {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (a b c : F) (hac : a * c < 0) (xs : List F) :
    signVariationsAux a (b :: c :: xs) = 1 + signVariationsAux c xs := by
  have hc : c ≠ 0 := by intro h; simp [h] at hac
  by_cases hb : b = 0
  · subst hb
    rw [signVariationsAux_zero, signVariationsAux_nonzero a c hc]
    simp [opp_sign_iff_mul_neg, hac]
  · rw [signVariationsAux_nonzero a b hb, signVariationsAux_nonzero b c hc]
    simp only [opp_sign_iff_mul_neg]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have hcpos : 0 < c := ((opp_sign_iff_mul_neg a c).mpr hac).resolve_right (fun h => by linarith) |>.2
      rcases lt_trichotomy b 0 with hb' | rfl | hb'
      · have h1 : ¬ (a * b < 0) := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos ha.le hb'.le)
        have h2 : b * c < 0 := mul_neg_of_neg_of_pos hb' hcpos
        simp [h1, h2]
      · exact absurd rfl hb
      · have h1 : a * b < 0 := mul_neg_of_neg_of_pos ha hb'
        have h2 : ¬ (b * c < 0) := not_lt.mpr (mul_nonneg hb'.le hcpos.le)
        simp [h1, h2]
    · simp at hac
    · have hcneg : c < 0 := ((opp_sign_iff_mul_neg a c).mpr hac).resolve_left (fun h => by linarith) |>.2
      rcases lt_trichotomy b 0 with hb' | rfl | hb'
      · have h1 : a * b < 0 := mul_neg_of_pos_of_neg ha hb'
        have h2 : ¬ (b * c < 0) := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hb'.le hcneg.le)
        simp [h1, h2]
      · exact absurd rfl hb
      · have h1 : ¬ (a * b < 0) := not_lt.mpr (mul_nonneg ha.le hb'.le)
        have h2 : b * c < 0 := mul_neg_of_pos_of_neg hb' hcneg
        simp [h1, h2]

private lemma signVariations_triple_inv {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (a b c : F) (hac : a * c < 0) (xs : List F) :
    signVariations (a :: b :: c :: xs) = 1 + signVariations (c :: xs) := by
  have ha : a ≠ 0 := by intro h; simp [h] at hac
  have hc : c ≠ 0 := by intro h; simp [h] at hac
  rw [signVariations_cons_nonzero a ha, signVariations_cons_nonzero c hc]
  exact signVariationsAux_triple_inv a b c hac xs

private lemma signVariationsAux_map_ratCast :
    ∀ (prev : ℚ) (xs : List ℚ),
      signVariationsAux (prev : ℝ) (xs.map (fun q : ℚ => (q : ℝ))) =
        signVariationsAux prev xs
  | _, [] => rfl
  | prev, x :: xs => by
      simp only [List.map_cons]
      by_cases hx : x = 0
      · subst hx
        simp [signVariationsAux]
        exact signVariationsAux_map_ratCast prev xs
      · have hxr : (x : ℝ) ≠ 0 := by exact_mod_cast hx
        rw [signVariationsAux_nonzero _ _ hxr, signVariationsAux_nonzero _ _ hx]
        have h1 : ((prev : ℝ) < 0 ∧ 0 < (x : ℝ)) ∨ (0 < (prev : ℝ) ∧ (x : ℝ) < 0) ↔
            (prev < 0 ∧ 0 < x) ∨ (0 < prev ∧ x < 0) := by
          exact_mod_cast Iff.rfl
        simp only [h1]
        congr 1
        exact signVariationsAux_map_ratCast x xs

private lemma signVariations_map_ratCast :
    ∀ (xs : List ℚ),
      signVariations (xs.map (fun q : ℚ => (q : ℝ))) = signVariations xs
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons]
      by_cases hx : x = 0
      · subst hx
        simp [signVariations]
        exact signVariations_map_ratCast xs
      · have hxr : (x : ℝ) ≠ 0 := by exact_mod_cast hx
        rw [signVariations_cons_nonzero _ hxr, signVariations_cons_nonzero _ hx]
        exact signVariationsAux_map_ratCast x xs

/-! ### Section 2: Structural properties of `sturmAux` and `sturmSeq` -/

private lemma natDegree_neg_mod_lt {F : Type*} [Field F] (P Q : F[X])
    (hQ : Q ≠ 0) (hR : -(P % Q) ≠ 0) :
    (-(P % Q)).natDegree < Q.natDegree := by
  have hmod : P % Q ≠ 0 := by intro h; apply hR; simp [h]
  have hlt : (P % Q).degree < Q.degree := Polynomial.degree_mod_lt P hQ
  rw [Polynomial.natDegree_neg]
  rw [Polynomial.degree_eq_natDegree hmod, Polynomial.degree_eq_natDegree hQ] at hlt
  exact WithBot.coe_lt_coe.mp hlt

private lemma sturmAux_eq_of_ge {F : Type*} [Field F] [DecidableEq F] :
    ∀ (n : ℕ) (P Q : F[X]) (k : ℕ), Q.natDegree ≤ n → Q.natDegree + 2 ≤ k →
      sturmAux k P Q = sturmSeq P Q
  | 0, P, Q, k, hdeg, hk => by
      have hk1 : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases hk1 with ⟨k', rfl⟩
      unfold sturmSeq
      by_cases hQ : Q = 0
      · simp [sturmAux, hQ]
      · simp only [sturmAux, hQ, ↓reduceIte]
        have hR : -(P % Q) = 0 := by
          by_contra hne
          have := natDegree_neg_mod_lt P Q hQ hne
          omega
        have hk'1 : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
        rcases hk'1 with ⟨k'', rfl⟩
        simp [sturmAux, hR]
  | n + 1, P, Q, k, hdeg, hk => by
      have hk1 : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases hk1 with ⟨k', rfl⟩
      unfold sturmSeq
      by_cases hQ : Q = 0
      · simp [sturmAux, hQ]
      · simp only [sturmAux, hQ, ↓reduceIte]
        congr 1
        by_cases hR : -(P % Q) = 0
        · have hk'1 : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
          rcases hk'1 with ⟨k'', rfl⟩
          simp [sturmAux, hR]
        · have hlt := natDegree_neg_mod_lt P Q hQ hR
          have h1 := sturmAux_eq_of_ge n Q (-(P % Q)) k' (by omega) (by omega)
          have h2 := sturmAux_eq_of_ge n Q (-(P % Q)) (Q.natDegree + 1) (by omega) (by omega)
          exact h1.trans h2.symm

private lemma sturmSeq_zero {F : Type*} [Field F] [DecidableEq F] (P : F[X]) :
    sturmSeq P 0 = [P] := by
  simp [sturmSeq, sturmAux]

private lemma sturmSeq_unfold {F : Type*} [Field F] [DecidableEq F] (P Q : F[X]) (hQ : Q ≠ 0) :
    sturmSeq P Q = P :: sturmSeq Q (-(P % Q)) := by
  unfold sturmSeq
  simp only [sturmAux, hQ, ↓reduceIte]
  congr 1
  by_cases hR : -(P % Q) = 0
  · simp [hR]
  · have hlt := natDegree_neg_mod_lt P Q hQ hR
    exact sturmAux_eq_of_ge (-(P % Q)).natDegree Q (-(P % Q)) (Q.natDegree + 1) le_rfl (by omega)

private lemma sturmSeq_nonempty {F : Type*} [Field F] [DecidableEq F] (P Q : F[X]) :
    sturmSeq P Q ≠ [] := by
  by_cases hQ : Q = 0
  · subst hQ; rw [sturmSeq_zero]; exact List.cons_ne_nil _ _
  · rw [sturmSeq_unfold P Q hQ]; exact List.cons_ne_nil _ _

private lemma sturmSeq_map_ringHom {F K : Type*} [Field F] [DecidableEq F]
    [Field K] [DecidableEq K] (φ : F →+* K) :
    ∀ (n : ℕ) (P Q : F[X]), Q.natDegree ≤ n →
      (sturmSeq P Q).map (Polynomial.map φ) =
        sturmSeq (P.map φ) (Q.map φ)
  | n, P, Q, hdeg => by
      by_cases hQ : Q = 0
      · subst hQ
        simp [sturmSeq_zero]
      · have hQ' : Q.map φ ≠ 0 := by
          intro h
          apply hQ
          exact Polynomial.map_injective φ φ.injective (by simpa using h)
        rw [sturmSeq_unfold P Q hQ, sturmSeq_unfold (P.map φ) (Q.map φ) hQ']
        simp only [List.map_cons]
        congr 1
        have hrem : (-(P % Q)).map φ = -(P.map φ % Q.map φ) := by
          rw [Polynomial.map_neg, Polynomial.map_mod]
        rw [← hrem]
        by_cases hR : -(P % Q) = 0
        · simp [hR, sturmSeq_zero]
        · have hlt := natDegree_neg_mod_lt P Q hQ hR
          cases n with
          | zero => omega
          | succ m => exact sturmSeq_map_ringHom φ m Q (-(P % Q)) (by omega)

private lemma sturmTarskiIndex_rat_eq_real (P Q : ℚ[X]) (a b : ℚ) :
    sturmTarskiIndex (P.map (algebraMap ℚ ℝ)) (Q.map (algebraMap ℚ ℝ)) (a : ℝ) (b : ℝ) =
      sturmTarskiIndex P Q a b := by
  have hvar : ∀ x : ℚ,
      sturmVariations (P.map (algebraMap ℚ ℝ)) (Q.map (algebraMap ℚ ℝ)) (x : ℝ) =
        sturmVariations P Q x := by
    intro x
    unfold sturmVariations
    have hder : Polynomial.derivative (P.map (algebraMap ℚ ℝ)) * Q.map (algebraMap ℚ ℝ) =
        (Polynomial.derivative P * Q).map (algebraMap ℚ ℝ) := by
      rw [Polynomial.derivative_map, Polynomial.map_mul]
    rw [hder, ← sturmSeq_map_ringHom (algebraMap ℚ ℝ) (Polynomial.derivative P * Q).natDegree P
      (Polynomial.derivative P * Q) le_rfl]
    rw [List.map_map]
    have hfun : ((fun f : ℝ[X] => f.eval (x : ℝ)) ∘ Polynomial.map (algebraMap ℚ ℝ)) =
        (fun q : ℚ => (q : ℝ)) ∘ (fun f : ℚ[X] => f.eval x) := by
      funext f
      change Polynomial.eval ((algebraMap ℚ ℝ) x) (Polynomial.map (algebraMap ℚ ℝ) f) = (algebraMap ℚ ℝ) (f.eval x)
      rw [Polynomial.eval_map_apply]
    rw [hfun, ← List.map_map, signVariations_map_ratCast]
  unfold sturmTarskiIndex
  rw [hvar a, hvar b]

/-- Normalized Sturm properties for a list of polynomials `L : List ℝ[X]`. -/
private def IsNormalizedSturm : List ℝ[X] → Prop
  | [] => True
  | [_] => True
  | A :: B :: rest =>
      (∀ c : ℝ, A.eval c = 0 → B.eval c ≠ 0) ∧
      (∀ C rest', rest = C :: rest' → ∃ q : ℝ[X], A = q * B - C) ∧
      IsNormalizedSturm (B :: rest)

private lemma sturmSeq_props {F : Type*} [Field F] [DecidableEq F] :
    ∀ (n : ℕ) (P Q : F[X]), Q.natDegree ≤ n → P ≠ 0 →
      let S := sturmSeq P Q
      let g := S.getLast (sturmSeq_nonempty P Q)
      g ≠ 0 ∧
      (∀ f ∈ S, f ≠ 0) ∧
      (∀ f ∈ S, g ∣ f) ∧
      (∃ u v : F[X], u * P + v * Q = g) ∧
      (∀ i (hi : i + 2 < S.length), ∃ q : F[X], S[i] = q * S[i + 1] - S[i + 2])
  | n, P, Q, hdeg, hP => by
      by_cases hQ : Q = 0
      · subst hQ
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa [sturmSeq_zero] using hP
        · intro f hf; simp [sturmSeq_zero] at hf; subst hf; exact hP
        · intro f hf; simp [sturmSeq_zero] at hf; subst hf; exact dvd_refl _
        · refine ⟨1, 0, ?_⟩; simp [sturmSeq_zero]
        · intro i hi; simp [sturmSeq_zero] at hi
      · have hunf := sturmSeq_unfold P Q hQ
        have hne_tail : sturmSeq Q (-(P % Q)) ≠ [] := sturmSeq_nonempty Q (-(P % Q))
        have htail :
            let S' := sturmSeq Q (-(P % Q))
            let g := S'.getLast hne_tail
            g ≠ 0 ∧
            (∀ f ∈ S', f ≠ 0) ∧
            (∀ f ∈ S', g ∣ f) ∧
            (∃ u v : F[X], u * Q + v * (-(P % Q)) = g) ∧
            (∀ i (hi : i + 2 < S'.length), ∃ q : F[X], S'[i] = q * S'[i + 1] - S'[i + 2]) := by
          by_cases hR : -(P % Q) = 0
          · have hS'_eq : sturmSeq Q (-(P % Q)) = [Q] := by rw [hR, sturmSeq_zero]
            have hg_eq : (sturmSeq Q (-(P % Q))).getLast hne_tail = Q := by
              simp [hS'_eq]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [hg_eq]; exact hQ
            · intro f hf; rw [hS'_eq, List.mem_singleton] at hf; rw [hf]; exact hQ
            · intro f hf; rw [hS'_eq, List.mem_singleton] at hf; rw [hf, hg_eq]
            · refine ⟨1, 0, ?_⟩; rw [hg_eq]; ring
            · intro i hi; rw [hS'_eq] at hi; simp at hi
          · have hlt := natDegree_neg_mod_lt P Q hQ hR
            cases n with
            | zero => omega
            | succ m => exact sturmSeq_props m Q (-(P % Q)) (by omega) hQ
        rcases htail with ⟨hg_ne, hne_all, hdvd_all, ⟨u, v, huv⟩, hrel_tail⟩
        have hlast : (sturmSeq P Q).getLast (sturmSeq_nonempty P Q) =
            (sturmSeq Q (-(P % Q))).getLast hne_tail := by
          simp only [hunf, List.getLast_cons hne_tail]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hlast]; exact hg_ne
        · intro f hf
          rw [hunf, List.mem_cons] at hf
          rcases hf with hfp | hf
          · rw [hfp]; exact hP
          · exact hne_all f hf
        · intro f hf
          rw [hlast]
          rw [hunf, List.mem_cons] at hf
          rcases hf with hfp | hf
          · rw [hfp]
            have hQ_mem : Q ∈ sturmSeq Q (-(P % Q)) := by
              by_cases hR : -(P % Q) = 0
              · simp [hR, sturmSeq_zero]
              · rw [sturmSeq_unfold _ _ hR]; simp
            have hQ_dvd := hdvd_all Q hQ_mem
            have hR_dvd : (sturmSeq Q (-(P % Q))).getLast hne_tail ∣ P % Q := by
              by_cases hR : -(P % Q) = 0
              · have h0 : P % Q = 0 := neg_eq_zero.mp hR
                exact ⟨0, h0.trans (mul_zero _).symm⟩
              · have hR_mem : -(P % Q) ∈ sturmSeq Q (-(P % Q)) := by
                  rw [sturmSeq_unfold _ _ hR]
                  apply List.mem_cons_of_mem
                  by_cases hR2 : -(Q % -(P % Q)) = 0
                  · simp [hR2, sturmSeq_zero]
                  · rw [sturmSeq_unfold _ _ hR2]; simp
                exact dvd_neg.mp (hdvd_all _ hR_mem)
            have hdiv := EuclideanDomain.div_add_mod P Q
            have hd := dvd_add (dvd_mul_of_dvd_left hQ_dvd (P / Q)) hR_dvd
            rwa [hdiv] at hd
          · exact hdvd_all f hf
        · rw [hlast]
          refine ⟨-v, u + v * (P / Q), ?_⟩
          have hdiv := EuclideanDomain.div_add_mod P Q
          calc (-v) * P + (u + v * (P / Q)) * Q
              = u * Q + v * (Q * (P / Q) - P) := by ring
            _ = u * Q + v * (-(P % Q)) := by
                congr 2
                linear_combination hdiv
            _ = _ := huv
        · intro i hi
          cases i with
          | zero =>
            have hR_ne : -(P % Q) ≠ 0 := by
              intro hR
              simp only [hunf, hR, sturmSeq_zero, List.length_cons, List.length_nil] at hi
              omega
            refine ⟨P / Q, ?_⟩
            have hunf2 := sturmSeq_unfold Q (-(P % Q)) hR_ne
            have hdiv := EuclideanDomain.div_add_mod P Q
            simp only [hunf, hunf2, List.getElem_cons_zero, List.getElem_cons_succ]
            have h0 : (sturmSeq (-(P % Q)) (-(Q % -(P % Q))))[0]'(by
                have := List.length_pos_of_ne_nil (sturmSeq_nonempty (-(P % Q)) (-(Q % -(P % Q)))); omega) =
                -(P % Q) := by
              by_cases hR2 : -(Q % -(P % Q)) = 0
              · simp [hR2, sturmSeq_zero]
              · simp [sturmSeq_unfold _ _ hR2]
            rw [h0, sub_neg_eq_add, mul_comm (P / Q) Q, hdiv]
          | succ j =>
            simp only [hunf, List.getElem_cons_succ]
            have hj : j + 2 < (sturmSeq Q (-(P % Q))).length := by
              rw [hunf, List.length_cons] at hi; omega
            exact hrel_tail j hj

private lemma sturmSeq_coprime_adjacent {F : Type*} [Field F] [DecidableEq F] :
    ∀ (n : ℕ) (P Q : F[X]), Q.natDegree ≤ n → P ≠ 0 →
      ∀ i (hi : i + 1 < (sturmSeq P Q).length),
        ∃ u v : F[X], u * (sturmSeq P Q)[i] + v * (sturmSeq P Q)[i + 1] =
          (sturmSeq P Q).getLast (sturmSeq_nonempty P Q)
  | n, P, Q, hdeg, hP => by
      by_cases hQ : Q = 0
      · subst hQ; intro i hi; simp [sturmSeq_zero] at hi
      · intro i hi
        have hunf := sturmSeq_unfold P Q hQ
        have hne_tail := sturmSeq_nonempty Q (-(P % Q))
        have hlast : (sturmSeq P Q).getLast (sturmSeq_nonempty P Q) =
            (sturmSeq Q (-(P % Q))).getLast hne_tail := by
          simp only [hunf, List.getLast_cons hne_tail]
        cases i with
        | zero =>
          rcases (sturmSeq_props n P Q hdeg hP).2.2.2.1 with ⟨u, v, huv⟩
          refine ⟨u, v, ?_⟩
          simp only [hunf, List.getElem_cons_zero, List.getElem_cons_succ]
          have h0 : (sturmSeq Q (-(P % Q)))[0]'(by
              have := List.length_pos_of_ne_nil hne_tail; omega) = Q := by
            by_cases hR : -(P % Q) = 0
            · simp [hR, sturmSeq_zero]
            · simp [sturmSeq_unfold _ _ hR]
          rw [h0, List.getLast_cons hne_tail, ← hlast, huv]
        | succ j =>
          rw [hlast]
          simp only [hunf, List.getElem_cons_succ]
          by_cases hR : -(P % Q) = 0
          · rw [hunf, hR, sturmSeq_zero] at hi; simp at hi
          · have hlt := natDegree_neg_mod_lt P Q hQ hR
            cases n with
            | zero => omega
            | succ m =>
              have hj : j + 1 < (sturmSeq Q (-(P % Q))).length := by
                rw [hunf, List.length_cons] at hi; omega
              exact sturmSeq_coprime_adjacent m Q (-(P % Q)) (by omega) hQ j hj

/-! ### Section 3: Local constancy and jump analysis for normalized Sturm sequences -/

private lemma poly_same_sign_of_no_roots (f : ℝ[X]) (u v : ℝ) (huv : u ≤ v)
    (hno : ∀ t ∈ Set.Icc u v, f.eval t ≠ 0) :
    0 < f.eval u * f.eval v := by
  have hcont : ContinuousOn (fun t => f.eval t) (Set.Icc u v) :=
    fun t _ => (f.hasDerivAt t).continuousAt.continuousWithinAt
  by_contra h
  push Not at h
  have hu : f.eval u ≠ 0 := hno u ⟨le_rfl, huv⟩
  have hv : f.eval v ≠ 0 := hno v ⟨huv, le_rfl⟩
  have hlt : f.eval u * f.eval v < 0 := lt_of_le_of_ne h (mul_ne_zero hu hv)
  rcases (opp_sign_iff_mul_neg _ _).mpr hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (f.eval u) (f.eval v) := ⟨h1.le, h2.le⟩
    rcases intermediate_value_Icc huv hcont hmem with ⟨t, ht, hft⟩
    exact hno t ht hft
  · have hmem : (0 : ℝ) ∈ Set.Icc (f.eval v) (f.eval u) := ⟨h2.le, h1.le⟩
    rcases intermediate_value_Icc' huv hcont hmem with ⟨t, ht, hft⟩
    exact hno t ht hft

private lemma signVariationsAux_congr_same_sign :
    ∀ (l : List ℝ[X]) (p : ℝ[X]) (u v : ℝ),
      0 < p.eval u * p.eval v →
      (∀ f ∈ l, 0 < f.eval u * f.eval v) →
      signVariationsAux (p.eval u) (l.map (·.eval u)) =
        signVariationsAux (p.eval v) (l.map (·.eval v))
  | [], _, _, _, _, _ => rfl
  | f :: fs, p, u, v, hp, hall => by
      simp only [List.map_cons]
      have hf := hall f (List.mem_cons_self ..)
      have hfu : f.eval u ≠ 0 := by intro h; simp [h] at hf
      have hfv : f.eval v ≠ 0 := by intro h; simp [h] at hf
      rw [signVariationsAux_nonzero _ _ hfu, signVariationsAux_nonzero _ _ hfv]
      have hprod : p.eval u * f.eval u < 0 ↔ p.eval v * f.eval v < 0 := by
        have hpos : 0 < (p.eval u * p.eval v) * (f.eval u * f.eval v) := mul_pos hp hf
        have h1 : (p.eval u * f.eval u) * (p.eval v * f.eval v) =
            (p.eval u * p.eval v) * (f.eval u * f.eval v) := by ring
        rw [← h1] at hpos
        constructor <;> intro hlt
        · by_contra hge
          push Not at hge
          have : (p.eval u * f.eval u) * (p.eval v * f.eval v) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hlt.le hge
          linarith
        · by_contra hge
          push Not at hge
          have : (p.eval u * f.eval u) * (p.eval v * f.eval v) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hge hlt.le
          linarith
      simp only [opp_sign_iff_mul_neg, hprod]
      congr 1
      exact signVariationsAux_congr_same_sign fs f u v hf (fun g hg => hall g (List.mem_cons_of_mem _ hg))

private lemma signVariations_congr_same_sign :
    ∀ (l : List ℝ[X]) (u v : ℝ),
      (∀ f ∈ l, 0 < f.eval u * f.eval v) →
      signVariations (l.map (·.eval u)) = signVariations (l.map (·.eval v))
  | [], _, _, _ => rfl
  | f :: fs, u, v, hall => by
      simp only [List.map_cons]
      have hf := hall f (List.mem_cons_self ..)
      have hfu : f.eval u ≠ 0 := by intro h; simp [h] at hf
      have hfv : f.eval v ≠ 0 := by intro h; simp [h] at hf
      rw [signVariations_cons_nonzero _ hfu, signVariations_cons_nonzero _ hfv]
      exact signVariationsAux_congr_same_sign fs f u v hf (fun g hg => hall g (List.mem_cons_of_mem _ hg))

private lemma signVariations_const_on_no_roots (l : List ℝ[X]) (u v : ℝ) (huv : u ≤ v)
    (hno : ∀ f ∈ l, ∀ t ∈ Set.Icc u v, f.eval t ≠ 0) :
    signVariations (l.map (·.eval u)) = signVariations (l.map (·.eval v)) :=
  signVariations_congr_same_sign l u v (fun f hf => poly_same_sign_of_no_roots f u v huv (hno f hf))

private lemma tail_invariance_at_point :
    ∀ (n : ℕ) (L : List ℝ[X]) (c u v : ℝ),
      L.length ≤ n →
      u ≤ c → c ≤ v →
      IsNormalizedSturm L →
      (∀ f ∈ L, ∀ t ∈ Set.Icc u v, t ≠ c → f.eval t ≠ 0) →
      (∀ hL : L ≠ [], (L.head hL).eval c ≠ 0) →
      (∀ hL : L ≠ [], (L.getLast hL).eval c ≠ 0) →
      signVariations (L.map (·.eval u)) = signVariations (L.map (·.eval v))
  | _, [], _, _, _, _, _, _, _, _, _, _ => rfl
  | _, [A], _, _, _, _, _, _, _, _, _, _ => by simp [signVariations, signVariationsAux]
  | n + 1, A :: B :: rest, c, u, v, hlen, huc, hcv, hnorm, hno, hhead, hlast => by
      rcases hnorm with ⟨hcop, hrel, hnorm_tail⟩
      have hAc : A.eval c ≠ 0 := hhead (List.cons_ne_nil _ _)
      have hA_no : ∀ t ∈ Set.Icc u v, A.eval t ≠ 0 := by
        intro t ht
        by_cases htc : t = c
        · subst htc; exact hAc
        · exact hno A (List.mem_cons_self ..) t ht htc
      have hA_sign : 0 < A.eval u * A.eval v := poly_same_sign_of_no_roots A u v (huc.trans hcv) hA_no
      by_cases hBc : B.eval c = 0
      · cases rest with
        | nil =>
          exfalso
          have := hlast (List.cons_ne_nil _ _)
          simp at this
          exact this hBc
        | cons C rest' =>
          rcases hrel C rest' rfl with ⟨q, hq⟩
          have hAC_eq : A.eval c = -C.eval c := by
            have := congrArg (Polynomial.eval c) hq
            simp [hBc] at this
            exact this
          have hCc : C.eval c ≠ 0 := by
            intro hC0; apply hAc; rw [hAC_eq, hC0, neg_zero]
          have hC_no : ∀ t ∈ Set.Icc u v, C.eval t ≠ 0 := by
            intro t ht
            by_cases htc : t = c
            · subst htc; exact hCc
            · exact hno C (by simp) t ht htc
          have hAu_Ac : 0 < A.eval u * A.eval c :=
            poly_same_sign_of_no_roots A u c huc (fun t ht => hA_no t ⟨ht.1, ht.2.trans hcv⟩)
          have hCu_Cc : 0 < C.eval u * C.eval c :=
            poly_same_sign_of_no_roots C u c huc (fun t ht => hC_no t ⟨ht.1, ht.2.trans hcv⟩)
          have hAv_Ac : 0 < A.eval c * A.eval v :=
            poly_same_sign_of_no_roots A c v hcv (fun t ht => hA_no t ⟨huc.trans ht.1, ht.2⟩)
          have hCv_Cc : 0 < C.eval c * C.eval v :=
            poly_same_sign_of_no_roots C c v hcv (fun t ht => hC_no t ⟨huc.trans ht.1, ht.2⟩)
          have hACc_neg : A.eval c * C.eval c < 0 := by
            rw [hAC_eq]; nlinarith [sq_pos_of_ne_zero hCc]
          have hACu_neg : A.eval u * C.eval u < 0 := by
            have h1 : (A.eval u * C.eval u) * (A.eval c * C.eval c) =
                (A.eval u * A.eval c) * (C.eval u * C.eval c) := by ring
            have h2 : 0 < (A.eval u * A.eval c) * (C.eval u * C.eval c) := mul_pos hAu_Ac hCu_Cc
            rw [← h1] at h2
            nlinarith
          have hACv_neg : A.eval v * C.eval v < 0 := by
            have h1 : (A.eval v * C.eval v) * (A.eval c * C.eval c) =
                (A.eval c * A.eval v) * (C.eval c * C.eval v) := by ring
            have h2 : 0 < (A.eval c * A.eval v) * (C.eval c * C.eval v) := mul_pos hAv_Ac hCv_Cc
            rw [← h1] at h2
            nlinarith
          simp only [List.map_cons]
          rw [signVariations_triple_inv _ _ _ hACu_neg, signVariations_triple_inv _ _ _ hACv_neg]
          congr 1
          have hlen' : (C :: rest').length ≤ n := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hih := tail_invariance_at_point n (C :: rest') c u v hlen'
            huc hcv hnorm_tail.2.2
            (fun f hf => hno f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)))
            (fun _ => hCc)
            (fun _ => by simpa using hlast (List.cons_ne_nil _ _))
          simpa [List.map_cons] using hih
      · have hB_no : ∀ t ∈ Set.Icc u v, B.eval t ≠ 0 := by
          intro t ht
          by_cases htc : t = c
          · subst htc; exact hBc
          · exact hno B (by simp) t ht htc
        have hB_sign : 0 < B.eval u * B.eval v := poly_same_sign_of_no_roots B u v (huc.trans hcv) hB_no
        have hAu : A.eval u ≠ 0 := hA_no u ⟨le_rfl, huc.trans hcv⟩
        have hAv : A.eval v ≠ 0 := hA_no v ⟨huc.trans hcv, le_rfl⟩
        have hBu : B.eval u ≠ 0 := hB_no u ⟨le_rfl, huc.trans hcv⟩
        have hBv : B.eval v ≠ 0 := hB_no v ⟨huc.trans hcv, le_rfl⟩
        simp only [List.map_cons]
        rw [signVariations_cons_cons_nonzero _ _ hAu hBu,
          signVariations_cons_cons_nonzero _ _ hAv hBv]
        have hprod : A.eval u * B.eval u < 0 ↔ A.eval v * B.eval v < 0 := by
          have hpos : 0 < (A.eval u * A.eval v) * (B.eval u * B.eval v) := mul_pos hA_sign hB_sign
          have h1 : (A.eval u * B.eval u) * (A.eval v * B.eval v) =
              (A.eval u * A.eval v) * (B.eval u * B.eval v) := by ring
          rw [← h1] at hpos
          constructor <;> intro hlt <;> nlinarith
        simp only [hprod]
        congr 1
        have hlen' : (B :: rest).length ≤ n := by
          simp only [List.length_cons] at hlen ⊢; omega
        have hih := tail_invariance_at_point n (B :: rest) c u v hlen'
          huc hcv hnorm_tail
          (fun f hf => hno f (List.mem_cons_of_mem _ hf))
          (fun _ => hBc)
          (fun _ => by simpa using hlast (List.cons_ne_nil _ _))
        simpa [List.map_cons] using hih

/-- Purely algebraic proof of sign change at a simple root of a polynomial `f : ℝ[X]`. -/
private lemma simple_root_sign_change (f : ℝ[X]) (c u v : ℝ) (huc : u < c) (hcv : c < v)
    (hfc : f.eval c = 0) (hf'c : (Polynomial.derivative f).eval c ≠ 0)
    (hno : ∀ t ∈ Set.Icc u v, t ≠ c → f.eval t ≠ 0) :
    f.eval u * (Polynomial.derivative f).eval c < 0 ∧
    0 < f.eval v * (Polynomial.derivative f).eval c := by
  obtain ⟨U, hfU⟩ : Polynomial.X - Polynomial.C c ∣ f := Polynomial.dvd_iff_isRoot.mpr hfc
  have hder : (Polynomial.derivative f).eval c = U.eval c := by
    rw [hfU, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
    simp
  have hU_no : ∀ t ∈ Set.Icc u v, U.eval t ≠ 0 := by
    intro t ht hUt
    by_cases htc : t = c
    · subst htc; exact hf'c (by rwa [hder])
    · apply hno t ht htc
      rw [hfU, Polynomial.eval_mul, hUt, mul_zero]
  have hUu : 0 < U.eval u * U.eval c :=
    poly_same_sign_of_no_roots U u c huc.le (fun t ht => hU_no t ⟨ht.1, ht.2.trans hcv.le⟩)
  have hUv : 0 < U.eval c * U.eval v :=
    poly_same_sign_of_no_roots U c v hcv.le (fun t ht => hU_no t ⟨huc.le.trans ht.1, ht.2⟩)
  rw [hder, hfU]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  constructor
  · have : (u - c) * U.eval u * U.eval c = (u - c) * (U.eval u * U.eval c) := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr huc) hUu
  · have : (v - c) * U.eval v * U.eval c = (v - c) * (U.eval c * U.eval v) := by ring
    rw [this]
    exact mul_pos (sub_pos.mpr hcv) hUv

/-- Key algebraic relation at a root `c` of `P`. -/
private lemma sturm_head_algebra (P Q g P0' P1' : ℝ[X]) (c : ℝ)
    (hP : P ≠ 0) (hg : g ≠ 0)
    (hP_eq : g * P0' = P) (hPQ_eq : g * P1' = Polynomial.derivative P * Q)
    (hcop : ∃ u v : ℝ[X], u * P + v * (Polynomial.derivative P * Q) = g) :
    (P0'.eval c = 0 ↔ P.eval c = 0 ∧ Q.eval c ≠ 0) ∧
    (P0'.eval c = 0 →
      (Polynomial.derivative P0').eval c ≠ 0 ∧
      P1'.eval c ≠ 0 ∧
      ∃ m : ℕ, 1 ≤ m ∧ P1'.eval c = (m : ℝ) * (Polynomial.derivative P0').eval c * Q.eval c) := by
  have hP0_ne : P0' ≠ 0 := by intro h; apply hP; rw [← hP_eq, h, mul_zero]
  have hcop' : ∃ u v : ℝ[X], u * P0' + v * P1' = 1 := by
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨u, v, ?_⟩
    apply mul_left_cancel₀ hg
    calc g * (u * P0' + v * P1') = u * (g * P0') + v * (g * P1') := by ring
      _ = u * P + v * (Polynomial.derivative P * Q) := by rw [hP_eq, hPQ_eq]
      _ = g := huv
      _ = g * 1 := (mul_one g).symm
  have hno_common : P0'.eval c = 0 → P1'.eval c ≠ 0 := by
    intro h0 h1
    rcases hcop' with ⟨u, v, huv⟩
    have := congrArg (Polynomial.eval c) huv
    simp [h0, h1] at this
  obtain ⟨W, hPW, hndvdW⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP c
  set m := P.rootMultiplicity c
  have hWc : W.eval c ≠ 0 := fun h => hndvdW (Polynomial.dvd_iff_isRoot.mpr h)
  obtain ⟨H, hgH, hndvdH⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg c
  set k := g.rootMultiplicity c
  have hHc : H.eval c ≠ 0 := fun h => hndvdH (Polynomial.dvd_iff_isRoot.mpr h)
  have hkm : k ≤ m := by
    have hmul := Polynomial.rootMultiplicity_mul (show g * P0' ≠ 0 by rwa [hP_eq]) (x := c)
    rw [hP_eq] at hmul
    omega
  have hP0_mult : P0'.rootMultiplicity c = m - k := by
    have hmul := Polynomial.rootMultiplicity_mul (show g * P0' ≠ 0 by rwa [hP_eq]) (x := c)
    rw [hP_eq] at hmul
    omega
  have hderP : Polynomial.derivative P =
      (if m = 0 then 0 else (m : ℝ[X]) * (Polynomial.X - Polynomial.C c) ^ (m - 1) * W) +
      (Polynomial.X - Polynomial.C c) ^ m * Polynomial.derivative W := by
    rw [hPW, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one, Polynomial.C_eq_natCast]
    split_ifs with hm
    · rw [hm]; simp
    · ring
  have hiff : P0'.eval c = 0 ↔ P.eval c = 0 ∧ Q.eval c ≠ 0 := by
    constructor
    · intro h0
      have hPc : P.eval c = 0 := by rw [← hP_eq, Polynomial.eval_mul, h0, mul_zero]
      refine ⟨hPc, ?_⟩
      intro hQc
      have hm_pos : 1 ≤ m := by
        have := (Polynomial.rootMultiplicity_pos hP).mpr hPc
        omega
      have hdvd_PQ : (Polynomial.X - Polynomial.C c) ^ m ∣ Polynomial.derivative P * Q := by
        have hQ_dvd : Polynomial.X - Polynomial.C c ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQc
        rcases hQ_dvd with ⟨Q1, rfl⟩
        rw [hderP]
        have hm0 : m ≠ 0 := by omega
        simp only [hm0, ↓reduceIte]
        have hpow : (Polynomial.X - Polynomial.C c) ^ (m - 1) * (Polynomial.X - Polynomial.C c) =
            (Polynomial.X - Polynomial.C c) ^ m := by
          rw [← pow_succ, Nat.sub_add_cancel hm_pos]
        refine ⟨(m : ℝ[X]) * W * Q1 + Polynomial.derivative W * (Polynomial.X - Polynomial.C c) * Q1, ?_⟩
        calc ((m : ℝ[X]) * (Polynomial.X - Polynomial.C c) ^ (m - 1) * W +
                (Polynomial.X - Polynomial.C c) ^ m * Polynomial.derivative W) *
              ((Polynomial.X - Polynomial.C c) * Q1)
            = ((Polynomial.X - Polynomial.C c) ^ (m - 1) * (Polynomial.X - Polynomial.C c)) *
                ((m : ℝ[X]) * W * Q1) +
              (Polynomial.X - Polynomial.C c) ^ m *
                (Polynomial.derivative W * (Polynomial.X - Polynomial.C c) * Q1) := by ring
          _ = (Polynomial.X - Polynomial.C c) ^ m *
                ((m : ℝ[X]) * W * Q1 + Polynomial.derivative W * (Polynomial.X - Polynomial.C c) * Q1) := by
              rw [hpow]; ring
      have hdvd_P : (Polynomial.X - Polynomial.C c) ^ m ∣ P := by
        rw [hPW]; exact dvd_mul_right _ _
      rcases hcop with ⟨u, v, huv⟩
      have hdvd_g : (Polynomial.X - Polynomial.C c) ^ m ∣ g := by
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right hdvd_P u) (dvd_mul_of_dvd_right hdvd_PQ v)
      have hmk : m ≤ k := (Polynomial.le_rootMultiplicity_iff hg).mpr hdvd_g
      have hpos : 0 < P0'.rootMultiplicity c := (Polynomial.rootMultiplicity_pos hP0_ne).mpr h0
      omega
    · rintro ⟨hPc, hQc⟩
      have hm_pos : 1 ≤ m := by
        have := (Polynomial.rootMultiplicity_pos hP).mpr hPc
        omega
      by_contra hP0_ne0
      have hP0_m0 : P0'.rootMultiplicity c = 0 := by
        by_contra hne
        have hpos : 0 < P0'.rootMultiplicity c := Nat.pos_of_ne_zero hne
        exact hP0_ne0 ((Polynomial.rootMultiplicity_pos hP0_ne).mp hpos)
      have hkm_eq : k = m := by omega
      have hdvd_PQ : (Polynomial.X - Polynomial.C c) ^ m ∣ Polynomial.derivative P * Q := by
        rw [← hPQ_eq, hgH, hkm_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      rcases hdvd_PQ with ⟨T, hT⟩
      rw [hderP] at hT
      have hm0 : m ≠ 0 := by omega
      simp only [hm0, ↓reduceIte] at hT
      have hpow : (Polynomial.X - Polynomial.C c) ^ m =
          (Polynomial.X - Polynomial.C c) ^ (m - 1) * (Polynomial.X - Polynomial.C c) := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      have hT' : (Polynomial.X - Polynomial.C c) ^ (m - 1) *
          ((m : ℝ[X]) * W * Q + (Polynomial.X - Polynomial.C c) * Polynomial.derivative W * Q) =
          (Polynomial.X - Polynomial.C c) ^ (m - 1) * ((Polynomial.X - Polynomial.C c) * T) := by
        calc _ = ((m : ℝ[X]) * (Polynomial.X - Polynomial.C c) ^ (m - 1) * W +
                    (Polynomial.X - Polynomial.C c) ^ m * Polynomial.derivative W) * Q := by
                  rw [hpow]; ring
          _ = (Polynomial.X - Polynomial.C c) ^ m * T := hT
          _ = _ := by rw [hpow]; ring
      have hpow_ne : ((Polynomial.X - Polynomial.C c) ^ (m - 1) : ℝ[X]) ≠ 0 :=
        pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c)
      have hcancel := mul_left_cancel₀ hpow_ne hT'
      have heval := congrArg (Polynomial.eval c) hcancel
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_natCast] at heval
      have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      exact mul_ne_zero (mul_ne_zero hm_r hWc) hQc heval
  refine ⟨hiff, ?_⟩
  intro h0
  rcases hiff.mp h0 with ⟨hPc, hQc⟩
  have hm_pos : 1 ≤ m := by
    have := (Polynomial.rootMultiplicity_pos hP).mpr hPc
    omega
  have hP1c : P1'.eval c ≠ 0 := hno_common h0
  have hk_eq : k = m - 1 := by
    have hm0 : m ≠ 0 := by omega
    have hdvd_g_m1 : (Polynomial.X - Polynomial.C c) ^ (m - 1) ∣ g := by
      have hdvd_P : (Polynomial.X - Polynomial.C c) ^ (m - 1) ∣ P := by
        rw [hPW]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le m 1)) _
      have hdvd_PQ : (Polynomial.X - Polynomial.C c) ^ (m - 1) ∣ Polynomial.derivative P * Q := by
        rw [hderP]
        simp only [hm0, ↓reduceIte]
        have hpow : (Polynomial.X - Polynomial.C c) ^ m =
            (Polynomial.X - Polynomial.C c) ^ (m - 1) * (Polynomial.X - Polynomial.C c) := by
          rw [← pow_succ, Nat.sub_add_cancel hm_pos]
        refine ⟨(m : ℝ[X]) * W * Q + (Polynomial.X - Polynomial.C c) * Polynomial.derivative W * Q, ?_⟩
        rw [hpow]; ring
      rcases hcop with ⟨u, v, huv⟩
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_P u) (dvd_mul_of_dvd_right hdvd_PQ v)
    have hge : m - 1 ≤ k := (Polynomial.le_rootMultiplicity_iff hg).mpr hdvd_g_m1
    have hpos : 0 < P0'.rootMultiplicity c := (Polynomial.rootMultiplicity_pos hP0_ne).mpr h0
    omega
  obtain ⟨U, hP0U, hndvdU⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P0' hP0_ne c
  have hP0_m1 : P0'.rootMultiplicity c = 1 := by omega
  rw [hP0_m1, pow_one] at hP0U
  have hUc : U.eval c ≠ 0 := fun h => hndvdU (Polynomial.dvd_iff_isRoot.mpr h)
  have hderP0_c : (Polynomial.derivative P0').eval c = U.eval c := by
    rw [hP0U, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
    simp
  refine ⟨by rw [hderP0_c]; exact hUc, hP1c, m, hm_pos, ?_⟩
  have hW_eq : W = H * U := by
    have hpow : (Polynomial.X - Polynomial.C c) ^ m =
        (Polynomial.X - Polynomial.C c) ^ (m - 1) * (Polynomial.X - Polynomial.C c) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have h1 : (Polynomial.X - Polynomial.C c) ^ m * W =
        (Polynomial.X - Polynomial.C c) ^ m * (H * U) := by
      calc (Polynomial.X - Polynomial.C c) ^ m * W = P := hPW.symm
        _ = g * P0' := hP_eq.symm
        _ = ((Polynomial.X - Polynomial.C c) ^ (m - 1) * H) * ((Polynomial.X - Polynomial.C c) * U) := by
            rw [hgH, hk_eq, hP0U]
        _ = (Polynomial.X - Polynomial.C c) ^ m * (H * U) := by rw [hpow]; ring
    exact mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c)) h1
  have hcancel : H * P1' = (m : ℝ[X]) * W * Q + (Polynomial.X - Polynomial.C c) * Polynomial.derivative W * Q := by
    have hm0 : m ≠ 0 := by omega
    have hpow : (Polynomial.X - Polynomial.C c) ^ m =
        (Polynomial.X - Polynomial.C c) ^ (m - 1) * (Polynomial.X - Polynomial.C c) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have h1 : (Polynomial.X - Polynomial.C c) ^ (m - 1) * (H * P1') =
        (Polynomial.X - Polynomial.C c) ^ (m - 1) *
          ((m : ℝ[X]) * W * Q + (Polynomial.X - Polynomial.C c) * Polynomial.derivative W * Q) := by
      calc (Polynomial.X - Polynomial.C c) ^ (m - 1) * (H * P1')
          = ((Polynomial.X - Polynomial.C c) ^ (m - 1) * H) * P1' := by ring
        _ = g * P1' := by rw [← hk_eq, ← hgH]
        _ = Polynomial.derivative P * Q := hPQ_eq
        _ = ((m : ℝ[X]) * (Polynomial.X - Polynomial.C c) ^ (m - 1) * W +
              (Polynomial.X - Polynomial.C c) ^ m * Polynomial.derivative W) * Q := by
            rw [hderP]; simp [hm0]
        _ = _ := by rw [hpow]; ring
    exact mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c)) h1
  have heval := congrArg (Polynomial.eval c) hcancel
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_natCast, hW_eq] at heval
  rw [hderP0_c]
  apply mul_left_cancel₀ hHc
  linarith

/-! ### Section 4: Proof of Part 1 (General Sturm-Tarski Theorem over ℝ) -/

private lemma isNormalizedSturm_of_sturmSeq (P Q : ℝ[X]) (hP : P ≠ 0) :
    let S := sturmSeq P Q
    let g := S.getLast (sturmSeq_nonempty P Q)
    let S' := S.map (· / g)
    IsNormalizedSturm S' ∧
    (∀ f ∈ S', f ≠ 0) ∧
    (∀ hS' : S' ≠ [], (S'.getLast hS') = 1) := by
  intro S g S'
  have hprops := sturmSeq_props Q.natDegree P Q le_rfl hP
  rcases hprops with ⟨hg_ne, hne_all, hdvd_all, _, hrel⟩
  have hcop := sturmSeq_coprime_adjacent Q.natDegree P Q le_rfl hP
  have hdiv_mul : ∀ f ∈ S, g * (f / g) = f := fun f hf =>
    EuclideanDomain.mul_div_cancel' hg_ne (hdvd_all f hf)
  have hnorm_idx : ∀ k (hk : k ≤ S.length), IsNormalizedSturm (S'.drop (S.length - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hnil : S'.drop S.length = [] := List.drop_eq_nil_of_le (by simp [S'])
      simp only [Nat.sub_zero, hnil]; trivial
    | succ k ih =>
      intro hk
      set i := S.length - (k + 1)
      have hi : i < S'.length := by simp [S']; omega
      have hdrop : S'.drop i = S'[i] :: S'.drop (i + 1) := List.drop_eq_getElem_cons hi
      rw [hdrop]
      by_cases hi1 : i + 1 < S'.length
      · have hdrop1 : S'.drop (i + 1) = S'[i + 1] :: S'.drop (i + 2) := List.drop_eq_getElem_cons hi1
        rw [hdrop1]
        refine ⟨?_, ?_, ?_⟩
        · intro c hA hB
          have hiS : i + 1 < S.length := by simpa [S'] using hi1
          rcases hcop i hiS with ⟨u, v, huv⟩
          have hA_eq : g * S'[i] = S[i] := by
            simp only [S', List.getElem_map]
            exact hdiv_mul _ (List.getElem_mem _)
          have hB_eq : g * S'[i + 1] = S[i + 1] := by
            simp only [S', List.getElem_map]
            exact hdiv_mul _ (List.getElem_mem _)
          have h1 : u * S'[i] + v * S'[i + 1] = 1 := by
            apply mul_left_cancel₀ hg_ne
            calc g * (u * S'[i] + v * S'[i + 1]) = u * (g * S'[i]) + v * (g * S'[i + 1]) := by ring
              _ = u * S[i] + v * S[i + 1] := by rw [hA_eq, hB_eq]
              _ = g := huv
              _ = g * 1 := (mul_one g).symm
          have := congrArg (Polynomial.eval c) h1
          simp [hA, hB] at this
        · intro C rest' hrest
          have hi2 : i + 2 < S'.length := by
            by_contra hge
            have hnil : S'.drop (i + 2) = [] := List.drop_eq_nil_of_le (by omega)
            rw [hnil] at hrest
            cases hrest
          have hdrop2 : S'.drop (i + 2) = S'[i + 2] :: S'.drop (i + 3) := List.drop_eq_getElem_cons hi2
          rw [hdrop2] at hrest
          have hC_eq : C = S'[i + 2] := (List.cons.inj hrest).1.symm
          subst hC_eq
          have hi2S : i + 2 < S.length := by simpa [S'] using hi2
          rcases hrel i hi2S with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          apply mul_left_cancel₀ hg_ne
          have hA_eq : g * S'[i] = S[i] := by simp only [S', List.getElem_map]; exact hdiv_mul _ (List.getElem_mem _)
          have hB_eq : g * S'[i + 1] = S[i + 1] := by simp only [S', List.getElem_map]; exact hdiv_mul _ (List.getElem_mem _)
          have hC_eq' : g * S'[i + 2] = S[i + 2] := by simp only [S', List.getElem_map]; exact hdiv_mul _ (List.getElem_mem _)
          calc g * S'[i] = S[i] := hA_eq
            _ = q * S[i + 1] - S[i + 2] := hq
            _ = q * (g * S'[i + 1]) - g * S'[i + 2] := by rw [hB_eq, hC_eq']
            _ = g * (q * S'[i + 1] - S'[i + 2]) := by ring
        · rw [← hdrop1]
          have hidx : i + 1 = S.length - k := by omega
          rw [hidx]
          exact ih (by omega)
      · have hnil : S'.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil]; trivial
  refine ⟨by simpa using hnorm_idx S.length le_rfl, ?_, ?_⟩
  · intro f hf
    rcases List.mem_map.mp hf with ⟨f0, hf0, rfl⟩
    intro hzero
    have := hdiv_mul f0 hf0
    rw [hzero, mul_zero] at this
    exact hne_all f0 hf0 this.symm
  · intro hS'
    have hlast_map : S'.getLast hS' = (S.getLast (sturmSeq_nonempty P Q)) / g := by
      simp [S', List.getLast_map]
    rw [hlast_map]
    exact EuclideanDomain.div_self hg_ne

private lemma exists_sep_delta (a b : ℝ) (hab : a < b) :
    ∀ (l : List ℝ),
      l.Pairwise (· < ·) →
      (∀ c ∈ l, a < c ∧ c < b) →
      ∃ δ : ℝ, 0 < δ ∧
        (∀ c ∈ l, a < c - δ ∧ c + δ < b) ∧
        (∀ c₁ ∈ l, ∀ c₂ ∈ l, c₁ < c₂ → c₁ + δ < c₂ - δ)
  | [], _, _ => ⟨(b - a) / 4, by linarith, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | c :: cs, hpair, hmem => by
      have hpair_tail : cs.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
      have hc_lt : ∀ x ∈ cs, c < x := (List.pairwise_cons.mp hpair).1
      obtain ⟨δ₁, hδ₁, hmem₁, hsep₁⟩ := exists_sep_delta a b hab cs hpair_tail
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      have hc := hmem c (List.mem_cons_self ..)
      cases cs with
      | nil =>
        let δ := min ((c - a) / 2) ((b - c) / 2)
        refine ⟨δ, lt_min (by linarith) (by linarith), ?_, ?_⟩
        · intro x hx
          simp only [List.mem_singleton] at hx
          rw [hx]
          constructor
          · have : δ ≤ (c - a) / 2 := min_le_left _ _
            linarith
          · have : δ ≤ (b - c) / 2 := min_le_right _ _
            linarith
        · intro x₁ hx₁ x₂ hx₂ hlt
          simp only [List.mem_singleton] at hx₁ hx₂
          rw [hx₁, hx₂] at hlt; linarith
      | cons c2 cs' =>
        have hcc2 : c < c2 := hc_lt c2 (List.mem_cons_self ..)
        let δ := min δ₁ (min ((c - a) / 2) (min ((b - c) / 2) ((c2 - c) / 3)))
        have hδ_pos : 0 < δ :=
          lt_min hδ₁ (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
        have hδ_le1 : δ ≤ δ₁ := min_le_left _ _
        have hδ_lea : δ ≤ (c - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hδ_leb : δ ≤ (b - c) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hδ_lec : δ ≤ (c2 - c) / 3 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        refine ⟨δ, hδ_pos, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with hx0 | hx
          · rw [hx0]; constructor <;> linarith
          · have h1 := hmem₁ x hx
            constructor <;> linarith
        · intro x₁ hx₁ x₂ hx₂ hlt
          rcases List.mem_cons.mp hx₁ with hx1c | hx₁
          · rw [hx1c] at hlt ⊢
            rcases List.mem_cons.mp hx₂ with hx2c | hx₂
            · rw [hx2c] at hlt; linarith
            · rcases List.mem_cons.mp hx₂ with hx2c2 | hx₂'
              · rw [hx2c2]; linarith
              · have hc2_lt : c2 < x₂ := (List.pairwise_cons.mp hpair_tail).1 x₂ hx₂'
                linarith
          · rcases List.mem_cons.mp hx₂ with hx2c | hx₂
            · rw [hx2c] at hlt; have := hc_lt x₁ hx₁; linarith
            · have := hsep₁ x₁ hx₁ x₂ hx₂ hlt; linarith

private lemma telescope_with_delta (F : ℝ → ℤ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ (l : List ℝ) (a b : ℝ),
      a < b →
      l.Pairwise (· < ·) →
      (∀ c ∈ l, a < c - δ ∧ c + δ < b) →
      (∀ c₁ ∈ l, ∀ c₂ ∈ l, c₁ < c₂ → c₁ + δ < c₂ - δ) →
      (∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ c ∈ l, ¬ (u ≤ c ∧ c ≤ v)) → F u = F v) →
      F a - F b = (l.map fun c => F (c - δ) - F (c + δ)).sum
  | [], a, b, hab, _, _, _, hconst => by
      simp only [List.map_nil, List.sum_nil]
      have := hconst a b le_rfl hab.le le_rfl (fun c hc => by simp at hc)
      omega
  | c :: cs, a, b, hab, hpair, hmem, hsep, hconst => by
      simp only [List.map_cons, List.sum_cons]
      have hc := hmem c (List.mem_cons_self ..)
      have hpair_tail : cs.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
      have hc_lt : ∀ x ∈ cs, c < x := (List.pairwise_cons.mp hpair).1
      have hleft : F a = F (c - δ) := by
        apply hconst a (c - δ) le_rfl hc.1.le (by linarith)
        intro x hx
        rcases List.mem_cons.mp hx with hx0 | hx
        · rw [hx0]; intro h; linarith
        · intro h; have := hc_lt x hx; linarith
      have hih := telescope_with_delta F δ hδ cs (c + δ) b hc.2 hpair_tail
        (fun x hx => ⟨hsep c (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx) (hc_lt x hx),
          (hmem x (List.mem_cons_of_mem _ hx)).2⟩)
        (fun x₁ hx₁ x₂ hx₂ hlt =>
          hsep x₁ (List.mem_cons_of_mem _ hx₁) x₂ (List.mem_cons_of_mem _ hx₂) hlt)
        (fun u v hau huv hvb hno => by
          apply hconst u v (by linarith) huv hvb
          intro x hx
          rcases List.mem_cons.mp hx with hx0 | hx
          · rw [hx0]; intro ⟨h1, _⟩; linarith
          · exact hno x hx)
      linarith

private lemma mem_foldr_roots :
    ∀ (L : List ℝ[X]) (f : ℝ[X]) (t : ℝ),
      f ∈ L → f ≠ 0 → f.eval t = 0 →
      t ∈ L.foldr (fun p acc => p.roots.toFinset ∪ acc) ∅
  | [], _, _, hf, _, _ => by simp at hf
  | hd :: tl, f, t, hf, hne, hft => by
      simp only [List.foldr_cons, Finset.mem_union]
      rcases List.mem_cons.mp hf with rfl | htl
      · left
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hft
      · right
        exact mem_foldr_roots tl f t htl hne hft

private lemma part1_local_jump (P Q g P0' P1' : ℝ[X]) (rest' : List ℝ[X]) (c δ' : ℝ)
    (hP : P ≠ 0) (hg : g ≠ 0) (hδ' : 0 < δ')
    (hP_eq : g * P0' = P) (hPQ_eq : g * P1' = Polynomial.derivative P * Q)
    (hcop_PQ : ∃ u v : ℝ[X], u * P + v * (Polynomial.derivative P * Q) = g)
    (hnorm : IsNormalizedSturm (P0' :: P1' :: rest'))
    (hlast : (P0' :: P1' :: rest').getLast (List.cons_ne_nil _ _) = 1)
    (hno_c : ∀ f ∈ (P0' :: P1' :: rest'), ∀ t ∈ Set.Icc (c - δ') (c + δ'), t ≠ c → f.eval t ≠ 0) :
    (signVariations ((P0' :: P1' :: rest').map (·.eval (c - δ'))) : ℤ) -
      (signVariations ((P0' :: P1' :: rest').map (·.eval (c + δ'))) : ℤ) =
        (if P.eval c = 0 ∧ 0 < Q.eval c then (1 : ℤ) else 0) -
        (if P.eval c = 0 ∧ Q.eval c < 0 then (1 : ℤ) else 0) := by
  have halg := sturm_head_algebra P Q g P0' P1' c hP hg hP_eq hPQ_eq hcop_PQ
  by_cases hP0c : P0'.eval c = 0
  · rcases halg.1.mp hP0c with ⟨hPc, hQc⟩
    rcases halg.2 hP0c with ⟨hderP0c, hP1c, m, hm_pos, hP1_eq⟩
    have htail_eq :
        signVariations ((P1' :: rest').map (·.eval (c - δ'))) =
          signVariations ((P1' :: rest').map (·.eval (c + δ'))) := by
      apply tail_invariance_at_point (P1' :: rest').length (P1' :: rest') c (c - δ') (c + δ')
        le_rfl (by linarith) (by linarith) hnorm.2.2
      · intro f hf t ht htc
        exact hno_c f (List.mem_cons_of_mem _ hf) t ht htc
      · intro _; exact hP1c
      · intro hne
        have h1 : (P1' :: rest').getLast hne = (P0' :: P1' :: rest').getLast (List.cons_ne_nil _ _) := by
          simp
        rw [h1, hlast]; simp
    have hP0_sign := simple_root_sign_change P0' c (c - δ') (c + δ') (by linarith) (by linarith)
      hP0c hderP0c (fun t ht htc => hno_c P0' (List.mem_cons_self ..) t ht htc)
    have hP1_no : ∀ t ∈ Set.Icc (c - δ') (c + δ'), P1'.eval t ≠ 0 := by
      intro t ht
      by_cases htc : t = c
      · subst htc; exact hP1c
      · exact hno_c P1' (by simp) t ht htc
    have hP1_l : 0 < P1'.eval (c - δ') * P1'.eval c :=
      poly_same_sign_of_no_roots P1' (c - δ') c (by linarith)
        (fun t ht => hP1_no t ⟨ht.1, ht.2.trans (by linarith)⟩)
    have hP1_r : 0 < P1'.eval c * P1'.eval (c + δ') :=
      poly_same_sign_of_no_roots P1' c (c + δ') (by linarith)
        (fun t ht => hP1_no t ⟨(by linarith : c - δ' ≤ c).trans ht.1, ht.2⟩)
    have hP0u_ne : P0'.eval (c - δ') ≠ 0 :=
      hno_c P0' (List.mem_cons_self ..) (c - δ') ⟨le_rfl, by linarith⟩ (by linarith)
    have hP0v_ne : P0'.eval (c + δ') ≠ 0 :=
      hno_c P0' (List.mem_cons_self ..) (c + δ') ⟨by linarith, le_rfl⟩ (by linarith)
    have hP1u_ne : P1'.eval (c - δ') ≠ 0 := hP1_no (c - δ') ⟨le_rfl, by linarith⟩
    have hP1v_ne : P1'.eval (c + δ') ≠ 0 := hP1_no (c + δ') ⟨by linarith, le_rfl⟩
    have hFu : signVariations ((P0' :: P1' :: rest').map (·.eval (c - δ'))) =
        (if P0'.eval (c - δ') * P1'.eval (c - δ') < 0 then 1 else 0) +
          signVariations ((P1' :: rest').map (·.eval (c - δ'))) := by
      simp only [List.map_cons]
      exact signVariations_cons_cons_nonzero _ _ hP0u_ne hP1u_ne _
    have hFv : signVariations ((P0' :: P1' :: rest').map (·.eval (c + δ'))) =
        (if P0'.eval (c + δ') * P1'.eval (c + δ') < 0 then 1 else 0) +
          signVariations ((P1' :: rest').map (·.eval (c + δ'))) := by
      simp only [List.map_cons]
      exact signVariations_cons_cons_nonzero _ _ hP0v_ne hP1v_ne _
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd2 : 0 < ((Polynomial.derivative P0').eval c) ^ 2 := sq_pos_of_ne_zero hderP0c
    rcases lt_or_gt_of_ne hQc with hQneg | hQpos
    · have hsign_l : 0 < P0'.eval (c - δ') * P1'.eval (c - δ') := by
        have h1 : (P0'.eval (c - δ') * P1'.eval (c - δ')) *
            ((m : ℝ) * ((Polynomial.derivative P0').eval c) ^ 2 * Q.eval c) =
            (P0'.eval (c - δ') * (Polynomial.derivative P0').eval c) *
            (P1'.eval (c - δ') * P1'.eval c) := by rw [hP1_eq]; ring
        have h2 : (m : ℝ) * ((Polynomial.derivative P0').eval c) ^ 2 * Q.eval c < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hm_r hd2) hQneg
        have h3 : (P0'.eval (c - δ') * (Polynomial.derivative P0').eval c) *
            (P1'.eval (c - δ') * P1'.eval c) < 0 := mul_neg_of_neg_of_pos hP0_sign.1 hP1_l
        rw [← h1] at h3
        nlinarith
      have hsign_r : P0'.eval (c + δ') * P1'.eval (c + δ') < 0 := by
        have h1 : (P0'.eval (c + δ') * P1'.eval (c + δ')) *
            ((m : ℝ) * ((Polynomial.derivative P0').eval c) ^ 2 * Q.eval c) =
            (P0'.eval (c + δ') * (Polynomial.derivative P0').eval c) *
            (P1'.eval c * P1'.eval (c + δ')) := by rw [hP1_eq]; ring
        have h2 : (m : ℝ) * ((Polynomial.derivative P0').eval c) ^ 2 * Q.eval c < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hm_r hd2) hQneg
        have h3 : 0 < (P0'.eval (c + δ') * (Polynomial.derivative P0').eval c) *
            (P1'.eval c * P1'.eval (c + δ')) := mul_pos hP0_sign.2 hP1_r
        rw [← h1] at h3
        nlinarith
      rw [hFu, hFv, htail_eq]
      simp [not_lt.mpr hsign_l.le, hsign_r, hPc, hQneg, not_lt.mpr hQneg.le]
    · have hsign_l : P0'.eval (c - δ') * P1'.eval (c - δ') < 0 := by
        have h1 : (P0'.eval (c - δ') * P1'.eval (c - δ')) *
            ((m : ℝ) * ((Polynomial.derivative P0').eval c) ^ 2 * Q.eval c) =
            (P0'.eval (c - δ') * (Polynomial.derivative P0').eval c) *
            (P1'.eval (c - δ') * P1'.eval c) := by rw [hP1_eq]; ring
        have h2 : 0 < (m : ℝ) * ((Polynomial.derivative P0').eval c) ^ 2 * Q.eval c :=
          mul_pos (mul_pos hm_r hd2) hQpos
        have h3 : (P0'.eval (c - δ') * (Polynomial.derivative P0').eval c) *
            (P1'.eval (c - δ') * P1'.eval c) < 0 := mul_neg_of_neg_of_pos hP0_sign.1 hP1_l
        rw [← h1] at h3
        nlinarith
      have hsign_r : 0 < P0'.eval (c + δ') * P1'.eval (c + δ') := by
        have h1 : (P0'.eval (c + δ') * P1'.eval (c + δ')) *
            ((m : ℝ) * ((Polynomial.derivative P0').eval c) ^ 2 * Q.eval c) =
            (P0'.eval (c + δ') * (Polynomial.derivative P0').eval c) *
            (P1'.eval c * P1'.eval (c + δ')) := by rw [hP1_eq]; ring
        have h2 : 0 < (m : ℝ) * ((Polynomial.derivative P0').eval c) ^ 2 * Q.eval c :=
          mul_pos (mul_pos hm_r hd2) hQpos
        have h3 : 0 < (P0'.eval (c + δ') * (Polynomial.derivative P0').eval c) *
            (P1'.eval c * P1'.eval (c + δ')) := mul_pos hP0_sign.2 hP1_r
        rw [← h1] at h3
        nlinarith
      rw [hFu, hFv, htail_eq]
      simp [hsign_l, not_lt.mpr hsign_r.le, hPc, hQpos, not_lt.mpr hQpos.le]
  · have heq : signVariations ((P0' :: P1' :: rest').map (·.eval (c - δ'))) =
        signVariations ((P0' :: P1' :: rest').map (·.eval (c + δ'))) := by
      apply tail_invariance_at_point (P0' :: P1' :: rest').length (P0' :: P1' :: rest') c
        (c - δ') (c + δ') le_rfl (by linarith) (by linarith) hnorm hno_c
      · intro _; exact hP0c
      · intro _; rw [hlast]; simp
    have hnot : ¬ (P.eval c = 0 ∧ Q.eval c ≠ 0) := fun h => hP0c (halg.1.mpr h)
    have hnp : ¬ (P.eval c = 0 ∧ 0 < Q.eval c) := fun h => hnot ⟨h.1, ne_of_gt h.2⟩
    have hnn : ¬ (P.eval c = 0 ∧ Q.eval c < 0) := fun h => hnot ⟨h.1, ne_of_lt h.2⟩
    rw [heq]; simp [hnp, hnn]

private lemma part1_sturm_tarski (P Q : ℝ[X]) (a b : ℝ)
    (hP : P ≠ 0) (hab : a < b) (hPa : P.eval a ≠ 0) (hPb : P.eval b ≠ 0) :
    sturmTarskiIndex P Q a b =
      ((P.roots.toFinset.filter fun c => a < c ∧ c < b ∧ 0 < Q.eval c).card : ℤ) -
      ((P.roots.toFinset.filter fun c => a < c ∧ c < b ∧ Q.eval c < 0).card : ℤ) := by
  by_cases hPQ0 : Polynomial.derivative P * Q = 0
  · have hidx0 : sturmTarskiIndex P Q a b = 0 := by
      unfold sturmTarskiIndex sturmVariations
      rw [hPQ0, sturmSeq_zero]
      simp [signVariations, hPa, hPb, signVariationsAux]
    rw [hidx0]
    rcases mul_eq_zero.mp hPQ0 with hP' | hQ0
    · have hroots : P.roots = 0 := by
        have hdeg0 : P.natDegree = 0 := by
          by_contra hne
          have hlc := Polynomial.coeff_derivative P (P.natDegree - 1)
          rw [hP', Polynomial.coeff_zero, Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at hlc
          have hpos : ((P.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          have hlc0 : P.leadingCoeff = 0 := by
            have := hlc.symm
            rw [mul_comm] at this
            exact (mul_eq_zero.mp this).resolve_left hpos
          exact hP (Polynomial.leadingCoeff_eq_zero.mp hlc0)
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        simp
      simp [hroots]
    · subst hQ0
      simp
  · set S := sturmSeq P (Polynomial.derivative P * Q)
    have hS_ne : S ≠ [] := sturmSeq_nonempty P (Polynomial.derivative P * Q)
    set g := S.getLast hS_ne
    set S' := S.map (· / g)
    have hprops := sturmSeq_props (Polynomial.derivative P * Q).natDegree P
      (Polynomial.derivative P * Q) le_rfl hP
    rcases hprops with ⟨hg_ne, _, hdvd_all, hcop_PQ, _⟩
    have hnorm_all := isNormalizedSturm_of_sturmSeq P (Polynomial.derivative P * Q) hP
    rcases hnorm_all with ⟨hnorm0, hS'_ne_all, hS'_last0⟩
    have hS_unfold : S = P :: sturmSeq (Polynomial.derivative P * Q) (-(P % (Polynomial.derivative P * Q))) :=
      sturmSeq_unfold P (Polynomial.derivative P * Q) hPQ0
    obtain ⟨rest0, hrest0⟩ : ∃ rest0,
        sturmSeq (Polynomial.derivative P * Q) (-(P % (Polynomial.derivative P * Q))) =
          (Polynomial.derivative P * Q) :: rest0 := by
      by_cases hR : -(P % (Polynomial.derivative P * Q)) = 0
      · exact ⟨[], by simp [hR, sturmSeq_zero]⟩
      · exact ⟨_, sturmSeq_unfold _ _ hR⟩
    set P0' := P / g
    set P1' := (Polynomial.derivative P * Q) / g
    set rest' := rest0.map (· / g)
    have hS'_eq : S' = P0' :: P1' :: rest' := by
      simp [S', hS_unfold, hrest0, P0', P1', rest']
    have hnorm : IsNormalizedSturm (P0' :: P1' :: rest') := by
      rw [← hS'_eq]; exact hnorm0
    have hlast : (P0' :: P1' :: rest').getLast (List.cons_ne_nil _ _) = 1 := by
      have : S'.getLast (by rw [hS'_eq]; exact List.cons_ne_nil _ _) = 1 := hS'_last0 _
      simpa [hS'_eq] using this
    have hP_mem_S : P ∈ S := by rw [hS_unfold]; simp
    have hPQ_mem_S : Polynomial.derivative P * Q ∈ S := by rw [hS_unfold, hrest0]; simp
    have hP_eq : g * P0' = P := EuclideanDomain.mul_div_cancel' hg_ne (hdvd_all P hP_mem_S)
    have hPQ_eq : g * P1' = Polynomial.derivative P * Q :=
      EuclideanDomain.mul_div_cancel' hg_ne (hdvd_all _ hPQ_mem_S)
    have hga : g.eval a ≠ 0 := by
      intro h; apply hPa; rw [← hP_eq, Polynomial.eval_mul, h, zero_mul]
    have hgb : g.eval b ≠ 0 := by
      intro h; apply hPb; rw [← hP_eq, Polynomial.eval_mul, h, zero_mul]
    have hP0a : P0'.eval a ≠ 0 := by
      intro h; apply hPa; rw [← hP_eq, Polynomial.eval_mul, h, mul_zero]
    have hP0b : P0'.eval b ≠ 0 := by
      intro h; apply hPb; rw [← hP_eq, Polynomial.eval_mul, h, mul_zero]
    have hvar_eq : ∀ x : ℝ, g.eval x ≠ 0 →
        sturmVariations P Q x = signVariations ((P0' :: P1' :: rest').map (·.eval x)) := by
      intro x hgx
      unfold sturmVariations
      have hmap : S.map (·.eval x) = (S'.map (·.eval x)).map (g.eval x * ·) := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro f hf
        simp only [Function.comp_apply]
        have hf_eq := EuclideanDomain.mul_div_cancel' hg_ne (hdvd_all f hf)
        calc f.eval x = (g * (f / g)).eval x := by rw [hf_eq]
          _ = g.eval x * (f / g).eval x := Polynomial.eval_mul
      change signVariations (S.map (·.eval x)) = _
      rw [hmap, signVariations_map_mul (g.eval x) hgx, hS'_eq]
    let L := P0' :: P1' :: rest'
    let F : ℝ → ℤ := fun t => (signVariations (L.map (·.eval t)) : ℤ)
    have hidx_F : sturmTarskiIndex P Q a b = F a - F b := by
      unfold sturmTarskiIndex
      rw [hvar_eq a hga, hvar_eq b hgb]
    rw [hidx_F]
    let allRoots : Finset ℝ := L.foldr (fun f acc => f.roots.toFinset ∪ acc) ∅
    let critSet : Finset ℝ := allRoots.filter (fun c => a < c ∧ c < b)
    have hL_ne_all : ∀ f ∈ L, f ≠ 0 := fun f hf => hS'_ne_all f (by change f ∈ S'; rw [hS'_eq]; exact hf)
    have hmem_allRoots : ∀ f ∈ L, ∀ t : ℝ, f.eval t = 0 → t ∈ allRoots :=
      fun f hf t hft => mem_foldr_roots L f t hf (hL_ne_all f hf) hft
    let l : List ℝ := critSet.sort (· ≤ ·)
    have hl_nodup : l.Nodup := critSet.sort_nodup (· ≤ ·)
    have hl_sorted : l.Pairwise (· ≤ ·) := critSet.pairwise_sort (· ≤ ·)
    have hl_pair : l.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hle := List.pairwise_iff_getElem.mp hl_sorted i j hi hj hij
      have hne : l[i] ≠ l[j] := fun h => by
        have hinj := (List.nodup_iff_injective_getElem.mp hl_nodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
        simp only [Fin.mk.injEq] at hinj
        omega
      exact lt_of_le_of_ne hle hne
    have hl_mem : ∀ c, c ∈ l ↔ c ∈ critSet := fun c => critSet.mem_sort (· ≤ ·)
    have hl_in_ab : ∀ c ∈ l, a < c ∧ c < b := fun c hc => (Finset.mem_filter.mp ((hl_mem c).mp hc)).2
    obtain ⟨δ, hδpos, hδ_ab, hδ_sep⟩ := exists_sep_delta a b hab l hl_pair hl_in_ab
    let δ' := min (δ / 2) ((b - a) / 4)
    have hδ'pos : 0 < δ' := lt_min (half_pos hδpos) (by linarith)
    have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
    have hδ'_ab : δ' ≤ (b - a) / 4 := min_le_right _ _
    have hFa_shift : F a = F (a + δ') := by
      change (signVariations (L.map (·.eval a)) : ℤ) = (signVariations (L.map (·.eval (a + δ'))) : ℤ)
      congr 1
      apply tail_invariance_at_point L.length L a a (a + δ') le_rfl le_rfl (by linarith) hnorm
      · intro f hf t ht hta hft
        have htb : t < b := by linarith [ht.2]
        have hta' : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
        have ht_in_l : t ∈ l := (hl_mem t).mpr (Finset.mem_filter.mpr ⟨hmem_allRoots f hf t hft, hta', htb⟩)
        have := (hδ_ab t ht_in_l).1
        linarith [ht.2]
      · intro _; exact hP0a
      · intro _; rw [hlast]; simp
    have hFb_shift : F (b - δ') = F b := by
      change (signVariations (L.map (·.eval (b - δ'))) : ℤ) = (signVariations (L.map (·.eval b)) : ℤ)
      congr 1
      apply tail_invariance_at_point L.length L b (b - δ') b le_rfl (by linarith) le_rfl hnorm
      · intro f hf t ht htb hft
        have hta : a < t := by linarith [ht.1]
        have htb' : t < b := lt_of_le_of_ne ht.2 htb
        have ht_in_l : t ∈ l := (hl_mem t).mpr (Finset.mem_filter.mpr ⟨hmem_allRoots f hf t hft, hta, htb'⟩)
        have := (hδ_ab t ht_in_l).2
        linarith [ht.1]
      · intro _; exact hP0b
      · intro _; rw [hlast]; simp
    have htele := telescope_with_delta F δ' hδ'pos l (a + δ') (b - δ') (by linarith) hl_pair
      (fun c hc => by have h := hδ_ab c hc; constructor <;> linarith)
      (fun c₁ hc₁ c₂ hc₂ hlt => by have h := hδ_sep c₁ hc₁ c₂ hc₂ hlt; linarith)
      (fun u v hau huv hvb hno => by
        change (signVariations (L.map (·.eval u)) : ℤ) = (signVariations (L.map (·.eval v)) : ℤ)
        congr 1
        apply signVariations_const_on_no_roots L u v huv
        intro f hf t ht hft
        have hta : a < t := by linarith [ht.1]
        have htb : t < b := by linarith [ht.2]
        have ht_in_l : t ∈ l := (hl_mem t).mpr (Finset.mem_filter.mpr ⟨hmem_allRoots f hf t hft, hta, htb⟩)
        exact hno t ht_in_l ht)
    have hjump : ∀ c ∈ l,
        F (c - δ') - F (c + δ') =
          (if P.eval c = 0 ∧ 0 < Q.eval c then (1 : ℤ) else 0) -
          (if P.eval c = 0 ∧ Q.eval c < 0 then (1 : ℤ) else 0) := by
      intro c hc
      apply part1_local_jump P Q g P0' P1' rest' c δ' hP hg_ne hδ'pos hP_eq hPQ_eq hcop_PQ hnorm hlast
      intro f hf t ht htc hft
      have hcab := hδ_ab c hc
      have hta : a < t := by linarith [ht.1, hcab.1]
      have htb : t < b := by linarith [ht.2, hcab.2]
      have ht_in_l : t ∈ l := (hl_mem t).mpr (Finset.mem_filter.mpr ⟨hmem_allRoots f hf t hft, hta, htb⟩)
      rcases lt_or_gt_of_ne htc with hlt | hgt
      · have := hδ_sep t ht_in_l c hc hlt
        linarith [ht.1]
      · have := hδ_sep c hc t ht_in_l hgt
        linarith [ht.2]
    rw [hFa_shift, ← hFb_shift, htele]
    have hsum_eq : (l.map fun c => F (c - δ') - F (c + δ')).sum =
        (l.map fun c => (if P.eval c = 0 ∧ 0 < Q.eval c then (1 : ℤ) else 0) -
          (if P.eval c = 0 ∧ Q.eval c < 0 then (1 : ℤ) else 0)).sum := by
      congr 1
      exact List.map_congr_left hjump
    rw [hsum_eq]
    have hlist_to_finset : ∀ (f : ℝ → ℤ), (l.map f).sum = ∑ c ∈ critSet, f c := by
      intro f
      have htl : (critSet.toList.map f).sum = ∑ c ∈ critSet, f c := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [← htl]
      have hperm : l.Perm critSet.toList := by
        rw [List.perm_ext_iff_of_nodup hl_nodup (Finset.nodup_toList critSet)]
        intro x
        rw [hl_mem, Finset.mem_toList]
      exact (hperm.map f).sum_eq
    rw [hlist_to_finset, Finset.sum_sub_distrib]
    have hpos_card : (∑ c ∈ critSet, if P.eval c = 0 ∧ 0 < Q.eval c then (1 : ℤ) else 0) =
        ((P.roots.toFinset.filter fun c => a < c ∧ c < b ∧ 0 < Q.eval c).card : ℤ) := by
      rw [Finset.sum_boole]
      congr 1; congr 1
      ext c
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP, critSet]
      constructor
      · rintro ⟨⟨_, ha, hb⟩, hPc, hQpos⟩
        exact ⟨hPc, ha, hb, hQpos⟩
      · rintro ⟨hPc, ha, hb, hQpos⟩
        have hP0c : P0'.eval c = 0 :=
          (sturm_head_algebra P Q g P0' P1' c hP hg_ne hP_eq hPQ_eq hcop_PQ).1.mpr ⟨hPc, ne_of_gt hQpos⟩
        exact ⟨⟨hmem_allRoots P0' (List.mem_cons_self ..) c hP0c, ha, hb⟩, hPc, hQpos⟩
    have hneg_card : (∑ c ∈ critSet, if P.eval c = 0 ∧ Q.eval c < 0 then (1 : ℤ) else 0) =
        ((P.roots.toFinset.filter fun c => a < c ∧ c < b ∧ Q.eval c < 0).card : ℤ) := by
      rw [Finset.sum_boole]
      congr 1; congr 1
      ext c
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP, critSet]
      constructor
      · rintro ⟨⟨_, ha, hb⟩, hPc, hQneg⟩
        exact ⟨hPc, ha, hb, hQneg⟩
      · rintro ⟨hPc, ha, hb, hQneg⟩
        have hP0c : P0'.eval c = 0 :=
          (sturm_head_algebra P Q g P0' P1' c hP hg_ne hP_eq hPQ_eq hcop_PQ).1.mpr ⟨hPc, ne_of_lt hQneg⟩
        exact ⟨⟨hmem_allRoots P0' (List.mem_cons_self ..) c hP0c, ha, hb⟩, hPc, hQneg⟩
    rw [hpos_card, hneg_card]

/-! ### Section 5: Proof of Part 2 (Exact rational sign decision) -/

private lemma part2_rational_sign_decision (P Q : ℚ[X]) (a b : ℚ) (α : ℝ)
    (hP : P ≠ 0) (hiso : IsIsolatingInterval P a b α) :
    (0 < Polynomial.aeval α Q ↔ sturmTarskiIndex P Q a b = 1) ∧
    (Polynomial.aeval α Q < 0 ↔ sturmTarskiIndex P Q a b = -1) ∧
    (Polynomial.aeval α Q = 0 ↔ sturmTarskiIndex P Q a b = 0) := by
  rcases hiso with ⟨hab, hPa, hPb, haα, hαb, hPα, huniq⟩
  let PR : ℝ[X] := P.map (algebraMap ℚ ℝ)
  let QR : ℝ[X] := Q.map (algebraMap ℚ ℝ)
  have hPR : PR ≠ 0 := by
    intro h; apply hP
    exact Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective (by simpa [PR] using h)
  have hPRa : PR.eval (a : ℝ) ≠ 0 := by
    change (P.map (algebraMap ℚ ℝ)).eval (algebraMap ℚ ℝ a) ≠ 0
    rw [Polynomial.eval_map_apply]
    simpa using hPa
  have hPRb : PR.eval (b : ℝ) ≠ 0 := by
    change (P.map (algebraMap ℚ ℝ)).eval (algebraMap ℚ ℝ b) ≠ 0
    rw [Polynomial.eval_map_apply]
    simpa using hPb
  have hPR_eval : ∀ r : ℝ, PR.eval r = Polynomial.aeval r P := fun r => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hQR_eval : ∀ r : ℝ, QR.eval r = Polynomial.aeval r Q := fun r => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hPRα : PR.eval α = 0 := by rw [hPR_eval, hPα]
  have hQRα : QR.eval α = Polynomial.aeval α Q := hQR_eval α
  have hst := part1_sturm_tarski PR QR (a : ℝ) (b : ℝ) hPR (by exact_mod_cast hab) hPRa hPRb
  rw [sturmTarskiIndex_rat_eq_real] at hst
  have hSpos_sub : ∀ c, c ∈ (PR.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < (b : ℝ) ∧ 0 < QR.eval c) ↔
      c = α ∧ 0 < Polynomial.aeval α Q := by
    intro c
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hPR]
    constructor
    · rintro ⟨hc, hac, hcb, hQpos⟩
      have hca : c = α := huniq c hac hcb (by rwa [← hPR_eval])
      subst hca
      exact ⟨rfl, by rwa [← hQRα]⟩
    · rintro ⟨rfl, hQpos⟩
      exact ⟨hPRα, haα, hαb, by rwa [hQRα]⟩
  have hSneg_sub : ∀ c, c ∈ (PR.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < (b : ℝ) ∧ QR.eval c < 0) ↔
      c = α ∧ Polynomial.aeval α Q < 0 := by
    intro c
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hPR]
    constructor
    · rintro ⟨hc, hac, hcb, hQneg⟩
      have hca : c = α := huniq c hac hcb (by rwa [← hPR_eval])
      subst hca
      exact ⟨rfl, by rwa [← hQRα]⟩
    · rintro ⟨rfl, hQneg⟩
      exact ⟨hPRα, haα, hαb, by rwa [hQRα]⟩
  have hval :
      (0 < Polynomial.aeval α Q → sturmTarskiIndex P Q a b = 1) ∧
      (Polynomial.aeval α Q < 0 → sturmTarskiIndex P Q a b = -1) ∧
      (Polynomial.aeval α Q = 0 → sturmTarskiIndex P Q a b = 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro hpos
      have h1 : (PR.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < (b : ℝ) ∧ 0 < QR.eval c) = {α} := by
        ext c; simp [hSpos_sub, hpos]
      have h2 : (PR.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < (b : ℝ) ∧ QR.eval c < 0) = ∅ := by
        ext c; simp [hSneg_sub, not_lt.mpr hpos.le]
      rw [hst, h1, h2]; simp
    · intro hneg
      have h1 : (PR.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < (b : ℝ) ∧ 0 < QR.eval c) = ∅ := by
        ext c; simp [hSpos_sub, not_lt.mpr hneg.le]
      have h2 : (PR.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < (b : ℝ) ∧ QR.eval c < 0) = {α} := by
        ext c; simp [hSneg_sub, hneg]
      rw [hst, h1, h2]; simp
    · intro hzero
      have h1 : (PR.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < (b : ℝ) ∧ 0 < QR.eval c) = ∅ := by
        ext c; simp [hSpos_sub, hzero]
      have h2 : (PR.roots.toFinset.filter fun c => (a : ℝ) < c ∧ c < (b : ℝ) ∧ QR.eval c < 0) = ∅ := by
        ext c; simp [hSneg_sub, hzero]
      rw [hst, h1, h2]; simp
  refine ⟨⟨hval.1, fun h => ?_⟩, ⟨hval.2.1, fun h => ?_⟩, ⟨hval.2.2, fun h => ?_⟩⟩
  · rcases lt_trichotomy (Polynomial.aeval α Q) 0 with hlt | heq | hgt
    · have := hval.2.1 hlt; omega
    · have := hval.2.2 heq; omega
    · exact hgt
  · rcases lt_trichotomy (Polynomial.aeval α Q) 0 with hlt | heq | hgt
    · exact hlt
    · have := hval.2.2 heq; omega
    · have := hval.1 hgt; omega
  · rcases lt_trichotomy (Polynomial.aeval α Q) 0 with hlt | heq | hgt
    · have := hval.2.1 hlt; omega
    · exact heq
    · have := hval.1 hgt; omega

/-! ### Section 6: Proof of Part 3 (Chebyshev real cyclotomic reduction) -/

private lemma zeta_eq_exp_mul_I (n : ℕ) :
    zeta n = Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold zeta
  congr 1
  push_cast
  ring

private lemma zeta_pow_re (n k : ℕ) :
    ((zeta n) ^ k).re = Real.cos ((k : ℝ) * (2 * Real.pi / (n : ℝ))) := by
  rw [zeta_eq_exp_mul_I, ← Complex.exp_nat_mul]
  have harg : (k : ℂ) * (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((k : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  ring

private lemma part3_chebyshev_reduction (n : ℕ) (_hn : 1 ≤ n) :
    zeta n + (zeta n)⁻¹ = (psi n : ℂ) ∧
    ∀ f : ℚ[X],
      (Polynomial.aeval (zeta n) f).re = Polynomial.aeval (psi n) (realCyclotomicPoly f) ∧
      ((Polynomial.aeval (zeta n) f).im = 0 →
        Polynomial.aeval (zeta n) f = (Polynomial.aeval (psi n) (realCyclotomicPoly f) : ℂ)) := by
  constructor
  · rw [zeta_eq_exp_mul_I, ← Complex.exp_neg]
    rw [Complex.exp_mul_I, show -(((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((-(2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    unfold psi
    push_cast
    ring
  · intro f
    have hre : (Polynomial.aeval (zeta n) f).re = Polynomial.aeval (psi n) (realCyclotomicPoly f) := by
      unfold realCyclotomicPoly
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
        map_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_comp, Polynomial.aeval_X]
      have hrat : ((algebraMap ℚ ℂ) (f.coeff k) * (zeta n) ^ k).re =
          (f.coeff k : ℝ) * ((zeta n) ^ k).re := by
        have : (algebraMap ℚ ℂ) (f.coeff k) = ((f.coeff k : ℝ) : ℂ) := by simp
        rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hrat, zeta_pow_re]
      have harg : (algebraMap ℚ ℝ) (1 / 2 : ℚ) * psi n = Real.cos (2 * Real.pi / (n : ℝ)) := by
        unfold psi
        norm_num
        ring
      rw [harg]
      have hcheb : Polynomial.aeval (Real.cos (2 * Real.pi / (n : ℝ))) (Polynomial.Chebyshev.T ℚ (k : ℤ)) =
          Real.cos ((k : ℝ) * (2 * Real.pi / (n : ℝ))) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.Chebyshev.map_T]
        simp [Polynomial.Chebyshev.T_real_cos]
      rw [hcheb]
      simp
    refine ⟨hre, fun him => ?_⟩
    apply Complex.ext
    · simp [hre]
    · simp [him]

/-! ### Section 7: Proof of Part 4 (Algebraic isolation and decision for all ℚ[zeta n]) -/

private lemma psi_isIntegral (n : ℕ) (hn : 1 ≤ n) : IsIntegral ℚ (psi n) := by
  let P : ℚ[X] := (Polynomial.Chebyshev.T ℚ (n : ℤ)).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) - 1
  have hP_eval : Polynomial.aeval (psi n) P = 0 := by
    simp only [P, map_sub, map_one, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    have harg : (algebraMap ℚ ℝ) (1 / 2 : ℚ) * psi n = Real.cos (2 * Real.pi / (n : ℝ)) := by
      unfold psi; norm_num; ring
    rw [harg, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.Chebyshev.map_T]
    have hcos := Polynomial.Chebyshev.T_real_cos (2 * Real.pi / (n : ℝ)) (n : ℤ)
    simp only [Int.cast_natCast] at hcos
    rw [hcos]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hn0, Real.cos_two_pi, sub_self]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.aeval (2 * Real.cosh 1 : ℝ)) h0
    simp only [P, map_sub, map_one, map_zero, Polynomial.aeval_comp, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X] at hev
    have harg : (algebraMap ℚ ℝ) (1 / 2 : ℚ) * (2 * Real.cosh 1) = Real.cosh 1 := by
      norm_num; ring
    rw [harg, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.Chebyshev.map_T] at hev
    have hcosh := Polynomial.Chebyshev.T_real_cosh (1 : ℝ) (n : ℤ)
    simp only [Int.cast_natCast, mul_one] at hcosh
    rw [hcosh] at hev
    have hgt : 1 < Real.cosh (n : ℝ) := by
      rw [Real.cosh_eq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp : 1 < Real.exp (n : ℝ) := Real.one_lt_exp_iff.mpr hn_pos
      have hexp_pos : 0 < Real.exp (n : ℝ) := Real.exp_pos _
      rw [Real.exp_neg]
      have hsq : 0 < (Real.exp (n : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hmul : 2 * Real.exp (n : ℝ) < (Real.exp (n : ℝ) + (Real.exp (n : ℝ))⁻¹) * Real.exp (n : ℝ) := by
        rw [add_mul, inv_mul_cancel₀ (ne_of_gt hexp_pos)]
        nlinarith
      have hsum : 2 < Real.exp (n : ℝ) + (Real.exp (n : ℝ))⁻¹ := by nlinarith
      linarith
    linarith
  exact ⟨P * Polynomial.C P.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hP_ne,
    by rw [Polynomial.eval₂_mul, ← Polynomial.aeval_def, hP_eval, zero_mul]⟩

private lemma exists_isolating_interval (P : ℚ[X]) (α : ℝ) (hP : P ≠ 0)
    (hPα : Polynomial.aeval α P = 0) :
    ∃ a b : ℚ, IsIsolatingInterval P a b α := by
  let PR : ℝ[X] := P.map (algebraMap ℚ ℝ)
  have hPR : PR ≠ 0 := by
    intro h; apply hP
    exact Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective (by simpa [PR] using h)
  have hPR_eval : ∀ r : ℝ, PR.eval r = Polynomial.aeval r P := fun r => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  let R : Finset ℝ := PR.roots.toFinset.erase α
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ R, δ ≤ |r - α| := by
    by_cases hR : R.Nonempty
    · refine ⟨(R.image fun r => |r - α|).min' (hR.image _), ?_, ?_⟩
      · rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hr))
      · intro r hr
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)
    · refine ⟨1, zero_lt_one, fun r hr => absurd ⟨r, hr⟩ hR⟩
  rcases hδ_ex with ⟨δ, hδpos, hδ_le⟩
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show α - δ < α by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show α < α + δ by linarith)
  refine ⟨a, b, ?_, ?_, ?_, ha2, hb1, hPα, ?_⟩
  · exact_mod_cast (ha2.trans hb1)
  · intro hPa
    have hPRa : PR.eval (a : ℝ) = 0 := by
      change (P.map (algebraMap ℚ ℝ)).eval (algebraMap ℚ ℝ a) = 0
      rw [Polynomial.eval_map_apply]; simp [hPa]
    have ha_mem : (a : ℝ) ∈ R := Finset.mem_erase.mpr
      ⟨ne_of_lt ha2, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPR).mpr hPRa)⟩
    have := hδ_le (a : ℝ) ha_mem
    rw [abs_of_neg (sub_neg.mpr ha2)] at this
    linarith
  · intro hPb
    have hPRb : PR.eval (b : ℝ) = 0 := by
      change (P.map (algebraMap ℚ ℝ)).eval (algebraMap ℚ ℝ b) = 0
      rw [Polynomial.eval_map_apply]; simp [hPb]
    have hb_mem : (b : ℝ) ∈ R := Finset.mem_erase.mpr
      ⟨ne_of_gt hb1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPR).mpr hPRb)⟩
    have := hδ_le (b : ℝ) hb_mem
    rw [abs_of_pos (sub_pos.mpr hb1)] at this
    linarith
  · intro r har hrb hPr
    by_contra hrα
    have hPRr : PR.eval r = 0 := by rw [hPR_eval, hPr]
    have hr_mem : r ∈ R := Finset.mem_erase.mpr
      ⟨hrα, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPR).mpr hPRr)⟩
    have := hδ_le r hr_mem
    have h1 : |r - α| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

private lemma part4_cyclotomic_decision (n : ℕ) (hn : 1 ≤ n) :
    minpoly ℚ (psi n) ≠ 0 ∧
    (∃ a b : ℚ, IsIsolatingInterval (minpoly ℚ (psi n)) a b (psi n)) ∧
    ∀ (a b : ℚ), IsIsolatingInterval (minpoly ℚ (psi n)) a b (psi n) →
      ∀ f : ℚ[X], (Polynomial.aeval (zeta n) f).im = 0 →
        (0 < (Polynomial.aeval (zeta n) f).re ↔
          sturmTarskiIndex (minpoly ℚ (psi n)) (realCyclotomicPoly f) a b = 1) := by
  have hint := psi_isIntegral n hn
  have hmp_ne : minpoly ℚ (psi n) ≠ 0 := minpoly.ne_zero hint
  have hmp_aeval : Polynomial.aeval (psi n) (minpoly ℚ (psi n)) = 0 := minpoly.aeval ℚ (psi n)
  refine ⟨hmp_ne, exists_isolating_interval (minpoly ℚ (psi n)) (psi n) hmp_ne hmp_aeval, ?_⟩
  intro a b hiso f _
  have hre := ((part3_chebyshev_reduction n hn).2 f).1
  rw [hre]
  exact (part2_rational_sign_decision (minpoly ℚ (psi n)) (realCyclotomicPoly f) a b (psi n)
    hmp_ne hiso).1

/-! ### Section 8: Proof of Part 5 (Explicit cyclotomic witnesses in ℚ[zeta 5] and ℚ[zeta 7]) -/

private lemma zeta_pow_self (n : ℕ) (hn : 1 ≤ n) : (zeta n) ^ n = 1 := by
  rw [zeta_eq_exp_mul_I, ← Complex.exp_nat_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (n : ℂ) * (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
    push_cast; field_simp
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma zeta_ne_one_of_two_le (n : ℕ) (hn : 2 ≤ n) : zeta n ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [zeta_eq_exp_mul_I, Complex.exp_mul_I] at hre
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.one_re] at hre
  have hpos : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  have hlt : 2 * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hstrict : Real.cos (2 * Real.pi / (n : ℝ)) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt⟩ hpos
  rw [Real.cos_zero] at hstrict
  linarith

private lemma part5_witnesses :
    let P5 : ℚ[X] := Polynomial.X ^ 2 + Polynomial.X - 1
    let f5pos : ℚ[X] := Polynomial.X + Polynomial.X ^ 4 - Polynomial.C (1 / 2)
    let f5neg : ℚ[X] := Polynomial.X + Polynomial.X ^ 4 - 1
    let P7 : ℚ[X] := Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1
    let f7pos : ℚ[X] := Polynomial.X + Polynomial.X ^ 6 - Polynomial.C (6 / 5)
    IsIsolatingInterval P5 0 1 (psi 5) ∧
    (Polynomial.aeval (zeta 5) f5pos).im = 0 ∧
    sturmTarskiIndex P5 (realCyclotomicPoly f5pos) 0 1 = 1 ∧
    0 < (Polynomial.aeval (zeta 5) f5pos).re ∧
    (Polynomial.aeval (zeta 5) f5neg).im = 0 ∧
    sturmTarskiIndex P5 (realCyclotomicPoly f5neg) 0 1 = -1 ∧
    (Polynomial.aeval (zeta 5) f5neg).re < 0 ∧
    IsIsolatingInterval P7 1 2 (psi 7) ∧
    (Polynomial.aeval (zeta 7) f7pos).im = 0 ∧
    sturmTarskiIndex P7 (realCyclotomicPoly f7pos) 1 2 = 1 ∧
    0 < (Polynomial.aeval (zeta 7) f7pos).re := by
  intro P5 f5pos f5neg P7 f7pos
  have hz5_ne0 : zeta 5 ≠ 0 := Complex.exp_ne_zero _
  have hz5_pow : (zeta 5) ^ 5 = 1 := zeta_pow_self 5 (by omega)
  have hz5_ne1 : zeta 5 ≠ 1 := zeta_ne_one_of_two_le 5 (by omega)
  have hz5_cyc : (zeta 5) ^ 4 + (zeta 5) ^ 3 + (zeta 5) ^ 2 + zeta 5 + 1 = 0 := by
    have hfac : (zeta 5 - 1) * ((zeta 5) ^ 4 + (zeta 5) ^ 3 + (zeta 5) ^ 2 + zeta 5 + 1) = 0 := by
      calc _ = (zeta 5) ^ 5 - 1 := by ring
        _ = 0 := by rw [hz5_pow, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz5_ne1)
  have hpsi5_eq : (psi 5 : ℂ) = zeta 5 + (zeta 5)⁻¹ := ((part3_chebyshev_reduction 5 (by omega)).1).symm
  have hP5_root : psi 5 ^ 2 + psi 5 - 1 = 0 := by
    have hc : ((psi 5 ^ 2 + psi 5 - 1 : ℝ) : ℂ) = 0 := by
      push_cast
      rw [hpsi5_eq]
      have hmul : (zeta 5) ^ 2 * ((zeta 5 + (zeta 5)⁻¹) ^ 2 + (zeta 5 + (zeta 5)⁻¹) - 1) =
          (zeta 5) ^ 4 + (zeta 5) ^ 3 + (zeta 5) ^ 2 + zeta 5 + 1 := by
        field_simp [hz5_ne0]
        ring
      have : (zeta 5) ^ 2 * ((zeta 5 + (zeta 5)⁻¹) ^ 2 + (zeta 5 + (zeta 5)⁻¹) - 1) = 0 := by
        rw [hmul, hz5_cyc]
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hz5_ne0)
    exact_mod_cast hc
  have hpsi5_pos : 0 < psi 5 := by
    unfold psi
    have hlt : 2 * Real.pi / (5 : ℝ) < Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hgt : 0 < 2 * Real.pi / (5 : ℝ) := by positivity
    have hc : 0 < Real.cos (2 * Real.pi / (5 : ℝ)) := by
      rw [← Real.cos_pi_div_two]
      exact Real.strictAntiOn_cos ⟨hgt.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
    linarith
  have hpsi5_lt1 : psi 5 < 1 := by
    unfold psi
    have hgt : Real.pi / 3 < 2 * Real.pi / (5 : ℝ) := by nlinarith [Real.pi_pos]
    have hlt : 2 * Real.pi / (5 : ℝ) ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hc : Real.cos (2 * Real.pi / (5 : ℝ)) < 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hlt⟩ hgt
    linarith
  have hP5_ne : P5 ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval (0 : ℚ)) h
    norm_num [P5] at this
  have hiso5 : IsIsolatingInterval P5 0 1 (psi 5) := by
    refine ⟨by norm_num, ?_, ?_, by simpa using hpsi5_pos, by simpa using hpsi5_lt1, ?_, ?_⟩
    · norm_num [P5]
    · norm_num [P5]
    · simp only [P5, map_sub, map_add, map_pow, map_one, Polynomial.aeval_X]
      exact hP5_root
    · intro r hr0 _ hPr
      simp only [P5, map_sub, map_add, map_pow, map_one, Polynomial.aeval_X] at hPr
      have hfac : (r - psi 5) * (r + psi 5 + 1) = 0 := by linarith
      have hpos : 0 < r + psi 5 + 1 := by
        have hr0' : (0 : ℝ) < r := by simpa using hr0
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos))
  have hz5_inv : (zeta 5) ^ 4 = (zeta 5)⁻¹ := by
    apply mul_left_cancel₀ hz5_ne0
    rw [mul_inv_cancel₀ hz5_ne0, ← pow_succ', hz5_pow]
  have hf5pos_val : Polynomial.aeval (zeta 5) f5pos = ((psi 5 - 1 / 2 : ℝ) : ℂ) := by
    simp only [f5pos, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hz5_inv, ← hpsi5_eq]
    push_cast; norm_num
  have hf5neg_val : Polynomial.aeval (zeta 5) f5neg = ((psi 5 - 1 : ℝ) : ℂ) := by
    simp only [f5neg, map_sub, map_add, map_pow, map_one, Polynomial.aeval_X]
    rw [hz5_inv, ← hpsi5_eq]
    push_cast; ring
  have hf5pos_re : 0 < (Polynomial.aeval (zeta 5) f5pos).re := by
    rw [hf5pos_val, Complex.ofReal_re]
    nlinarith
  have hf5neg_re : (Polynomial.aeval (zeta 5) f5neg).re < 0 := by
    rw [hf5neg_val, Complex.ofReal_re]
    linarith
  have hst5pos : sturmTarskiIndex P5 (realCyclotomicPoly f5pos) 0 1 = 1 := by
    have hre := ((part3_chebyshev_reduction 5 (by omega)).2 f5pos).1
    exact (part2_rational_sign_decision P5 (realCyclotomicPoly f5pos) 0 1 (psi 5) hP5_ne hiso5).1.mp
      (by rwa [← hre])
  have hst5neg : sturmTarskiIndex P5 (realCyclotomicPoly f5neg) 0 1 = -1 := by
    have hre := ((part3_chebyshev_reduction 5 (by omega)).2 f5neg).1
    exact (part2_rational_sign_decision P5 (realCyclotomicPoly f5neg) 0 1 (psi 5) hP5_ne hiso5).2.1.mp
      (by rwa [← hre])
  have hz7_ne0 : zeta 7 ≠ 0 := Complex.exp_ne_zero _
  have hz7_pow : (zeta 7) ^ 7 = 1 := zeta_pow_self 7 (by omega)
  have hz7_ne1 : zeta 7 ≠ 1 := zeta_ne_one_of_two_le 7 (by omega)
  have hz7_cyc : (zeta 7) ^ 6 + (zeta 7) ^ 5 + (zeta 7) ^ 4 + (zeta 7) ^ 3 +
      (zeta 7) ^ 2 + zeta 7 + 1 = 0 := by
    have hfac : (zeta 7 - 1) * ((zeta 7) ^ 6 + (zeta 7) ^ 5 + (zeta 7) ^ 4 + (zeta 7) ^ 3 +
        (zeta 7) ^ 2 + zeta 7 + 1) = 0 := by
      calc _ = (zeta 7) ^ 7 - 1 := by ring
        _ = 0 := by rw [hz7_pow, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz7_ne1)
  have hpsi7_eq : (psi 7 : ℂ) = zeta 7 + (zeta 7)⁻¹ := ((part3_chebyshev_reduction 7 (by omega)).1).symm
  have hP7_root : psi 7 ^ 3 + psi 7 ^ 2 - 2 * psi 7 - 1 = 0 := by
    have hc : ((psi 7 ^ 3 + psi 7 ^ 2 - 2 * psi 7 - 1 : ℝ) : ℂ) = 0 := by
      push_cast
      rw [hpsi7_eq]
      have hmul : (zeta 7) ^ 3 * ((zeta 7 + (zeta 7)⁻¹) ^ 3 + (zeta 7 + (zeta 7)⁻¹) ^ 2 -
          2 * (zeta 7 + (zeta 7)⁻¹) - 1) =
          (zeta 7) ^ 6 + (zeta 7) ^ 5 + (zeta 7) ^ 4 + (zeta 7) ^ 3 + (zeta 7) ^ 2 + zeta 7 + 1 := by
        field_simp [hz7_ne0]
        ring
      have : (zeta 7) ^ 3 * ((zeta 7 + (zeta 7)⁻¹) ^ 3 + (zeta 7 + (zeta 7)⁻¹) ^ 2 -
          2 * (zeta 7 + (zeta 7)⁻¹) - 1) = 0 := by
        rw [hmul, hz7_cyc]
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hz7_ne0)
    exact_mod_cast hc
  have hpsi7_gt1 : 1 < psi 7 := by
    unfold psi
    have hlt : 2 * Real.pi / (7 : ℝ) < Real.pi / 3 := by nlinarith [Real.pi_pos]
    have hgt : 0 < 2 * Real.pi / (7 : ℝ) := by positivity
    have hc : 1 / 2 < Real.cos (2 * Real.pi / (7 : ℝ)) := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨hgt.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
    linarith
  have hpsi7_lt2 : psi 7 < 2 := by
    unfold psi
    have hgt : 0 < 2 * Real.pi / (7 : ℝ) := by positivity
    have hlt : 2 * Real.pi / (7 : ℝ) ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hc : Real.cos (2 * Real.pi / (7 : ℝ)) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hgt.le, hlt⟩ hgt
    linarith
  have hP7_ne : P7 ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval (0 : ℚ)) h
    norm_num [P7] at this
  have hiso7 : IsIsolatingInterval P7 1 2 (psi 7) := by
    refine ⟨by norm_num, ?_, ?_, by simpa using hpsi7_gt1, by simpa using hpsi7_lt2, ?_, ?_⟩
    · norm_num [P7]
    · norm_num [P7]
    · simp only [P7, map_sub, map_add, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
      norm_num
      exact hP7_root
    · intro r hr1 _ hPr
      simp only [P7, map_sub, map_add, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X] at hPr
      have hr1' : (1 : ℝ) < r := by simpa using hr1
      have hPr' : r ^ 3 + r ^ 2 - 2 * r - 1 = 0 := by norm_num at hPr; exact hPr
      have hfac : (r - psi 7) * (r ^ 2 + r * psi 7 + psi 7 ^ 2 + r + psi 7 - 2) = 0 := by linarith
      have hpos : 0 < r ^ 2 + r * psi 7 + psi 7 ^ 2 + r + psi 7 - 2 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos))
  have hz7_inv : (zeta 7) ^ 6 = (zeta 7)⁻¹ := by
    apply mul_left_cancel₀ hz7_ne0
    rw [mul_inv_cancel₀ hz7_ne0, ← pow_succ', hz7_pow]
  have hf7pos_val : Polynomial.aeval (zeta 7) f7pos = ((psi 7 - 6 / 5 : ℝ) : ℂ) := by
    simp only [f7pos, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hz7_inv, ← hpsi7_eq]
    push_cast; norm_num
  have hf7pos_re : 0 < (Polynomial.aeval (zeta 7) f7pos).re := by
    rw [hf7pos_val, Complex.ofReal_re]
    by_contra hle
    push Not at hle
    have hdiff : (psi 7 - 6 / 5) * (psi 7 ^ 2 + (6 / 5) * psi 7 + (6 / 5) ^ 2 + psi 7 + 6 / 5 - 2) =
        (psi 7 ^ 3 + psi 7 ^ 2 - 2 * psi 7 - 1) - ((6 / 5 : ℝ) ^ 3 + (6 / 5) ^ 2 - 2 * (6 / 5) - 1) := by
      ring
    have hfac_pos : 0 < psi 7 ^ 2 + (6 / 5) * psi 7 + (6 / 5) ^ 2 + psi 7 + 6 / 5 - 2 := by nlinarith
    have hprod_le : (psi 7 - 6 / 5) * (psi 7 ^ 2 + (6 / 5) * psi 7 + (6 / 5) ^ 2 + psi 7 + 6 / 5 - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hfac_pos.le
    rw [hdiff, hP7_root] at hprod_le
    norm_num at hprod_le
  have hst7pos : sturmTarskiIndex P7 (realCyclotomicPoly f7pos) 1 2 = 1 := by
    have hre := ((part3_chebyshev_reduction 7 (by omega)).2 f7pos).1
    exact (part2_rational_sign_decision P7 (realCyclotomicPoly f7pos) 1 2 (psi 7) hP7_ne hiso7).1.mp
      (by rwa [← hre])
  refine ⟨hiso5, ?_, hst5pos, hf5pos_re, ?_, hst5neg, hf5neg_re, hiso7, ?_, hst7pos, hf7pos_re⟩
  · rw [hf5pos_val, Complex.ofReal_im]
  · rw [hf5neg_val, Complex.ofReal_im]
  · rw [hf7pos_val, Complex.ofReal_im]

end OMA.S_mo_303763

theorem OMA.solution : type_of% @OMA.S_mo_303763.main :=
  ⟨OMA.S_mo_303763.part1_sturm_tarski,
   OMA.S_mo_303763.part2_rational_sign_decision,
   OMA.S_mo_303763.part3_chebyshev_reduction,
   OMA.S_mo_303763.part4_cyclotomic_decision,
   OMA.S_mo_303763.part5_witnesses⟩
