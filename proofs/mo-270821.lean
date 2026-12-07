import OMAStatements.S_mo_270821

/-!
# Proof of Image of Non-Archimedean Affinoid Annuli Under Polynomials

We formalize the proof for an arbitrary polynomial `φ : Polynomial K`
over an algebraically closed complete non-Archimedean valued field `K`:

1. Reduce to `a = 0` by translating `ψ := φ.comp (X + C a)`.
2. Handle `φ.natDegree = 0` (constant) and `r = 0` directly.
3. For `0 < ψ.natDegree` and `0 < r`, define `b := ψ.coeff 0` and the Gauss radius
   `R := max_{1 ≤ i ≤ d} ‖ψ.coeff i‖ * r^i > 0`.
4. Prove surjectivity `ψ '' closedBall 0 r = closedBall b R` via the ultrametric root-modulus
   bound (`coeff_lt_coeff_zero_of_all_gt`) applied to `ψ - C w` over the algebraically closed
   field `K`.
5. For `B ⊆ closedBall b R`, if `r` is not in the value group `|Kˣ|` then `R` is not in `|Kˣ|`
   either (since `K` is algebraically closed), so closed and open balls coincide; if `r = ‖s‖`
   then `R = ‖t‖`, and Gauss's lemma at radius `1` on `Q_w(X) := t⁻¹ (ψ(sX) - w)` shows that
   `ψ⁻¹(ball w R) ∩ closedBall 0 r` is the union of `ball (s * β) r` over the roots `β` of `Q_w`
   in `closedBall 0 1`.
-/

namespace OMA.Mo270821

open Polynomial Metric

section Helpers

private lemma norm_sum_le_of_forall_le {K ι : Type*} [SeminormedAddCommGroup K]
    [IsUltrametricDist K] {s : Finset ι} {f : ι → K} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma norm_sum_lt_of_forall_lt {K ι : Type*} [SeminormedAddCommGroup K]
    [IsUltrametricDist K] {s : Finset ι} {f : ι → K} {C : ℝ} (hC : 0 < C)
    (hf : ∀ i ∈ s, ‖f i‖ < C) : ‖∑ i ∈ s, f i‖ < C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma norm_add_eq_of_lt {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    {x y : K} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le le_rfl h.le)
  · have hx : x = (x + y) + (-y) := by abel
    have hle := IsUltrametricDist.norm_add_le_max (x + y) (-y)
    rw [← hx, norm_neg] at hle
    exact le_of_not_gt fun hlt => not_le_of_gt (max_lt hlt h) hle

private lemma norm_sub_eq_of_lt {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    {x y : K} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]
  exact norm_add_eq_of_lt (by rwa [norm_neg])

private lemma norm_sub_eq_of_gt {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    {x y : K} (h : ‖x‖ < ‖y‖) : ‖x - y‖ = ‖y‖ := by
  rw [← norm_neg (x - y), neg_sub]
  exact norm_sub_eq_of_lt h

private lemma norm_multiset_prod_eq {K : Type*} [NormedField K] (s : Multiset K) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.prod_cons, norm_mul, ih]

private lemma coeff_lt_coeff_zero_of_all_gt {K : Type*} [NormedField K] [IsUltrametricDist K]
    {r : ℝ} (hr : 0 < r) (s : Multiset K) (hs : ∀ α ∈ s, r < ‖α‖) :
    let Q := (s.map (fun α => X - C α)).prod
    0 < ‖Q.coeff 0‖ ∧ ∀ m : ℕ, ‖Q.coeff m‖ * r ^ m ≤ ‖Q.coeff 0‖ ∧
      (1 ≤ m → ‖Q.coeff m‖ * r ^ m < ‖Q.coeff 0‖) := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    refine ⟨by simp, fun m => ?_⟩
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      simp [hm]
  | cons α s ih =>
    have hα : r < ‖α‖ := hs α (Multiset.mem_cons_self α s)
    have ihs := ih (fun β hβ => hs β (Multiset.mem_cons_of_mem hβ))
    rcases ihs with ⟨hQ0, hQm⟩
    set Q' := (s.map (fun β => X - C β)).prod
    have hprod : ((α ::ₘ s).map (fun β => X - C β)).prod = (X - C α) * Q' := by
      simp [Multiset.map_cons, Multiset.prod_cons, Q']
    rw [hprod]
    have hc0 : ((X - C α) * Q').coeff 0 = -α * Q'.coeff 0 := by
      simp [sub_eq_add_neg]
    have hc0_norm : ‖((X - C α) * Q').coeff 0‖ = ‖α‖ * ‖Q'.coeff 0‖ := by
      rw [hc0, norm_mul, norm_neg]
    have hc0_pos : 0 < ‖((X - C α) * Q').coeff 0‖ := by
      rw [hc0_norm]
      exact mul_pos (hr.trans hα) hQ0
    refine ⟨hc0_pos, fun m => ?_⟩
    cases m with
    | zero => simp
    | succ k =>
      have hcoeff : ((X - C α) * Q').coeff (k + 1) = Q'.coeff k - α * Q'.coeff (k + 1) := by
        rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      have ht1 : ‖Q'.coeff k‖ * r ^ (k + 1) < ‖α‖ * ‖Q'.coeff 0‖ := by
        calc
          ‖Q'.coeff k‖ * r ^ (k + 1) = (‖Q'.coeff k‖ * r ^ k) * r := by
            rw [pow_succ]; ring
          _ ≤ ‖Q'.coeff 0‖ * r := mul_le_mul_of_nonneg_right (hQm k).1 hr.le
          _ < ‖Q'.coeff 0‖ * ‖α‖ := mul_lt_mul_of_pos_left hα hQ0
          _ = ‖α‖ * ‖Q'.coeff 0‖ := mul_comm _ _
      have ht2 : ‖α * Q'.coeff (k + 1)‖ * r ^ (k + 1) < ‖α‖ * ‖Q'.coeff 0‖ := by
        calc
          ‖α * Q'.coeff (k + 1)‖ * r ^ (k + 1)
              = ‖α‖ * (‖Q'.coeff (k + 1)‖ * r ^ (k + 1)) := by
            rw [norm_mul, mul_assoc]
          _ < ‖α‖ * ‖Q'.coeff 0‖ :=
            mul_lt_mul_of_pos_left ((hQm (k + 1)).2 (Nat.succ_pos k)) (hr.trans hα)
      have hlt : ‖((X - C α) * Q').coeff (k + 1)‖ * r ^ (k + 1) < ‖((X - C α) * Q').coeff 0‖ := by
        rw [hc0_norm, hcoeff, sub_eq_add_neg]
        have hle := IsUltrametricDist.norm_add_le_max (Q'.coeff k) (-(α * Q'.coeff (k + 1)))
        rw [norm_neg] at hle
        have hpow : 0 ≤ r ^ (k + 1) := pow_nonneg hr.le _
        calc
          ‖Q'.coeff k + -(α * Q'.coeff (k + 1))‖ * r ^ (k + 1)
              ≤ max ‖Q'.coeff k‖ ‖α * Q'.coeff (k + 1)‖ * r ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hle hpow
          _ = max (‖Q'.coeff k‖ * r ^ (k + 1)) (‖α * Q'.coeff (k + 1)‖ * r ^ (k + 1)) := by
            simp [max_mul_of_nonneg, hpow]
          _ < ‖α‖ * ‖Q'.coeff 0‖ := max_lt ht1 ht2
      exact ⟨hlt.le, fun _ => hlt⟩

private noncomputable def gaussNorm1 {K : Type*} [NormedField K] (f : Polynomial K) : ℝ :=
  (Finset.range (f.natDegree + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun i => ‖f.coeff i‖)

private lemma gaussNorm1_nonneg {K : Type*} [NormedField K] (f : Polynomial K) :
    0 ≤ gaussNorm1 f := by
  exact le_trans (norm_nonneg _)
    (Finset.le_sup' (fun i => ‖f.coeff i‖) (Finset.mem_range.mpr (Nat.succ_pos f.natDegree)))

private lemma norm_coeff_le_gaussNorm1 {K : Type*} [NormedField K] (f : Polynomial K) (i : ℕ) :
    ‖f.coeff i‖ ≤ gaussNorm1 f := by
  by_cases hi : i ≤ f.natDegree
  · exact Finset.le_sup' (fun j => ‖f.coeff j‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi), norm_zero]
    exact gaussNorm1_nonneg f

private lemma gaussNorm1_zero {K : Type*} [NormedField K] : gaussNorm1 (0 : Polynomial K) = 0 := by
  simp [gaussNorm1]

private lemma gaussNorm1_C {K : Type*} [NormedField K] (c : K) : gaussNorm1 (C c) = ‖c‖ := by
  simp [gaussNorm1]

private lemma gaussNorm1_X_sub_C {K : Type*} [NormedField K] (β : K) :
    gaussNorm1 (X - C β) = max ‖β‖ 1 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · interval_cases i
      · simp
      · simp
    · have h0 : (X - C β).coeff i = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_sub_C]; omega)
      rw [h0, norm_zero]
      exact le_max_of_le_right zero_le_one
  · refine max_le ?_ ?_
    · have := norm_coeff_le_gaussNorm1 (X - C β) 0
      simpa using this
    · have := norm_coeff_le_gaussNorm1 (X - C β) 1
      simpa using this

private lemma gaussNorm1_pos_of_ne_zero {K : Type*} [NormedField K] {f : Polynomial K} (hf : f ≠ 0) :
    0 < gaussNorm1 f := by
  have hlead : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  exact lt_of_lt_of_le (norm_pos_iff.mpr hlead) (norm_coeff_le_gaussNorm1 f f.natDegree)

private lemma gaussNorm1_mul {K : Type*} [NormedField K] [IsUltrametricDist K]
    (f g : Polynomial K) : gaussNorm1 (f * g) = gaussNorm1 f * gaussNorm1 g := by
  by_cases hf : f = 0
  · subst hf; simp [gaussNorm1_zero]
  by_cases hg : g = 0
  · subst hg; simp [gaussNorm1_zero]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k _ => ?_
    rw [coeff_mul]
    refine norm_sum_le_of_forall_le (mul_nonneg (gaussNorm1_nonneg f) (gaussNorm1_nonneg g)) ?_
    rintro ⟨i, j⟩ _
    rw [norm_mul]
    exact mul_le_mul (norm_coeff_le_gaussNorm1 f i) (norm_coeff_le_gaussNorm1 g j)
      (norm_nonneg _) (gaussNorm1_nonneg f)
  · obtain ⟨i, hi, heq_f⟩ :=
      Finset.exists_mem_eq_sup' (⟨0, Finset.mem_range.mpr (Nat.succ_pos f.natDegree)⟩)
        (fun i => ‖f.coeff i‖)
    obtain ⟨j, hj, heq_g⟩ :=
      Finset.exists_mem_eq_sup' (⟨0, Finset.mem_range.mpr (Nat.succ_pos g.natDegree)⟩)
        (fun j => ‖g.coeff j‖)
    classical
    let Sf := (Finset.range (f.natDegree + 1)).filter (fun i => ‖f.coeff i‖ = gaussNorm1 f)
    let Sg := (Finset.range (g.natDegree + 1)).filter (fun j => ‖g.coeff j‖ = gaussNorm1 g)
    have hSf : Sf.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, heq_f.symm⟩⟩
    have hSg : Sg.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, heq_g.symm⟩⟩
    let i₀ := Sf.min' hSf
    let j₀ := Sg.min' hSg
    have hi₀_mem := Finset.mem_filter.mp (Finset.min'_mem Sf hSf)
    have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem Sg hSg)
    have hi₀_le : i₀ ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem.1)
    have hj₀_le : j₀ ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem.1)
    have hi₀_eq : ‖f.coeff i₀‖ = gaussNorm1 f := hi₀_mem.2
    have hj₀_eq : ‖g.coeff j₀‖ = gaussNorm1 g := hj₀_mem.2
    have hprod_pos : 0 < gaussNorm1 f * gaussNorm1 g :=
      mul_pos (gaussNorm1_pos_of_ne_zero hf) (gaussNorm1_pos_of_ne_zero hg)
    have hcoeff_eq : (f * g).coeff (i₀ + j₀) =
        f.coeff i₀ * g.coeff j₀ +
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
            f.coeff p.1 * g.coeff p.2 := by
      rw [coeff_mul]
      exact (Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal (i₀ + j₀))
        (fun p : ℕ × ℕ => f.coeff p.1 * g.coeff p.2)
        (by simp : (i₀, j₀) ∈ Finset.HasAntidiagonal.antidiagonal (i₀ + j₀))).symm
    have hrest_lt :
        ‖∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
            f.coeff p.1 * g.coeff p.2‖ < ‖f.coeff i₀ * g.coeff j₀‖ := by
      have hmain : ‖f.coeff i₀ * g.coeff j₀‖ = gaussNorm1 f * gaussNorm1 g := by
        rw [norm_mul, hi₀_eq, hj₀_eq]
      rw [hmain]
      refine norm_sum_lt_of_forall_lt hprod_pos ?_
      rintro ⟨a, b⟩ hab
      have hmem := Finset.mem_erase.mp hab
      have hne : a ≠ i₀ ∨ b ≠ j₀ := not_and_or.mp fun ⟨ha, hb⟩ => hmem.1 (Prod.ext ha hb)
      have hsum : a + b = i₀ + j₀ := by simpa using hmem.2
      rw [norm_mul]
      have hlt_cases : a < i₀ ∨ b < j₀ := by omega
      rcases hlt_cases with ha | hb
      · have ha_lt : ‖f.coeff a‖ < gaussNorm1 f := by
          refine lt_of_le_of_ne (norm_coeff_le_gaussNorm1 f a) fun heq => ?_
          have ha_mem : a ∈ Sf := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (ha.trans (Nat.lt_succ_of_le hi₀_le)), heq⟩
          exact not_lt_of_ge (Finset.min'_le Sf a ha_mem) ha
        exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ha_lt (norm_coeff_le_gaussNorm1 g b)
          (norm_nonneg _) (gaussNorm1_pos_of_ne_zero hg)
      · have hb_lt : ‖g.coeff b‖ < gaussNorm1 g := by
          refine lt_of_le_of_ne (norm_coeff_le_gaussNorm1 g b) fun heq => ?_
          have hb_mem : b ∈ Sg := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (hb.trans (Nat.lt_succ_of_le hj₀_le)), heq⟩
          exact not_lt_of_ge (Finset.min'_le Sg b hb_mem) hb
        exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (norm_coeff_le_gaussNorm1 f a) hb_lt
          (norm_nonneg _) (gaussNorm1_pos_of_ne_zero hf)
    have hnorm_ij : ‖(f * g).coeff (i₀ + j₀)‖ = gaussNorm1 f * gaussNorm1 g := by
      rw [hcoeff_eq, norm_add_eq_of_lt hrest_lt, norm_mul, hi₀_eq, hj₀_eq]
    rw [← hnorm_ij]
    exact norm_coeff_le_gaussNorm1 (f * g) (i₀ + j₀)

private lemma gaussNorm1_multiset_prod {K : Type*} [NormedField K] [IsUltrametricDist K]
    (s : Multiset K) :
    gaussNorm1 (s.map (fun β => X - C β)).prod = (s.map (fun β => max ‖β‖ 1)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rw [← C_1, gaussNorm1_C, norm_one]
  | cons β s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [gaussNorm1_mul, gaussNorm1_X_sub_C, ih]

private lemma image_sdiff_eq_of_preimage_iff {α β : Type*} (f : α → β)
    (S : Set α) (T : Set β) (U : Set α) (V : Set β)
    (hST : f '' S = T) (hUV : ∀ x ∈ S, x ∈ U ↔ f x ∈ V) :
    f '' (S \ U) = T \ V := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxS, hxU⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hST]; exact ⟨x, hxS, rfl⟩
    · exact fun hyV => hxU ((hUV x hxS).mpr hyV)
  · rintro ⟨hyT, hyV⟩
    rw [← hST] at hyT
    rcases hyT with ⟨x, hxS, rfl⟩
    exact ⟨x, ⟨hxS, fun hxU => hyV ((hUV x hxS).mp hxU)⟩, rfl⟩

private lemma multiset_prod_le_one {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) :
    s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b t iht =>
    have hb := hs b (Multiset.mem_cons_self b t)
    have ht' : ∀ x ∈ t, 0 ≤ x ∧ x ≤ 1 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons]
    exact mul_le_one₀ hb.2 (Multiset.prod_nonneg (fun x hx => (ht' x hx).1)) (iht ht')

private lemma multiset_prod_lt_one_iff {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) :
    s.prod < 1 ↔ ∃ x ∈ s, x < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hsprod0 : 0 ≤ s.prod := Multiset.prod_nonneg (fun x hx => (hs' x hx).1)
    have hsprod1 : s.prod ≤ 1 := multiset_prod_le_one hs'
    rw [Multiset.prod_cons]
    simp only [Multiset.mem_cons, exists_eq_or_imp]
    constructor
    · intro hlt
      by_cases ha1 : a < 1
      · exact Or.inl ha1
      · have haeq : a = 1 := le_antisymm ha.2 (not_lt.mp ha1)
        rw [haeq, one_mul] at hlt
        exact Or.inr ((ih hs').mp hlt)
    · rintro (ha1 | hxs)
      · have : a * s.prod ≤ a * 1 := mul_le_mul_of_nonneg_left hsprod1 ha.1
        linarith
      · have hsp : s.prod < 1 := (ih hs').mpr hxs
        have : a * s.prod ≤ 1 * s.prod := mul_le_mul_of_nonneg_right ha.2 hsprod0
        linarith

end Helpers

private theorem main_zero {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] {r : ℝ} (hr : 0 ≤ r) (ψ : Polynomial K) :
    ∃ (b : K) (R : ℝ), 0 ≤ R ∧
      ψ.eval '' Metric.closedBall (0 : K) r = Metric.closedBall b R ∧
      ∀ (B : Finset K), (↑B : Set K) ⊆ Metric.closedBall b R →
        ∃ (A : Finset K), (↑A : Set K) ⊆ Metric.closedBall (0 : K) r ∧
          (0 < ψ.natDegree → B.Nonempty → A.Nonempty) ∧
          ψ.eval '' (Metric.closedBall (0 : K) r \ ⋃ a' ∈ A, Metric.ball a' r) =
            Metric.closedBall b R \ ⋃ b' ∈ B, Metric.ball b' R := by
  by_cases hdeg : ψ.natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    subst hc
    refine ⟨c, 0, le_rfl, ?_, ?_⟩
    · ext w
      simp only [Set.mem_image, Metric.mem_closedBall, eval_C, dist_eq_norm]
      constructor
      · rintro ⟨_, _, rfl⟩; simp
      · intro hw
        have hwc : w = c := sub_eq_zero.mp (norm_le_zero_iff.mp hw)
        exact ⟨0, by simpa using hr, hwc.symm⟩
    · intro B _
      refine ⟨∅, by simp, fun h0 _ => by simp at h0, ?_⟩
      ext w
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.sdiff_empty,
        Set.mem_image, Metric.mem_closedBall, dist_zero_right, eval_C, Set.mem_sdiff,
        Set.mem_iUnion, Metric.mem_ball, not_exists, not_lt]
      constructor
      · rintro ⟨x, _, rfl⟩
        refine ⟨by simp, fun b' _ => dist_nonneg⟩
      · rintro ⟨hw, _⟩
        have hwc : w = c := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [dist_eq_norm] using hw))
        exact ⟨0, by simpa using hr, hwc.symm⟩
  have hdeg_pos : 0 < ψ.natDegree := Nat.pos_of_ne_zero hdeg
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨ψ.eval 0, 0, le_rfl, ?_, ?_⟩
    · simp [Metric.closedBall_zero]
    · intro B _
      refine ⟨{0}, by simp, fun _ _ => Finset.singleton_nonempty 0, ?_⟩
      simp [Metric.closedBall_zero]
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let b : K := ψ.coeff 0
  let I : Finset ℕ := Finset.Icc 1 ψ.natDegree
  have hI : I.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hdeg_pos⟩⟩
  let R : ℝ := I.sup' hI (fun i => ‖ψ.coeff i‖ * r ^ i)
  obtain ⟨m₀, hm₀I, hm₀_eq⟩ := Finset.exists_mem_eq_sup' hI (fun i => ‖ψ.coeff i‖ * r ^ i)
  have hm₀_eq' : ‖ψ.coeff m₀‖ * r ^ m₀ = R := hm₀_eq.symm
  have hm₀_ge : 1 ≤ m₀ := (Finset.mem_Icc.mp hm₀I).1
  have hm₀_le : m₀ ≤ ψ.natDegree := (Finset.mem_Icc.mp hm₀I).2
  have hR_pos : 0 < R := by
    have hlead : 0 < ‖ψ.leadingCoeff‖ * r ^ ψ.natDegree :=
      mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (by
        intro h0; simp [h0] at hdeg_pos))) (pow_pos hr_pos _)
    have hd_mem : ψ.natDegree ∈ I := Finset.mem_Icc.mpr ⟨hdeg_pos, le_rfl⟩
    exact lt_of_lt_of_le hlead (Finset.le_sup' (fun i => ‖ψ.coeff i‖ * r ^ i) hd_mem)
  have hψm₀_ne : ψ.coeff m₀ ≠ 0 := by
    intro h0
    have hR0 : R = 0 := by rw [← hm₀_eq', h0, norm_zero, zero_mul]
    linarith
  have himage : ψ.eval '' Metric.closedBall (0 : K) r = Metric.closedBall b R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : ψ.eval z - b = ∑ i ∈ I, ψ.coeff i * z ^ i := by
        rw [eval_eq_sum_range, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos ψ.natDegree)]
        have hIco : Finset.Ico 1 (ψ.natDegree + 1) = I := by
          ext i; simp [I, Finset.mem_Ico, Finset.mem_Icc]
        simp [b, hIco]
      rw [hdiff]
      refine norm_sum_le_of_forall_le hR_pos.le fun i hi => ?_
      rw [norm_mul, norm_pow]
      calc
        ‖ψ.coeff i‖ * ‖z‖ ^ i ≤ ‖ψ.coeff i‖ * r ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz i) (norm_nonneg _)
        _ ≤ R := Finset.le_sup' (fun j => ‖ψ.coeff j‖ * r ^ j) hi
    · intro hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      let P : Polynomial K := ψ - C w
      have hPdeg : P.natDegree = ψ.natDegree := by
        simp [P, natDegree_sub_C]
      have hPne : P ≠ 0 := fun h0 => by simp [h0] at hPdeg; omega
      have hPsplits : P.Splits := IsAlgClosed.splits P
      have hPeq := hPsplits.eq_prod_roots
      by_contra hnone
      have hall_gt : ∀ α ∈ P.roots, r < ‖α‖ := by
        intro α hα
        by_contra hle
        apply hnone
        refine ⟨α, ?_, ?_⟩
        · simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.mp hle
        · have hroot : ψ.eval α - w = 0 := by simpa [P] using (mem_roots hPne).mp hα
          exact sub_eq_zero.mp hroot
      have hlt_root := ((coeff_lt_coeff_zero_of_all_gt hr_pos P.roots hall_gt).2 m₀).2 hm₀_ge
      have hP0 : P.coeff 0 = b - w := by simp [P, b]
      have hPm₀ : P.coeff m₀ = ψ.coeff m₀ := by
        simp [P, coeff_sub, coeff_C, show m₀ ≠ 0 by omega]
      have hc_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hPne)
      have h1 : ‖P.coeff m₀‖ * r ^ m₀ < ‖P.coeff 0‖ := by
        have hPeq_copy := hPeq
        conv_lhs => rw [hPeq_copy]
        conv_rhs => rw [hPeq_copy]
        simp only [coeff_C_mul, norm_mul]
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left hlt_root hc_pos
      rw [hPm₀, hP0, hm₀_eq', norm_sub_rev] at h1
      linarith
  refine ⟨b, R, hR_pos.le, himage, ?_⟩
  intro B hB
  by_cases hval : ∃ s : K, ‖s‖ = r
  · rcases hval with ⟨s, hs⟩
    have hs_ne : s ≠ 0 := fun h0 => by simp [h0] at hs; linarith
    let t : K := ψ.coeff m₀ * s ^ m₀
    have ht_norm : ‖t‖ = R := by
      simp [t, norm_mul, norm_pow, hs, hm₀_eq']
    have ht_ne : t ≠ 0 := fun h0 => by simp [h0] at ht_norm; linarith
    have hball_pre : ∀ w ∈ Metric.closedBall b R,
        ∃ Aw : Finset K, Aw.Nonempty ∧ (↑Aw : Set K) ⊆ Metric.closedBall (0 : K) r ∧
          ∀ z ∈ Metric.closedBall (0 : K) r,
            (∃ a' ∈ Aw, z ∈ Metric.ball a' r) ↔ ψ.eval z ∈ Metric.ball w R := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      let Q : Polynomial K := C t⁻¹ * (ψ.comp (C s * X) - C w)
      have hcomp_coeff : ∀ i : ℕ, (ψ.comp (C s * X)).coeff i = ψ.coeff i * s ^ i := fun i => by
        rw [comp_C_mul_X_coeff]
      have hQcoeff0 : Q.coeff 0 = t⁻¹ * (b - w) := by
        simp [Q, coeff_sub, hcomp_coeff 0, b]
      have hQcoeff_pos : ∀ i : ℕ, 1 ≤ i → Q.coeff i = t⁻¹ * (ψ.coeff i * s ^ i) := by
        intro i hi
        have hCw : (C w).coeff i = 0 := coeff_C_of_ne_zero (by omega)
        simp [Q, coeff_sub, hcomp_coeff i, hCw]
      have hQdeg : Q.natDegree = ψ.natDegree := by
        rw [natDegree_C_mul (inv_ne_zero ht_ne), natDegree_sub_C, natDegree_comp,
          natDegree_C_mul_X _ hs_ne, mul_one]
      have hQne : Q ≠ 0 := fun h0 => by simp [h0] at hQdeg; omega
      have hQgn : gaussNorm1 Q = 1 := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i _ => ?_
          by_cases hi0 : i = 0
          · subst hi0
            rw [hQcoeff0, norm_mul, norm_inv, ht_norm, inv_mul_le_iff₀ hR_pos, mul_one,
              norm_sub_rev]
            exact hw
          · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
            rw [hQcoeff_pos i hi1, norm_mul, norm_inv, ht_norm, inv_mul_le_iff₀ hR_pos, mul_one,
              norm_mul, norm_pow, hs]
            by_cases hid : i ≤ ψ.natDegree
            · exact Finset.le_sup' (fun j => ‖ψ.coeff j‖ * r ^ j) (Finset.mem_Icc.mpr ⟨hi1, hid⟩)
            · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hid), norm_zero, zero_mul]
              exact hR_pos.le
        · have hm₀Q : ‖Q.coeff m₀‖ = 1 := by
            rw [hQcoeff_pos m₀ hm₀_ge, norm_mul, norm_inv, ht_norm]
            exact inv_mul_cancel₀ hR_pos.ne'
          rw [← hm₀Q]
          exact norm_coeff_le_gaussNorm1 Q m₀
      have hQsplits := IsAlgClosed.splits Q
      have hQeq := hQsplits.eq_prod_roots
      have hprod_gn : ‖Q.leadingCoeff‖ * (Q.roots.map (fun β => max ‖β‖ 1)).prod = 1 := by
        calc
          ‖Q.leadingCoeff‖ * (Q.roots.map (fun β => max ‖β‖ 1)).prod
              = gaussNorm1 (C Q.leadingCoeff) * gaussNorm1 (Q.roots.map (fun β => X - C β)).prod := by
            rw [gaussNorm1_C, gaussNorm1_multiset_prod]
          _ = gaussNorm1 Q := by rw [← gaussNorm1_mul, ← hQeq]
          _ = 1 := hQgn
      let Rle := Q.roots.filter (fun β => ‖β‖ ≤ 1)
      have hRle_ne : Rle ≠ 0 := by
        intro h0
        have hall_gt : ∀ β ∈ Q.roots, 1 < ‖β‖ := by
          intro β hβ
          by_contra hle
          have hmem : β ∈ Rle := Multiset.mem_filter.mpr ⟨hβ, not_lt.mp hle⟩
          simp [h0] at hmem
        have hlt := ((coeff_lt_coeff_zero_of_all_gt one_pos Q.roots hall_gt).2 m₀).2 hm₀_ge
        have hc_pos : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hQne)
        have hm₀_lt : ‖Q.coeff m₀‖ < ‖Q.coeff 0‖ := by
          have h1 : ‖Q.coeff m₀‖ * (1 : ℝ) ^ m₀ < ‖Q.coeff 0‖ := by
            have hQeq_copy := hQeq
            conv_lhs => rw [hQeq_copy]
            conv_rhs => rw [hQeq_copy]
            simp only [coeff_C_mul, norm_mul]
            rw [mul_assoc]
            exact mul_lt_mul_of_pos_left hlt hc_pos
          simpa using h1
        have hm₀Q : ‖Q.coeff m₀‖ = 1 := by
          rw [hQcoeff_pos m₀ hm₀_ge, norm_mul, norm_inv, ht_norm]
          exact inv_mul_cancel₀ hR_pos.ne'
        have hQ0_le : ‖Q.coeff 0‖ ≤ 1 := by
          rw [hQcoeff0, norm_mul, norm_inv, ht_norm, inv_mul_le_iff₀ hR_pos, mul_one, norm_sub_rev]
          exact hw
        linarith
      classical
      let Aw : Finset K := Rle.toFinset.image (fun β => s * β)
      have hAw_ne : Aw.Nonempty := by
        obtain ⟨β, hβ⟩ := Multiset.exists_mem_of_ne_zero hRle_ne
        exact ⟨s * β, Finset.mem_image.mpr ⟨β, Multiset.mem_toFinset.mpr hβ, rfl⟩⟩
      have hAw_sub : (↑Aw : Set K) ⊆ Metric.closedBall (0 : K) r := by
        intro a' ha'
        rcases Finset.mem_image.mp ha' with ⟨β, hβ, rfl⟩
        have hβ1 : ‖β‖ ≤ 1 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hβ)).2
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hs]
        exact mul_le_of_le_one_right hr_pos.le hβ1
      refine ⟨Aw, hAw_ne, hAw_sub, fun z hz => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      let x : K := z / s
      have hx1 : ‖x‖ ≤ 1 := by
        rw [norm_div, hs, div_le_one hr_pos]
        exact hz
      have hzsx : z = s * x := by simp [x, mul_div_cancel₀ _ hs_ne]
      have hQeval : ‖Q.eval x‖ = (Rle.map (fun β => ‖x - β‖)).prod := by
        have hQeq_val : Q.eval x = Q.leadingCoeff * (Q.roots.map (fun β => x - β)).prod := by
          conv_lhs => rw [hQeq]
          simp [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
        rw [hQeq_val, norm_mul, norm_multiset_prod_eq, Multiset.map_map]
        change ‖Q.leadingCoeff‖ * (Q.roots.map (fun β => ‖x - β‖)).prod = _
        have hsplit : Q.roots = Rle + Q.roots.filter (fun β => ¬ ‖β‖ ≤ 1) :=
          (Multiset.filter_add_not (fun β => ‖β‖ ≤ 1) Q.roots).symm
        have hsplit_max :
            (Q.roots.map (fun β => max ‖β‖ 1)).prod =
              ((Q.roots.filter (fun β => ¬ ‖β‖ ≤ 1)).map (fun β => max ‖β‖ 1)).prod := by
          conv_lhs => rw [hsplit, Multiset.map_add, Multiset.prod_add]
          have h1 : (Rle.map (fun β => max ‖β‖ 1)).prod = 1 := by
            apply Multiset.prod_eq_one
            intro v hv
            rcases Multiset.mem_map.mp hv with ⟨β, hβ, rfl⟩
            exact max_eq_right (Multiset.mem_filter.mp hβ).2
          rw [h1, one_mul]
        have hsplit_sub :
            (Q.roots.map (fun β => ‖x - β‖)).prod =
              (Rle.map (fun β => ‖x - β‖)).prod *
                ((Q.roots.filter (fun β => ¬ ‖β‖ ≤ 1)).map (fun β => max ‖β‖ 1)).prod := by
          conv_lhs => rw [hsplit, Multiset.map_add, Multiset.prod_add]
          congr 1
          congr 1
          refine Multiset.map_congr rfl fun β hβ => ?_
          have hgt : 1 < ‖β‖ := not_le.mp (Multiset.mem_filter.mp hβ).2
          rw [norm_sub_eq_of_gt (lt_of_le_of_lt hx1 hgt), max_eq_left hgt.le]
        rw [hsplit_sub, ← mul_assoc, mul_comm ‖Q.leadingCoeff‖ _, mul_assoc, ← hsplit_max,
          hprod_gn, mul_one]
      have hfactor_le : ∀ v ∈ Rle.map (fun β => ‖x - β‖), 0 ≤ v ∧ v ≤ 1 := by
        intro v hv
        rcases Multiset.mem_map.mp hv with ⟨β, hβ, rfl⟩
        have hβ1 : ‖β‖ ≤ 1 := (Multiset.mem_filter.mp hβ).2
        refine ⟨norm_nonneg _, ?_⟩
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max x (-β)).trans
          (max_le hx1 (by rwa [norm_neg]))
      have hQeval_iff : ‖Q.eval x‖ < 1 ↔ ∃ β ∈ Rle, ‖x - β‖ < 1 := by
        rw [hQeval, multiset_prod_lt_one_iff hfactor_le]
        simp only [Multiset.mem_map]
        constructor
        · rintro ⟨v, ⟨β, hβ, rfl⟩, hv⟩; exact ⟨β, hβ, hv⟩
        · rintro ⟨β, hβ, hlt⟩; exact ⟨‖x - β‖, ⟨β, hβ, rfl⟩, hlt⟩
      have hψ_iff : ψ.eval z ∈ Metric.ball w R ↔ ‖Q.eval x‖ < 1 := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hev : Q.eval x = t⁻¹ * (ψ.eval z - w) := by
          simp [Q, eval_mul, eval_C, eval_sub, eval_comp, eval_X, ← hzsx]
        rw [hev, norm_mul, norm_inv, ht_norm, inv_mul_lt_iff₀ hR_pos, mul_one]
      rw [hψ_iff, hQeval_iff]
      constructor
      · rintro ⟨a', ha', hza'⟩
        rcases Finset.mem_image.mp ha' with ⟨β, hβ, rfl⟩
        refine ⟨β, Multiset.mem_toFinset.mp hβ, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, hzsx, ← mul_sub, norm_mul, hs,
          mul_lt_iff_lt_one_right hr_pos] at hza'
        exact hza'
      · rintro ⟨β, hβ, hxβ⟩
        refine ⟨s * β, Finset.mem_image.mpr ⟨β, Multiset.mem_toFinset.mpr hβ, rfl⟩, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, hzsx, ← mul_sub, norm_mul, hs,
          mul_lt_iff_lt_one_right hr_pos]
        exact hxβ
    classical
    choose Aw hAw_ne hAw_sub hAw_iff using fun (w : {w // w ∈ B}) => hball_pre w.1 (hB w.2)
    let A : Finset K := B.attach.biUnion Aw
    refine ⟨A, ?_, ?_, ?_⟩
    · intro a' ha'
      rcases Finset.mem_biUnion.mp ha' with ⟨w, _, haw⟩
      exact hAw_sub w haw
    · intro _ hBne
      rcases hBne with ⟨w, hwB⟩
      obtain ⟨a', ha'⟩ := hAw_ne ⟨w, hwB⟩
      exact ⟨a', Finset.mem_biUnion.mpr ⟨⟨w, hwB⟩, Finset.mem_attach _ _, ha'⟩⟩
    · refine image_sdiff_eq_of_preimage_iff ψ.eval _ _ _ _ himage fun z hz => ?_
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨a', ha', hza'⟩
        rcases Finset.mem_biUnion.mp ha' with ⟨⟨w, hwB⟩, _, haw⟩
        exact ⟨w, hwB, (hAw_iff ⟨w, hwB⟩ z hz).mp ⟨a', haw, hza'⟩⟩
      · rintro ⟨w, hwB, hzw⟩
        rcases (hAw_iff ⟨w, hwB⟩ z hz).mpr hzw with ⟨a', haw, hza'⟩
        exact ⟨a', Finset.mem_biUnion.mpr ⟨⟨w, hwB⟩, Finset.mem_attach _ _, haw⟩, hza'⟩
  · have hnoR : ¬ ∃ u : K, ‖u‖ = R := by
      rintro ⟨u, hu⟩
      let Q : Polynomial K := X ^ m₀ - C (u / ψ.coeff m₀)
      have hQdeg : Q.natDegree = m₀ := by
        simp [Q, natDegree_sub_C]
      have hQne : Q ≠ 0 := fun h0 => by simp [h0] at hQdeg; omega
      have hQpos : 0 < Q.degree := by
        rw [degree_eq_natDegree hQne, hQdeg]
        exact_mod_cast (by omega : 0 < m₀)
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Q hQpos.ne'
      have hzpow : z ^ m₀ = u / ψ.coeff m₀ := by
        rw [IsRoot.def] at hz
        simp only [Q, eval_sub, eval_pow, eval_X, eval_C] at hz
        exact sub_eq_zero.mp hz
      have hnorm_pow : ‖z‖ ^ m₀ = r ^ m₀ := by
        have h1 : ‖z ^ m₀‖ = ‖u / ψ.coeff m₀‖ := congrArg norm hzpow
        rw [norm_pow, norm_div, hu, ← hm₀_eq',
          mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hψm₀_ne)] at h1
        exact h1
      have hzr : ‖z‖ = r :=
        (pow_left_inj₀ (norm_nonneg _) hr_pos.le (by omega)).mp hnorm_pow
      exact hval ⟨z, hzr⟩
    have hcb_ball_r : Metric.closedBall (0 : K) r = Metric.ball (0 : K) r := by
      ext z
      simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right]
      exact ⟨fun hz => lt_of_le_of_ne hz fun heq => hval ⟨z, heq⟩, le_of_lt⟩
    have hcb_ball_R : Metric.closedBall b R = Metric.ball b R := by
      ext w
      simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm]
      exact ⟨fun hw => lt_of_le_of_ne hw fun heq => hnoR ⟨w - b, heq⟩, le_of_lt⟩
    by_cases hBne : B.Nonempty
    · refine ⟨{0}, by simp [hr_pos.le], fun _ _ => Finset.singleton_nonempty 0, ?_⟩
      have hLHS : Metric.closedBall (0 : K) r \ ⋃ a' ∈ ({0} : Finset K), Metric.ball a' r = ∅ := by
        simp [hcb_ball_r]
      have hRHS : Metric.closedBall b R \ ⋃ b' ∈ B, Metric.ball b' R = ∅ := by
        ext w
        simp only [Set.mem_sdiff, Set.mem_iUnion, Metric.mem_ball, exists_prop,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hw
        rcases hBne with ⟨b', hb'⟩
        have hb'R : dist b' b < R := by
          have hb'c := hB hb'
          rw [hcb_ball_R] at hb'c
          exact hb'c
        have hwR : dist w b < R := by
          rw [hcb_ball_R] at hw
          exact hw
        refine ⟨b', hb', ?_⟩
        rw [dist_eq_norm]
        have hsub : w - b' = (w - b) - (b' - b) := by abel
        rw [hsub, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
        rw [norm_neg, ← dist_eq_norm, ← dist_eq_norm]
        exact max_lt hwR hb'R
      rw [hLHS, hRHS, Set.image_empty]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBne]
      refine ⟨∅, by simp, fun _ hne => by simp at hne, ?_⟩
      simp [himage]

end OMA.Mo270821

theorem OMA.solution : type_of% @OMA.S_mo_270821.main := by
  intro K _ _ _ _ a r hr φ
  let ψ : Polynomial K := φ.comp (Polynomial.X + Polynomial.C a)
  have hψ_eval : ∀ z : K, ψ.eval z = φ.eval (z + a) := fun z => by
    simp [ψ, Polynomial.eval_comp]
  have hψ_deg : ψ.natDegree = φ.natDegree := by
    simp [ψ, Polynomial.natDegree_comp]
  obtain ⟨b, R, hR, himg, hB_all⟩ := OMA.Mo270821.main_zero hr ψ
  have himg' : φ.eval '' Metric.closedBall a r = Metric.closedBall b R := by
    rw [← himg]
    ext w
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z - a, ?_, ?_⟩
      · simpa using hz
      · rw [hψ_eval, sub_add_cancel]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z + a, ?_, ?_⟩
      · simpa using hz
      · exact (hψ_eval z).symm
  refine ⟨b, R, hR, himg', ?_⟩
  intro B hB
  obtain ⟨A₀, hA₀_sub, hA₀_ne, hA₀_eq⟩ := hB_all B hB
  classical
  let A : Finset K := A₀.image (· + a)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    have hx₀' := hA₀_sub hx₀
    simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm] using hx₀'
  · intro hdeg hBne
    obtain ⟨x₀, hx₀⟩ := hA₀_ne (hψ_deg.symm ▸ hdeg) hBne
    exact ⟨x₀ + a, Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩⟩
  · rw [← hA₀_eq]
    ext w
    simp only [Set.mem_image, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right,
      Set.mem_iUnion, Metric.mem_ball, exists_prop, not_exists, not_and, not_lt,
      Finset.mem_image, A]
    constructor
    · rintro ⟨z, ⟨hz, hnot⟩, rfl⟩
      refine ⟨z - a, ⟨by simpa [dist_eq_norm] using hz, ?_⟩, ?_⟩
      · intro a₀ ha₀
        have := hnot (a₀ + a) ⟨a₀, ha₀, rfl⟩
        rw [dist_eq_norm] at this ⊢
        simpa [sub_add_eq_sub_sub, sub_right_comm] using this
      · rw [hψ_eval, sub_add_cancel]
    · rintro ⟨z, ⟨hz, hnot⟩, rfl⟩
      refine ⟨z + a, ⟨by simpa [dist_eq_norm] using hz, ?_⟩, (hψ_eval z).symm⟩
      rintro x ⟨a₀, ha₀, rfl⟩
      have := hnot a₀ ha₀
      rw [dist_eq_norm] at this ⊢
      simpa [add_sub_add_right_eq_sub] using this
