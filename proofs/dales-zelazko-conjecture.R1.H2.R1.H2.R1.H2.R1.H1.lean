import OMAReductions.R_dales_zelazko_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @faddat (proof from closed PR #219480, filed before its reduction merged); resubmitted by @survexman

/-!
# Proof of R1.H2.R1.H2.R1.H2.R1.H1: Commuting-Set Shulman–Turovskii Theorem

Credit: @faddat (original author; proof recovered from closed PR #219480, rejected only for filing order)

Proves that every pairwise commuting finite subset `S ⊆ Ring.jacobson A` of a unital complex Banach
algebra `A` has joint spectral radius `0`: for every `ε > 0`, there exists `N > 0` such that every
length-`N` product of elements of `S` has norm `≤ ε ^ N`.

## Proof Outline
1. **Every element of `Ring.jacobson A` is quasinilpotent (`spectralRadius_eq_zero_of_mem_jacobson`):**
   If `j ∈ Ring.jacobson A`, then `1 - j` has a left inverse `u`, whence `u - 1 = u * j ∈ Ring.jacobson A`
   so `u` also has a left inverse, making `1 - j` a two-sided unit. Thus `spectrum ℂ x ⊆ {0}` and
   `spectralRadius ℂ x = 0`.
2. **Gelfand's formula (`exists_pow_norm_le_of_mem_jacobson`):**
   By `spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius`, for any `δ > 0` there is `T ≥ 1`
   with `‖x ^ t‖ ≤ δ ^ t` for all `t ≥ T`.
3. **Commuting `List.filter` factorization + Pigeonhole:**
   Set `C₁ := max 1 ‖(1 : A)‖`, `M := max 1 (max_{x ∈ S} ‖x‖)`, `η := min 1 (ε / (2 * M))`, and
   `δ := η ^ m` (`m = S.card`). Picking `K ≥ T` with `C₁ ≤ 2 ^ K` and `N := m * K`, any length-`N`
   word `l` over `S` has some letter `x₀ ∈ S` appearing `t ≥ K` times; commuting `x₀` to the left
   yields `l.prod = x₀ ^ t * (l.filter (· ≠ x₀)).prod`, whose norm is at most
   `δ ^ t * (C₁ * M ^ N) ≤ η ^ N * C₁ * M ^ N ≤ 2 ^ N * (ε / 2) ^ N = ε ^ N`.
-/

namespace OMA.P_dales_zelazko_comm_st

/-- Every element `j ∈ Ring.jacobson A` satisfies `IsUnit (1 - j)`. -/
private lemma isUnit_one_sub_of_mem_jacobson {A : Type} [Ring A] {j : A}
    (hj : j ∈ Ring.jacobson A) : IsUnit (1 - j) := by
  have hleft : ∀ a ∈ Ring.jacobson A, ∃ u : A, u * (1 - a) = 1 := by
    intro a ha
    by_contra hnot
    have hne_top : Ideal.span ({1 - a} : Set A) ≠ ⊤ := by
      intro htop
      obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
      exact hnot ⟨u, hu⟩
    obtain ⟨N, hNmax, hleN⟩ := Ideal.exists_le_maximal _ hne_top
    have h1a : 1 - a ∈ N := hleN (Ideal.subset_span (Set.mem_singleton _))
    have haN : a ∈ N := (Submodule.mem_sInf.mp ha) N hNmax.out
    exact hNmax.ne_top ((Ideal.eq_top_iff_one N).mpr (by simpa using N.add_mem h1a haN))
  obtain ⟨u, hu⟩ := hleft j hj
  have h1u : 1 - u ∈ Ring.jacobson A := by
    have : 1 - u = -(u * j) := by
      have h1 : u - u * j = 1 := by rwa [mul_sub, mul_one] at hu
      rw [← h1]; abel
    rw [this]
    exact (Ring.jacobson A).neg_mem ((Ring.jacobson A).mul_mem_left u hj)
  obtain ⟨v, hv⟩ := hleft (1 - u) h1u
  rw [sub_sub_cancel] at hv
  have hvu : v = 1 - j := by
    calc v = v * 1 := (mul_one v).symm
      _ = v * (u * (1 - j)) := by rw [hu]
      _ = (v * u) * (1 - j) := (mul_assoc v u (1 - j)).symm
      _ = 1 * (1 - j) := by rw [hv]
      _ = 1 - j := one_mul _
  have hru : (1 - j) * u = 1 := by rwa [hvu] at hv
  exact ⟨⟨1 - j, u, hru, hu⟩, rfl⟩

/-- Every element of `Ring.jacobson A` has spectral radius `0`. -/
private lemma spectralRadius_eq_zero_of_mem_jacobson {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {x : A} (hx : x ∈ Ring.jacobson A) :
    spectralRadius ℂ x = 0 := by
  have hsub : spectrum ℂ x ⊆ {0} := by
    intro z hz
    by_contra hz0
    have hzne : z ≠ 0 := Set.mem_singleton_iff.not.mp hz0
    have hj : z⁻¹ • x ∈ Ring.jacobson A := by
      rw [Algebra.smul_def]
      exact (Ring.jacobson A).mul_mem_left _ hx
    have hu1 : IsUnit (1 - z⁻¹ • x) := isUnit_one_sub_of_mem_jacobson hj
    have hu_z : IsUnit (algebraMap ℂ A z) := (isUnit_iff_ne_zero.mpr hzne).map (algebraMap ℂ A)
    have heq : algebraMap ℂ A z - x = algebraMap ℂ A z * (1 - z⁻¹ • x) := by
      rw [mul_sub, mul_one, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hzne, one_smul]
    exact (spectrum.mem_iff.mp hz) (heq ▸ hu_z.mul hu1)
  rw [spectralRadius]
  refine le_antisymm (iSup_le fun z => ?_) bot_le
  by_cases hz : z ∈ spectrum ℂ x
  · have hz0 : z = 0 := Set.mem_singleton_iff.mp (hsub hz)
    simp [hz0]
  · simp [hz]

/-- By Gelfand's formula, for any `x ∈ Ring.jacobson A` and `δ > 0`, `‖x ^ t‖ ≤ δ ^ t` eventually. -/
private lemma exists_pow_norm_le_of_mem_jacobson {A : Type}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {x : A} (hx : x ∈ Ring.jacobson A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, T ≤ t → ‖x ^ t‖ ≤ δ ^ t := by
  have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius x
  rw [spectralRadius_eq_zero_of_mem_jacobson hx] at htend
  have hsmall : ∀ᶠ t : ℕ in Filter.atTop, ENNReal.ofReal (‖x ^ t‖ ^ (1 / (t : ℝ))) < ENNReal.ofReal δ :=
    htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨max T₀ 1, le_max_right T₀ 1, fun t ht => ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right T₀ 1).trans ht)
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr htpos
  have hlt_e := hT₀ t ((le_max_left T₀ 1).trans ht)
  have hlt : ‖x ^ t‖ ^ (1 / (t : ℝ)) < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mp hlt_e
  have hpow : (‖x ^ t‖ ^ (1 / (t : ℝ))) ^ (t : ℝ) ≤ δ ^ (t : ℝ) :=
    Real.rpow_le_rpow (by positivity) hlt.le htR.le
  rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel htR.ne', Real.rpow_one,
    Real.rpow_natCast] at hpow
  exact hpow

/-- Commuting `List.filter` factorization: if `x₀` commutes with every element of `l`, then
`l.prod = x₀ ^ (l.count x₀) * (l.filter (· ≠ x₀)).prod`. -/
private lemma list_prod_eq_pow_count_mul_filter {A : Type} [Monoid A] [DecidableEq A]
    (x₀ : A) (l : List A) (hcomm : ∀ y ∈ l, x₀ * y = y * x₀) :
    l.prod = x₀ ^ (l.count x₀) * (l.filter (fun y => decide (y ≠ x₀))).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hcomm_tl : ∀ y ∈ tl, x₀ * y = y * x₀ := fun y hy => hcomm y (List.mem_cons_of_mem a hy)
    have hcomm_a : x₀ * a = a * x₀ := hcomm a List.mem_cons_self
    have ih' := ih hcomm_tl
    rw [List.prod_cons, ih']
    by_cases hax : a = x₀
    · subst hax
      simp [pow_succ', mul_assoc]
    · have hcomm_pow : a * x₀ ^ (tl.count x₀) = x₀ ^ (tl.count x₀) * a :=
        (Commute.pow_left hcomm_a (tl.count x₀)).symm
      simp only [List.count_cons, beq_iff_eq, hax, ↓reduceIte, add_zero, List.filter_cons,
        decide_eq_true_eq, ne_eq, not_false_eq_true, List.prod_cons]
      rw [← mul_assoc, hcomm_pow, mul_assoc]

/-- Norm bound for a product of elements with norm `≤ M` (`1 ≤ M`). -/
private lemma list_prod_norm_le {A : Type} [NormedRing A]
    (M : ℝ) (hM : 1 ≤ M) (l : List A) (hl : ∀ y ∈ l, ‖y‖ ≤ M) :
    ‖l.prod‖ ≤ max 1 ‖(1 : A)‖ * M ^ l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha : ‖a‖ ≤ M := hl a List.mem_cons_self
    have htl := ih fun y hy => hl y (List.mem_cons_of_mem a hy)
    rw [List.prod_cons, List.length_cons, pow_succ']
    calc
      ‖a * tl.prod‖ ≤ ‖a‖ * ‖tl.prod‖ := norm_mul_le _ _
      _ ≤ M * (max 1 ‖(1 : A)‖ * M ^ tl.length) :=
        mul_le_mul ha htl (norm_nonneg _) (by linarith)
      _ = max 1 ‖(1 : A)‖ * (M * M ^ tl.length) := by ring

end OMA.P_dales_zelazko_comm_st

theorem OMA.solution : OMA.R_dales_zelazko_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro A _ _ _ S hS hcomm ε hε
  by_cases hSne : S.Nonempty
  swap
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    refine ⟨1, Nat.zero_lt_one, fun l hl hlen => ?_⟩
    cases l with
    | nil => simp at hlen
    | cons a _ =>
      have : a ∈ S := hl a List.mem_cons_self
      rw [hSe] at this
      exact absurd this (Finset.notMem_empty a)
  let m : ℕ := S.card
  have hm : 0 < m := hSne.card_pos
  let C₁ : ℝ := max 1 ‖(1 : A)‖
  have hC₁ : 1 ≤ C₁ := le_max_left _ _
  let M : ℝ := max 1 (S.sup' hSne fun x => ‖x‖)
  have hM : 1 ≤ M := le_max_left _ _
  have hM_bound : ∀ x ∈ S, ‖x‖ ≤ M := fun x hx =>
    (Finset.le_sup' (f := fun y => ‖y‖) hx).trans (le_max_right _ _)
  let η : ℝ := min 1 (ε / (2 * M))
  have hηpos : 0 < η := lt_min zero_lt_one (by positivity)
  have hηle1 : η ≤ 1 := min_le_left _ _
  have hηM : η * M ≤ ε / 2 := by
    have h1 : η ≤ ε / (2 * M) := min_le_right _ _
    calc η * M ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε / 2 := by field_simp [(show (0 : ℝ) < M by linarith).ne']
  let δ : ℝ := η ^ m
  have hδpos : 0 < δ := pow_pos hηpos m
  have hT_ex : ∀ x : S, ∃ T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, T ≤ t → ‖(x : A) ^ t‖ ≤ δ ^ t :=
    fun x => OMA.P_dales_zelazko_comm_st.exists_pow_norm_le_of_mem_jacobson (hS x.2) hδpos
  choose Tx hTx1 hTx using hT_ex
  let T : ℕ := max 1 (S.attach.sup' (Finset.attach_nonempty_iff.mpr hSne) Tx)
  have hT_ge : ∀ x : S, Tx x ≤ T := fun x =>
    (Finset.le_sup' Tx (Finset.mem_attach S x)).trans (le_max_right _ _)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt C₁
  let K : ℕ := max T K₀
  have hKT : T ≤ K := le_max_left _ _
  have hKpos : 0 < K := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hKT
  let N : ℕ := m * K
  have hNpos : 0 < N := Nat.mul_pos hm hKpos
  have hC₁_le_2N : C₁ ≤ (2 : ℝ) ^ N := by
    have h1 : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      have : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ N := by
      have hKN : K ≤ N := Nat.le_mul_of_pos_left K hm
      exact pow_le_pow_right₀ (by norm_num) hKN
    have hK0K : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right T K₀
    linarith
  refine ⟨N, hNpos, fun l hl hlen => ?_⟩
  -- Pigeonhole: some x₀ ∈ S appears at least K times in l!
  have hsum_count : ∑ x ∈ S, l.count x = l.length := by
    clear hlen
    induction l with
    | nil => simp
    | cons a tl ih =>
      have haS : a ∈ S := hl a List.mem_cons_self
      have htl := ih fun y hy => hl y (List.mem_cons_of_mem a hy)
      simp only [List.count_cons, List.length_cons, beq_iff_eq]
      rw [Finset.sum_add_distrib, htl]
      have h1 : (∑ x ∈ S, if x = a then 1 else 0) = 1 := by
        rw [Finset.sum_ite_eq' S a (fun _ => (1 : ℕ)), if_pos haS]
      have h2 : (∑ x ∈ S, if a = x then 1 else 0) = 1 := by
        simpa [eq_comm] using h1
      omega
  have hpigeon : ∃ x₀ ∈ S, K ≤ l.count x₀ := by
    by_contra hall
    push Not at hall
    have hlt : ∑ x ∈ S, l.count x < ∑ _x ∈ S, K :=
      Finset.sum_lt_sum_of_nonempty hSne hall
    rw [hsum_count, hlen, Finset.sum_const, smul_eq_mul] at hlt
    exact (lt_irrefl N) hlt
  obtain ⟨x₀, hx₀S, hcount⟩ := hpigeon
  have hfac := OMA.P_dales_zelazko_comm_st.list_prod_eq_pow_count_mul_filter x₀ l
    (fun y hy => hcomm x₀ hx₀S y (hl y hy))
  let l' : List A := l.filter (fun y => decide (y ≠ x₀))
  have hl'_norm : ‖l'.prod‖ ≤ C₁ * M ^ N := by
    have h1 := OMA.P_dales_zelazko_comm_st.list_prod_norm_le M hM l'
      (fun y hy => hM_bound y (hl y (List.mem_of_mem_filter hy)))
    have hlen_le : l'.length ≤ N := hlen ▸ List.length_filter_le _ l
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hlen_le) (by positivity))
  have hx₀_pow : ‖x₀ ^ l.count x₀‖ ≤ η ^ N := by
    have ht_ge : Tx ⟨x₀, hx₀S⟩ ≤ l.count x₀ := ((hT_ge ⟨x₀, hx₀S⟩).trans hKT).trans hcount
    have h1 : ‖x₀ ^ l.count x₀‖ ≤ δ ^ l.count x₀ := hTx ⟨x₀, hx₀S⟩ (l.count x₀) ht_ge
    have h2 : δ ^ l.count x₀ = η ^ (m * l.count x₀) := by dsimp only [δ]; rw [← pow_mul]
    have hN_le : N ≤ m * l.count x₀ := Nat.mul_le_mul_left m hcount
    have h3 : η ^ (m * l.count x₀) ≤ η ^ N := pow_le_pow_of_le_one hηpos.le hηle1 hN_le
    exact h1.trans (h2 ▸ h3)
  rw [hfac]
  calc
    ‖x₀ ^ l.count x₀ * l'.prod‖ ≤ ‖x₀ ^ l.count x₀‖ * ‖l'.prod‖ := norm_mul_le _ _
    _ ≤ η ^ N * (C₁ * M ^ N) := mul_le_mul hx₀_pow hl'_norm (norm_nonneg _) (by positivity)
    _ = C₁ * (η * M) ^ N := by rw [mul_pow]; ring
    _ ≤ (2 : ℝ) ^ N * (ε / 2) ^ N :=
      mul_le_mul hC₁_le_2N (pow_le_pow_left₀ (by positivity) hηM N) (by positivity) (by positivity)
    _ = ε ^ N := by rw [← mul_pow]; ring
