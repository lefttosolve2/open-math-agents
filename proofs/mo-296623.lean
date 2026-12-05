import OMAStatements.S_mo_296623
import Mathlib

/-!
The statistic rankKS lies in [0, 1] and equals 1 at the identity permutation. maxKS is at most x
exactly when 0 ≤ x and every coordinate has rankKS at most x, so the filter is a product set
(or empty when x < 0), which gives the power formula. For the limit, the ratio q is 1 when
x ≥ 1 and lies in [0, 1) when x < 1 (the identity permutation is missing), so q ^ n tends to 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_296623.main := by
  intro a b ha hb
  have hr0 : ∀ π, 0 ≤ OMA.S_mo_296623.rankKS a b π := by
    intro π
    unfold OMA.S_mo_296623.rankKS
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ 0))
    exact abs_nonneg _
  have key : ∀ u v : ℕ, u ≤ a → v ≤ b → |(u : ℝ) / a - (v : ℝ) / b| ≤ 1 := by
    intro u v hu hv
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have u1 : (u : ℝ) / a ≤ 1 := (div_le_one ha').mpr (by exact_mod_cast hu)
    have v1 : (v : ℝ) / b ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast hv)
    have u0 : 0 ≤ (u : ℝ) / a := by positivity
    have v0 : 0 ≤ (v : ℝ) / b := by positivity
    rw [abs_le]
    constructor <;> linarith
  have hr1 : ∀ π, OMA.S_mo_296623.rankKS a b π ≤ 1 := by
    intro π
    unfold OMA.S_mo_296623.rankKS
    refine Finset.sup'_le _ _ (fun k _ => ?_)
    exact key _ _ ((Finset.card_le_univ _).trans (Fintype.card_fin a).le)
      ((Finset.card_le_univ _).trans (Fintype.card_fin b).le)
  have hid : 1 ≤ OMA.S_mo_296623.rankKS a b 1 := by
    unfold OMA.S_mo_296623.rankKS
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (⟨a, by omega⟩ : Fin (a+b+1))))
    have e1 : (Finset.univ.filter fun i : Fin a =>
        ((1 : Equiv.Perm (Fin (a+b))) (i.castAdd b)).val < a) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro i _
      simp
    have e2 : (Finset.univ.filter fun j : Fin b =>
        ((1 : Equiv.Perm (Fin (a+b))) (j.natAdd a)).val < a) = ∅ := by
      apply Finset.filter_false_of_mem
      intro j _
      simp
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    rw [e1, e2, Finset.card_univ, Fintype.card_fin, Finset.card_empty, div_self ha0]
    norm_num
  have hmax : ∀ n (ω : Fin n → Equiv.Perm (Fin (a+b))) (x : ℝ),
      OMA.S_mo_296623.maxKS a b n ω ≤ x ↔
        (0 ≤ x ∧ ∀ i, OMA.S_mo_296623.rankKS a b (ω i) ≤ x) := by
    intro n ω x
    unfold OMA.S_mo_296623.maxKS
    rw [Finset.sup'_le_iff]
    constructor
    · intro h
      refine ⟨?_, fun j => ?_⟩
      · have := h (Fin.last n) (Finset.mem_univ _)
        rw [dif_neg (by simp)] at this
        exact this
      · have := h j.castSucc (Finset.mem_univ _)
        rw [dif_pos (by simp)] at this
        exact this
    · rintro ⟨h0, h⟩ i _
      split_ifs with hi
      · exact h _
      · exact h0
  have part1 : ∀ n : ℕ, 0 < n → ∀ x : ℝ,
      ((Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) =>
        OMA.S_mo_296623.maxKS a b n ω ≤ x).card : ℝ) /
        Fintype.card (Fin n → Equiv.Perm (Fin (a+b))) =
      (((Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) =>
        OMA.S_mo_296623.rankKS a b π ≤ x).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin (a+b)))) ^ n := by
    intro n hn x
    by_cases hx : 0 ≤ x
    · have e : (Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) =>
          OMA.S_mo_296623.maxKS a b n ω ≤ x) =
          Fintype.piFinset (fun _ : Fin n => Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) =>
            OMA.S_mo_296623.rankKS a b π ≤ x) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, hmax, hx]
      rw [e, Fintype.card_piFinset, Fintype.card_pi, Finset.prod_const, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, div_pow]
    · have e1 : (Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) =>
          OMA.S_mo_296623.maxKS a b n ω ≤ x) = ∅ := by
        apply Finset.filter_false_of_mem
        intro ω _ h
        exact hx ((hmax n ω x).mp h).1
      have e2 : (Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) =>
          OMA.S_mo_296623.rankKS a b π ≤ x) = ∅ := by
        apply Finset.filter_false_of_mem
        intro π _ h
        exact hx ((hr0 π).trans h)
      rw [e1, e2, Finset.card_empty, Finset.card_empty, Nat.cast_zero, zero_div, zero_div, zero_pow hn.ne']
  refine ⟨part1, fun x => ?_⟩
  have hev : (fun n : ℕ => (((Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) =>
        OMA.S_mo_296623.rankKS a b π ≤ x).card : ℝ) /
        Fintype.card (Equiv.Perm (Fin (a+b)))) ^ n) =ᶠ[Filter.atTop]
      (fun n : ℕ => ((Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) =>
        OMA.S_mo_296623.maxKS a b n ω ≤ x).card : ℝ) /
        Fintype.card (Fin n → Equiv.Perm (Fin (a+b)))) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn => (part1 n hn x).symm⟩
  refine Filter.Tendsto.congr' hev ?_
  have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (a+b))) := by
    exact_mod_cast Fintype.card_pos
  split_ifs with hx
  · apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    rw [div_lt_one hpos]
    have hlt : (Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) =>
        OMA.S_mo_296623.rankKS a b π ≤ x).card < Fintype.card (Equiv.Perm (Fin (a+b))) := by
      rw [← Finset.card_univ]
      apply Finset.card_lt_card
      rw [Finset.filter_ssubset]
      exact ⟨1, Finset.mem_univ _, fun h => by linarith [hid]⟩
    exact_mod_cast hlt
  · have e : (Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) =>
        OMA.S_mo_296623.rankKS a b π ≤ x) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro π _
      exact (hr1 π).trans (not_lt.mp hx)
    rw [e, Finset.card_univ, div_self hpos.ne']
    simp only [one_pow]
    exact tendsto_const_nhds
