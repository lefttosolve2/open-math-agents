import OMAReductions.R_mo_264127_R3
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries

-- Step mo-264127.R3.H1
-- Resolvent of a finite contact process and its identification with moments of `prob R i j t`.

namespace MO264127_H1

open OMA.S_mo_264127 MeasureTheory Set Filter Finset
open scoped Topology Classical

section Combinatorics

variable {A : Type} [Fintype A]

private noncomputable def rateNat (R : A → A → Prop) (U : Finset A) (v : A) : ℕ :=
  (U.filter fun u => R u v).card

private noncomputable def rateQ (R : A → A → Prop) (U : Finset A) (v : A) : ℚ :=
  ((U.filter fun u => R u v).card : ℚ)

private noncomputable def solveL (R : A → A → Prop) (j : A) (k : ℕ) (U : Finset A) : ℚ :=
  if j ∈ U then 1 / ((k : ℚ) + 2)
  else
    (∑ v ∈ (Finset.univ \ U).attach, rateQ R U v.1 * solveL R j k (insert v.1 U)) /
      (((k : ℚ) + 2) + ∑ v ∈ Finset.univ \ U, rateQ R U v)
termination_by (Finset.univ \ U).card
decreasing_by
  have hv : v.1 ∈ Finset.univ \ U := v.2
  have hsub : Finset.univ \ insert v.1 U ⊂ Finset.univ \ U := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _), fun heq => ?_⟩
    have h1 : v.1 ∈ Finset.univ \ insert v.1 U := by rw [heq]; exact hv
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self _ _)
  exact Finset.card_lt_card hsub

private lemma denom_pos_rat (R : A → A → Prop) (k : ℕ) (U : Finset A) :
    (0 : ℚ) < ((k : ℚ) + 2) + ∑ v ∈ Finset.univ \ U, rateQ R U v := by
  have hsum : (0 : ℚ) ≤ ∑ v ∈ Finset.univ \ U, rateQ R U v :=
    Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hk : (0 : ℚ) < (k : ℚ) + 2 := by positivity
  linarith

private lemma solveL_spec (R : A → A → Prop) (j : A) (k : ℕ) (U : Finset A) :
    if j ∈ U then solveL R j k U = 1 / ((k : ℚ) + 2)
    else
      (((k : ℚ) + 2) + ∑ v ∈ Finset.univ \ U, rateQ R U v) * solveL R j k U =
        ∑ v ∈ Finset.univ \ U, rateQ R U v * solveL R j k (insert v U) := by
  by_cases hj : j ∈ U
  · simp only [if_pos hj]
    rw [solveL, if_pos hj]
  · simp only [if_neg hj]
    rw [solveL, if_neg hj]
    have hpos : (((k : ℚ) + 2) + ∑ v ∈ Finset.univ \ U, rateQ R U v) ≠ 0 :=
      (denom_pos_rat R k U).ne'
    rw [mul_div_cancel₀ _ hpos]
    exact Finset.sum_attach (Finset.univ \ U) (fun v => rateQ R U v * solveL R j k (insert v U))

private lemma table_unique_real (R : A → A → Prop) (j : A) (k : ℕ) (F : Finset A → ℝ)
    (hF : ∀ U : Finset A,
      if j ∈ U then F U = 1 / ((k : ℝ) + 2)
      else
        (((k : ℝ) + 2) + ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ)) * F U =
          ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) * F (insert v U)) :
    ∀ U : Finset A, F U = (solveL R j k U : ℝ) := by
  intro U
  suffices h : ∀ m : ℕ, ∀ U : Finset A, (Finset.univ \ U).card = m → F U = (solveL R j k U : ℝ) from
    h _ U rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hm
    have hspecL := solveL_spec R j k U
    have hspecF := hF U
    by_cases hj : j ∈ U
    · simp only [if_pos hj] at hspecL hspecF
      rw [hspecF, hspecL]
      push_cast
      rfl
    · simp only [if_neg hj] at hspecL hspecF
      have hLcast :
          (((k : ℝ) + 2) + ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ)) * (solveL R j k U : ℝ) =
            ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) * (solveL R j k (insert v U) : ℝ) := by
        have hc := congrArg (fun q : ℚ => (q : ℝ)) hspecL
        simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_add] using hc
      have hrhs :
          ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) * F (insert v U) =
            ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) * (solveL R j k (insert v U) : ℝ) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hlt : (Finset.univ \ insert v U).card < m := by
          rw [← hm]
          have hsub : Finset.univ \ insert v U ⊂ Finset.univ \ U := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _), fun heq => ?_⟩
            have h1 : v ∈ Finset.univ \ insert v U := by rw [heq]; exact hv
            exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self _ _)
          exact Finset.card_lt_card hsub
        rw [ih _ hlt (insert v U) rfl]
      have hDpos : (0 : ℝ) < ((k : ℝ) + 2) + ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) := by
        have h1 : (0 : ℝ) < ((((k : ℚ) + 2) + ∑ v ∈ Finset.univ \ U, rateQ R U v : ℚ) : ℝ) :=
          Rat.cast_pos.mpr (denom_pos_rat R k U)
        simpa [Rat.cast_sum, Rat.cast_add] using h1
      exact mul_left_cancel₀ hDpos.ne' (hspecF.trans (hrhs.trans hLcast.symm))

/-- Set-based contact-word reachability from an arbitrary initially infected set `U`. -/
private def hitSet (R : A → A → Prop) (U : Finset A) (j : A) :
    (m : ℕ) → (Fin m → A × A) → Prop
  | 0, _ => j ∈ U
  | m + 1, w =>
      if (w 0).1 ∈ U ∧ R (w 0).1 (w 0).2 then
        hitSet R (insert (w 0).2 U) j m (Fin.tail w)
      else
        hitSet R U j m (Fin.tail w)

omit [Fintype A] in
private lemma hitSet_iff_exists_hit (R : A → A → Prop) (j : A) :
    ∀ (m : ℕ) (U : Finset A) (w : Fin m → A × A),
      hitSet R U j m w ↔ ∃ x ∈ U, hit R x j m w := by
  intro m
  induction m with
  | zero =>
    intro U w
    simp [hitSet, hit]
  | succ m ih =>
    intro U w
    simp only [hitSet, hit]
    by_cases hact : (w 0).1 ∈ U ∧ R (w 0).1 (w 0).2
    · rw [if_pos hact, ih (insert (w 0).2 U) (Fin.tail w)]
      constructor
      · rintro ⟨x, hx, hhit⟩
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact ⟨(w 0).1, hact.1, Or.inr ⟨rfl, hact.2, hhit⟩⟩
        · exact ⟨x, hxU, Or.inl hhit⟩
      · rintro ⟨x, hxU, hhit | ⟨rfl, _, hhit⟩⟩
        · exact ⟨x, Finset.mem_insert_of_mem hxU, hhit⟩
        · exact ⟨(w 0).2, Finset.mem_insert_self _ _, hhit⟩
    · rw [if_neg hact, ih U (Fin.tail w)]
      constructor
      · rintro ⟨x, hxU, hhit⟩
        exact ⟨x, hxU, Or.inl hhit⟩
      · rintro ⟨x, hxU, hhit | ⟨rfl, hR, _⟩⟩
        · exact ⟨x, hxU, hhit⟩
        · exact absurd ⟨hxU, hR⟩ hact

omit [Fintype A] in
private lemma hitSet_singleton (R : A → A → Prop) (i j : A) (m : ℕ) (w : Fin m → A × A) :
    hitSet R {i} j m w ↔ hit R i j m w := by
  rw [hitSet_iff_exists_hit]
  simp

omit [Fintype A] in
private lemma hitSet_of_mem (R : A → A → Prop) (j : A) :
    ∀ (m : ℕ) (U : Finset A), j ∈ U → ∀ (w : Fin m → A × A), hitSet R U j m w := by
  intro m
  induction m with
  | zero => intro U hj _; exact hj
  | succ m ih =>
    intro U hj w
    simp only [hitSet]
    split_ifs
    · exact ih _ (Finset.mem_insert_of_mem hj) _
    · exact ih _ hj _

private noncomputable def succSet (R : A → A → Prop) (U : Finset A) (j : A) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin m → A × A => hitSet R U j m w).card

private lemma succSet_singleton (R : A → A → Prop) (i j : A) (m : ℕ) :
    succSet R {i} j m = successes R i j m := by
  unfold succSet successes
  congr 1
  ext w
  simp [hitSet_singleton]

private lemma card_words (m : ℕ) :
    Fintype.card (Fin m → A × A) = (Fintype.card A ^ 2) ^ m := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, sq]

private lemma succSet_le (R : A → A → Prop) (U : Finset A) (j : A) (m : ℕ) :
    succSet R U j m ≤ (Fintype.card A ^ 2) ^ m := by
  unfold succSet
  calc (Finset.univ.filter fun w : Fin m → A × A => hitSet R U j m w).card
      ≤ (Finset.univ : Finset (Fin m → A × A)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = (Fintype.card A ^ 2) ^ m := by rw [Finset.card_univ, card_words]

private lemma succSet_of_mem (R : A → A → Prop) (U : Finset A) (j : A) (hj : j ∈ U) (m : ℕ) :
    succSet R U j m = (Fintype.card A ^ 2) ^ m := by
  unfold succSet
  have heq : (Finset.univ.filter fun w : Fin m → A × A => hitSet R U j m w) = Finset.univ := by
    ext w
    simp [hitSet_of_mem R j m U hj w]
  rw [heq, Finset.card_univ, card_words]

private lemma succSet_zero_of_notMem (R : A → A → Prop) (U : Finset A) (j : A) (hj : j ∉ U) :
    succSet R U j 0 = 0 := by
  unfold succSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _
  exact hj

private lemma succSet_succ_sum (R : A → A → Prop) (U : Finset A) (j : A) (m : ℕ) :
    succSet R U j (m + 1) =
      ∑ p : A × A, succSet R (if p.1 ∈ U ∧ R p.1 p.2 then insert p.2 U else U) j m := by
  let e : (A × A) × (Fin m → A × A) ≃ (Fin (m + 1) → A × A) :=
    Fin.consEquiv (fun _ : Fin (m + 1) => A × A)
  have he0 : ∀ p w', e (p, w') 0 = p := fun p w' => by simp [e]
  have het : ∀ p w', Fin.tail (e (p, w')) = w' := fun p w' => by
    funext i; simp [e, Fin.tail]
  unfold succSet
  have hbij :
      (Finset.univ.filter fun w : Fin (m + 1) → A × A => hitSet R U j (m + 1) w).card =
      (Finset.univ.filter fun pw : (A × A) × (Fin m → A × A) =>
        hitSet R (if pw.1.1 ∈ U ∧ R pw.1.1 pw.1.2 then insert pw.1.2 U else U) j m pw.2).card := by
    refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
    · intro w hw
      have hhit := (Finset.mem_filter.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hweq : e (e.symm w) = w := e.apply_symm_apply w
      rw [← hweq] at hhit
      have h0 : (e (e.symm w)) 0 = (e.symm w).1 := he0 _ _
      have ht : Fin.tail (e (e.symm w)) = (e.symm w).2 := het _ _
      simp only [hitSet, h0, ht] at hhit
      split_ifs at hhit ⊢ <;> exact hhit
    · intro w1 _ w2 _ h; exact e.symm.injective h
    · intro pw hpw
      refine ⟨e pw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply pw⟩
      have hhit := (Finset.mem_filter.mp hpw).2
      simp only [hitSet, he0, het]
      split_ifs at hhit ⊢ <;> exact hhit
  rw [hbij]
  have hprod :
      (Finset.univ.filter fun pw : (A × A) × (Fin m → A × A) =>
        hitSet R (if pw.1.1 ∈ U ∧ R pw.1.1 pw.1.2 then insert pw.1.2 U else U) j m pw.2) =
      (Finset.univ.sigma (fun p : A × A =>
        Finset.univ.filter fun w' : Fin m → A × A =>
          hitSet R (if p.1 ∈ U ∧ R p.1 p.2 then insert p.2 U else U) j m w')).map
        ⟨fun x => (x.1, x.2), fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by cases h; rfl⟩ := by
    ext ⟨p, w'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
    constructor
    · intro h
      exact ⟨⟨p, w'⟩, h, rfl⟩
    · rintro ⟨⟨p1, w1⟩, h, heq⟩
      cases heq
      exact h
  rw [hprod, Finset.card_map, Finset.card_sigma]

private lemma succSet_recurrence_real (R : A → A → Prop) (U : Finset A) (j : A) (m : ℕ) :
    (succSet R U j (m + 1) : ℝ) +
        (∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ)) * (succSet R U j m : ℝ) =
      ((Fintype.card A : ℝ) ^ 2) * (succSet R U j m : ℝ) +
        ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) * (succSet R (insert v U) j m : ℝ) := by
  let Cross : Finset (A × A) := Finset.univ.filter fun p => p.1 ∈ U ∧ R p.1 p.2 ∧ p.2 ∉ U
  let Stay : Finset (A × A) := Finset.univ \ Cross
  have hdisj : Disjoint Cross Stay := Finset.disjoint_sdiff
  have hunion : Cross ∪ Stay = Finset.univ := by ext p; simp [Stay]
  have hStay_sum :
      ∑ p ∈ Stay, succSet R (if p.1 ∈ U ∧ R p.1 p.2 then insert p.2 U else U) j m =
        Stay.card * succSet R U j m := by
    calc ∑ p ∈ Stay, succSet R (if p.1 ∈ U ∧ R p.1 p.2 then insert p.2 U else U) j m
        = ∑ _p ∈ Stay, succSet R U j m := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hnotC : ¬ (p.1 ∈ U ∧ R p.1 p.2 ∧ p.2 ∉ U) := by
              intro h; exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            by_cases hact : p.1 ∈ U ∧ R p.1 p.2
            · have hp2 : p.2 ∈ U := by by_contra h; exact hnotC ⟨hact.1, hact.2, h⟩
              rw [if_pos hact, Finset.insert_eq_of_mem hp2]
            · rw [if_neg hact]
      _ = Stay.card * succSet R U j m := by simp
  have hCross_eq : Cross = (Finset.univ \ U).biUnion fun v =>
      (U.filter fun u => R u v).image fun u => (u, v) := by
    ext ⟨u, v⟩
    simp only [Cross, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨huU, hR, hvU⟩
      exact ⟨v, hvU, u, ⟨huU, hR⟩, rfl⟩
    · rintro ⟨v', hv', u', ⟨hu', hR⟩, heq⟩
      cases heq
      exact ⟨hu', hR, hv'⟩
  have hCross_disj : Set.PairwiseDisjoint (↑(Finset.univ \ U) : Set A)
      (fun v => (U.filter fun u => R u v).image fun u => (u, v)) := by
    intro v1 _ v2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨u2, _, heq⟩ := Finset.mem_image.mp hp2
    exact hne (congrArg Prod.snd heq).symm
  have hCross_card : Cross.card = ∑ v ∈ Finset.univ \ U, rateNat R U v := by
    rw [hCross_eq, Finset.card_biUnion hCross_disj]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_image_of_injective _ (fun u1 u2 h => congrArg Prod.fst h)]
    rfl
  have hCross_sum :
      ∑ p ∈ Cross, succSet R (if p.1 ∈ U ∧ R p.1 p.2 then insert p.2 U else U) j m =
        ∑ v ∈ Finset.univ \ U, rateNat R U v * succSet R (insert v U) j m := by
    rw [hCross_eq, Finset.sum_biUnion hCross_disj]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_image (fun u1 _ u2 _ h => congrArg Prod.fst h)]
    calc ∑ u ∈ U.filter fun u => R u v,
            succSet R (if u ∈ U ∧ R u v then insert v U else U) j m
        = ∑ _u ∈ U.filter fun u => R u v, succSet R (insert v U) j m := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hact := Finset.mem_filter.mp hu
            rw [if_pos hact]
      _ = rateNat R U v * succSet R (insert v U) j m := by simp [rateNat]
  have hcard_tot : Cross.card + Stay.card = Fintype.card A ^ 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod, sq]
  have hnat :
      succSet R U j (m + 1) + (∑ v ∈ Finset.univ \ U, rateNat R U v) * succSet R U j m =
        Fintype.card A ^ 2 * succSet R U j m +
          ∑ v ∈ Finset.univ \ U, rateNat R U v * succSet R (insert v U) j m := by
    rw [succSet_succ_sum, ← hunion, Finset.sum_union hdisj, hCross_sum, hStay_sum, ← hCross_card]
    have hmul : (Cross.card + Stay.card) * succSet R U j m = Fintype.card A ^ 2 * succSet R U j m := by
      rw [hcard_tot]
    linarith [Nat.add_mul Cross.card Stay.card (succSet R U j m)]
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow] at hcast
  have hr : ∀ v : A, (rateQ R U v : ℝ) = (rateNat R U v : ℝ) := fun v => by
    simp [rateQ, rateNat]
  simpa only [hr] using hcast

end Combinatorics

section LaplaceSeries

variable {A : Type} [Fintype A]

private noncomputable def Iseries (R : A → A → Prop) (j : A) (k : ℕ) (U : Finset A) : ℝ :=
  ∑' m : ℕ, (succSet R U j m : ℝ) / ((Fintype.card A : ℝ) ^ 2 + ((k : ℝ) + 2)) ^ (m + 1)

private lemma lam_pos (k : ℕ) : (0 : ℝ) < (Fintype.card A : ℝ) ^ 2 + ((k : ℝ) + 2) := by
  positivity

private lemma ratio_lt_one (k : ℕ) :
    (Fintype.card A : ℝ) ^ 2 / ((Fintype.card A : ℝ) ^ 2 + ((k : ℝ) + 2)) < 1 := by
  rw [div_lt_one (lam_pos (A := A) k)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma Iseries_summable (R : A → A → Prop) (j : A) (k : ℕ) (U : Finset A) :
    Summable fun m : ℕ =>
      (succSet R U j m : ℝ) / ((Fintype.card A : ℝ) ^ 2 + ((k : ℝ) + 2)) ^ (m + 1) := by
  set lam : ℝ := (Fintype.card A : ℝ) ^ 2 + ((k : ℝ) + 2)
  have hlam : 0 < lam := lam_pos (A := A) k
  have hgeo : Summable fun m : ℕ => (1 / lam) * ((Fintype.card A : ℝ) ^ 2 / lam) ^ m :=
    (summable_geometric_of_lt_one (by positivity) (ratio_lt_one (A := A) k)).mul_left (1 / lam)
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hgeo
  have hle : (succSet R U j m : ℝ) ≤ ((Fintype.card A : ℝ) ^ 2) ^ m := by
    exact_mod_cast succSet_le R U j m
  rw [pow_succ', div_pow]
  calc (succSet R U j m : ℝ) / (lam * lam ^ m)
      ≤ ((Fintype.card A : ℝ) ^ 2) ^ m / (lam * lam ^ m) :=
        div_le_div_of_nonneg_right hle (by positivity)
    _ = (1 / lam) * (((Fintype.card A : ℝ) ^ 2) ^ m / lam ^ m) := by ring

private lemma Iseries_eq_solveL (R : A → A → Prop) (j : A) (k : ℕ) :
    ∀ U : Finset A, Iseries R j k U = (solveL R j k U : ℝ) := by
  apply table_unique_real R j k (Iseries R j k)
  intro U
  set N2 : ℝ := (Fintype.card A : ℝ) ^ 2
  set lam : ℝ := N2 + ((k : ℝ) + 2)
  have hlam : 0 < lam := lam_pos (A := A) k
  by_cases hj : j ∈ U
  · rw [if_pos hj]
    unfold Iseries
    have hterm : ∀ m : ℕ, (succSet R U j m : ℝ) / lam ^ (m + 1) =
        (1 / lam) * (N2 / lam) ^ m := fun m => by
      have hsm : (succSet R U j m : ℝ) = N2 ^ m := by
        dsimp only [N2]
        exact_mod_cast succSet_of_mem R U j hj m
      rw [hsm, pow_succ', div_pow]
      ring
    change (∑' m : ℕ, (succSet R U j m : ℝ) / lam ^ (m + 1)) = 1 / ((k : ℝ) + 2)
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (ratio_lt_one (A := A) k)]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hsub : 1 - N2 / lam = ((k : ℝ) + 2) / lam := by
      have hlam_ne : lam ≠ 0 := hlam.ne'
      field_simp [hlam_ne]
      dsimp only [lam]
      ring
    rw [hsub]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp [hlam_ne, hk2]
  · rw [if_neg hj]
    have hsumU := Iseries_summable R j k U
    have hshift : lam * Iseries R j k U = ∑' m : ℕ, (succSet R U j (m + 1) : ℝ) / lam ^ (m + 1) := by
      unfold Iseries
      rw [← tsum_mul_left]
      have h0 : lam * ((succSet R U j 0 : ℝ) / lam ^ (0 + 1)) = 0 := by
        rw [succSet_zero_of_notMem R U j hj]
        simp
      rw [(hsumU.mul_left lam).tsum_eq_zero_add, h0, zero_add]
      congr 1; ext m
      dsimp only [lam, N2] at hlam ⊢
      field_simp [hlam.ne']
      ring
    have hsum_succ : Summable fun m : ℕ => (succSet R U j (m + 1) : ℝ) / lam ^ (m + 1) := by
      have h1 : Summable fun m : ℕ => lam * ((succSet R U j (m + 1) : ℝ) / lam ^ (m + 1 + 1)) :=
        (hsumU.mul_left lam).comp_injective Nat.succ_injective
      refine h1.congr fun m => ?_
      dsimp only [lam, N2] at hlam ⊢
      field_simp [hlam.ne']
      ring
    have hsum_fin : Summable fun m : ℕ =>
        ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) *
          ((succSet R (insert v U) j m : ℝ) / lam ^ (m + 1)) :=
      summable_sum fun v _ => (Iseries_summable R j k (insert v U)).mul_left _
    have hpt : ∀ m : ℕ,
        (succSet R U j (m + 1) : ℝ) / lam ^ (m + 1) +
            (∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ)) *
              ((succSet R U j m : ℝ) / lam ^ (m + 1)) =
          N2 * ((succSet R U j m : ℝ) / lam ^ (m + 1)) +
            ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) *
              ((succSet R (insert v U) j m : ℝ) / lam ^ (m + 1)) := fun m => by
      have hrec := succSet_recurrence_real R U j m
      have hden : lam ^ (m + 1) ≠ 0 := pow_ne_zero _ hlam.ne'
      have hdiv := congrArg (fun x : ℝ => x / lam ^ (m + 1)) hrec
      simp only [add_div, Finset.sum_div] at hdiv
      have hl : (∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ)) * (succSet R U j m : ℝ) / lam ^ (m + 1) =
          (∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ)) * ((succSet R U j m : ℝ) / lam ^ (m + 1)) := by ring
      have hr1 : N2 * (succSet R U j m : ℝ) / lam ^ (m + 1) =
          N2 * ((succSet R U j m : ℝ) / lam ^ (m + 1)) := by ring
      have hr2 : ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) * (succSet R (insert v U) j m : ℝ) / lam ^ (m + 1) =
          ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) * ((succSet R (insert v U) j m : ℝ) / lam ^ (m + 1)) :=
        Finset.sum_congr rfl fun v _ => by ring
      rw [hl, hr1, hr2] at hdiv
      exact hdiv
    have htsum_eq :
        (∑' m : ℕ, ((succSet R U j (m + 1) : ℝ) / lam ^ (m + 1) +
            (∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ)) *
              ((succSet R U j m : ℝ) / lam ^ (m + 1)))) =
        (∑' m : ℕ, (N2 * ((succSet R U j m : ℝ) / lam ^ (m + 1)) +
            ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) *
              ((succSet R (insert v U) j m : ℝ) / lam ^ (m + 1)))) :=
      tsum_congr hpt
    rw [hsum_succ.tsum_add (hsumU.mul_left _), (hsumU.mul_left N2).tsum_add hsum_fin,
      tsum_mul_left, tsum_mul_left, ← hshift,
      Summable.tsum_finsetSum (fun v _ => (Iseries_summable R j k (insert v U)).mul_left _)] at htsum_eq
    have hrhs_eq :
        ∑ v ∈ Finset.univ \ U, (∑' m : ℕ, (rateQ R U v : ℝ) *
          ((succSet R (insert v U) j m : ℝ) / lam ^ (m + 1))) =
        ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) * Iseries R j k (insert v U) :=
      Finset.sum_congr rfl fun v _ => tsum_mul_left
    rw [hrhs_eq] at htsum_eq
    change lam * Iseries R j k U + (∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ)) * Iseries R j k U =
      N2 * Iseries R j k U + ∑ v ∈ Finset.univ \ U, (rateQ R U v : ℝ) * Iseries R j k (insert v U) at htsum_eq
    have hlam_eq : lam = N2 + ((k : ℝ) + 2) := rfl
    linarith

end LaplaceSeries

section Analysis

variable {A : Type} [Fintype A]

private lemma successes_le (R : A → A → Prop) (i j : A) (m : ℕ) :
    (successes R i j m : ℝ) ≤ ((Fintype.card A : ℝ) ^ 2) ^ m := by
  rw [← succSet_singleton R i j m]
  exact_mod_cast succSet_le R {i} j m

private lemma summable_prob_series (R : A → A → Prop) (i j : A) (t : ℝ) :
    Summable fun m : ℕ => (successes R i j m : ℝ) * t ^ m / (m.factorial : ℝ) := by
  have hmaj : Summable fun m : ℕ => ((Fintype.card A : ℝ) ^ 2 * |t|) ^ m / (m.factorial : ℝ) :=
    Real.summable_pow_div_factorial _
  refine Summable.of_norm_bounded hmaj fun m => ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast, mul_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (successes_le R i j m) (pow_nonneg (abs_nonneg t) m))
    (Nat.cast_nonneg _)

private lemma prob_nonneg_le_one (R : A → A → Prop) (i j : A) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ prob R i j t ∧ prob R i j t ≤ 1 := by
  unfold prob
  set N2 : ℝ := (Fintype.card A : ℝ) ^ 2
  have hexp_pos : 0 < Real.exp (-N2 * t) := Real.exp_pos _
  have hsum_nonneg : 0 ≤ ∑' m : ℕ, (successes R i j m : ℝ) * t ^ m / (m.factorial : ℝ) :=
    tsum_nonneg fun m => by positivity
  have hsum_le :
      (∑' m : ℕ, (successes R i j m : ℝ) * t ^ m / (m.factorial : ℝ)) ≤ Real.exp (N2 * t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    refine (summable_prob_series R i j t).tsum_le_tsum (fun m => ?_)
      (Real.summable_pow_div_factorial (N2 * t))
    rw [mul_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (successes_le R i j m) (pow_nonneg ht m))
      (Nat.cast_nonneg _)
  refine ⟨mul_nonneg hexp_pos.le hsum_nonneg, ?_⟩
  calc Real.exp (-N2 * t) * (∑' m : ℕ, (successes R i j m : ℝ) * t ^ m / (m.factorial : ℝ))
      ≤ Real.exp (-N2 * t) * Real.exp (N2 * t) :=
        mul_le_mul_of_nonneg_left hsum_le hexp_pos.le
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

private lemma continuous_prob (R : A → A → Prop) (i j : A) :
    Continuous (fun t : ℝ => prob R i j t) := by
  unfold prob
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
  rw [continuous_iff_continuousAt]
  intro t0
  let M : ℝ := |t0| + 1
  have hM : 0 < M := by positivity
  have hcontOn : ContinuousOn
      (fun t : ℝ => ∑' m : ℕ, (successes R i j m : ℝ) * t ^ m / (m.factorial : ℝ)) (Ioo (-M) M) := by
    refine continuousOn_tsum (u := fun m : ℕ => ((Fintype.card A : ℝ) ^ 2 * M) ^ m / (m.factorial : ℝ))
      (fun m => (continuous_const.mul (continuous_pow m) |>.div_const _).continuousOn)
      (Real.summable_pow_div_factorial _)
      (fun m t ht => ?_)
    have habs : |t| ≤ M := by
      rw [abs_le]
      exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast, mul_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (successes_le R i j m) (pow_le_pow_left₀ (abs_nonneg t) habs m)
        (pow_nonneg (abs_nonneg t) m) (by positivity))
      (Nat.cast_nonneg _)
  have ht0_mem : t0 ∈ Ioo (-M) M := by
    have h1 := neg_abs_le t0
    have h2 := le_abs_self t0
    exact ⟨by linarith, by linarith⟩
  exact hcontOn.continuousAt (isOpen_Ioo.mem_nhds ht0_mem)

private noncomputable def fAux (R : A → A → Prop) (i j : A) (x : ℝ) : ℝ :=
  if 0 < x then x * prob R i j (-Real.log x) else 0

private lemma fAux_exp (R : A → A → Prop) (i j : A) (t : ℝ) :
    fAux R i j (Real.exp (-t)) = Real.exp (-t) * prob R i j t := by
  unfold fAux
  rw [if_pos (Real.exp_pos (-t)), Real.log_exp, neg_neg]

private lemma continuousOn_fAux (R : A → A → Prop) (i j : A) :
    ContinuousOn (fAux R i j) (Icc 0 1) := by
  intro x hx
  by_cases hxpos : 0 < x
  · have hcont : ContinuousAt (fun y : ℝ => y * prob R i j (-Real.log y)) x :=
      continuousAt_id.mul
        ((continuous_prob R i j).continuousAt.comp (Real.continuousAt_log hxpos.ne').neg)
    have hev : fAux R i j =ᶠ[𝓝 x] fun y : ℝ => y * prob R i j (-Real.log y) := by
      filter_upwards [isOpen_Ioi.mem_nhds hxpos] with y hy
      simp [fAux, Set.mem_Ioi.mp hy]
    exact (hcont.congr hev.symm).continuousWithinAt
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hxpos) hx.1
    subst hx0
    rw [ContinuousWithinAt, show fAux R i j 0 = 0 by simp [fAux]]
    refine squeeze_zero_norm' (a := fun y : ℝ => y) ?_ continuousWithinAt_id
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.norm_eq_abs]
    by_cases hypos : 0 < y
    · have hlog : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hypos.le hy.2)
      obtain ⟨h0, h1⟩ := prob_nonneg_le_one R i j hlog
      rw [fAux, if_pos hypos, abs_of_nonneg (mul_nonneg hypos.le h0)]
      nlinarith
    · rw [fAux, if_neg hypos, abs_zero]
      exact hy.1

/-- Telescoping antiderivative for `(t^m / m!) * exp(-lam * t)`. -/
private noncomputable def antiExp (lam : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  -Real.exp (-lam * t) *
    ∑ r ∈ Finset.range (m + 1), t ^ r / ((r.factorial : ℝ) * lam ^ (m + 1 - r))

private lemma hasDerivAt_antiExp {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (t : ℝ) :
    HasDerivAt (antiExp lam m) ((t ^ m / (m.factorial : ℝ)) * Real.exp (-lam * t)) t := by
  let S : ℝ → ℝ := fun x =>
    ∑ r ∈ Finset.range (m + 1), x ^ r / ((r.factorial : ℝ) * lam ^ (m + 1 - r))
  let S' : ℝ → ℝ := fun x =>
    ∑ r ∈ Finset.range (m + 1),
      ((r : ℝ) * x ^ (r - 1)) / ((r.factorial : ℝ) * lam ^ (m + 1 - r))
  have hS : HasDerivAt S (S' t) t := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    exact (hasDerivAt_pow r t).div_const _
  have hE : HasDerivAt (fun x => -Real.exp (-lam * x)) (lam * Real.exp (-lam * t)) t := by
    have h1 : HasDerivAt (fun x => -lam * x) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have h2 : HasDerivAt (fun x => Real.exp (-lam * x)) (Real.exp (-lam * t) * (-lam)) t :=
      h1.exp
    have heq : -(Real.exp (-lam * t) * (-lam)) = lam * Real.exp (-lam * t) := by ring
    rw [← heq]
    exact h2.neg
  have hprod : HasDerivAt (antiExp lam m)
      (lam * Real.exp (-lam * t) * S t + (-Real.exp (-lam * t)) * S' t) t := hE.mul hS
  have hS'_eq : S' t = ∑ r ∈ Finset.range m, t ^ r / ((r.factorial : ℝ) * lam ^ (m - r)) := by
    dsimp only [S']
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrlt : r < m := Finset.mem_range.mp hr
    have hsub : m + 1 - (r + 1) = m - r := by omega
    rw [Nat.add_sub_cancel, hsub, Nat.factorial_succ, Nat.cast_mul]
    have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hr1]
  have hlamS : lam * S t =
      (∑ r ∈ Finset.range m, t ^ r / ((r.factorial : ℝ) * lam ^ (m - r))) +
        t ^ m / (m.factorial : ℝ) := by
    dsimp only [S]
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hrlt : r < m := Finset.mem_range.mp hr
      have hsub : m + 1 - r = (m - r) + 1 := by omega
      rw [hsub, pow_succ]
      field_simp [hlam.ne']
    · have hsub : m + 1 - m = 1 := by omega
      rw [hsub, pow_one]
      field_simp [hlam.ne']
  have hval : lam * Real.exp (-lam * t) * S t + (-Real.exp (-lam * t)) * S' t =
      (t ^ m / (m.factorial : ℝ)) * Real.exp (-lam * t) := by
    have hdiff : lam * S t - S' t = t ^ m / (m.factorial : ℝ) := by
      rw [hlamS, hS'_eq]; ring
    calc lam * Real.exp (-lam * t) * S t + (-Real.exp (-lam * t)) * S' t
        = (lam * S t - S' t) * Real.exp (-lam * t) := by ring
      _ = (t ^ m / (m.factorial : ℝ)) * Real.exp (-lam * t) := by rw [hdiff]
  rw [← hval]
  exact hprod

private lemma antiExp_zero {lam : ℝ} (_hlam : 0 < lam) (m : ℕ) :
    antiExp lam m 0 = -(1 / lam ^ (m + 1)) := by
  unfold antiExp
  rw [mul_zero, Real.exp_zero, Finset.sum_range_succ']
  have hzero : ∑ r ∈ Finset.range m,
      (0 : ℝ) ^ (r + 1) / (((r + 1).factorial : ℝ) * lam ^ (m + 1 - (r + 1))) = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [zero_pow (Nat.succ_ne_zero r), zero_div]
  rw [hzero, zero_add]
  simp [Nat.factorial_zero]

private lemma tendsto_antiExp_atTop {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    Tendsto (antiExp lam m) atTop (𝓝 0) := by
  have heq : antiExp lam m = fun t =>
      ∑ r ∈ Finset.range (m + 1),
        (-(1 / ((r.factorial : ℝ) * lam ^ (m + 1 - r) * lam ^ r))) *
          ((lam * t) ^ r * Real.exp (-(lam * t))) := by
    ext t
    unfold antiExp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, show -(lam * t) = -lam * t by ring]
    have hlr : lam ^ r ≠ 0 := pow_ne_zero r hlam.ne'
    field_simp [hlr]
  rw [heq]
  have hsum0 : (0 : ℝ) = ∑ _r ∈ Finset.range (m + 1), (0 : ℝ) := by simp
  rw [hsum0]
  refine tendsto_finsetSum (Finset.range (m + 1)) fun r _ => ?_
  have hscaled : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hlam tendsto_id
  have hbase : Tendsto (fun t : ℝ => (lam * t) ^ r * Real.exp (-(lam * t))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r).comp hscaled
  simpa using hbase.const_mul (-(1 / ((r.factorial : ℝ) * lam ^ (m + 1 - r) * lam ^ r)))

private lemma integral_pow_div_fact_mul_exp_Ioi {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∫ t in Ioi (0 : ℝ), (t ^ m / (m.factorial : ℝ)) * Real.exp (-lam * t) =
      1 / lam ^ (m + 1) := by
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    (g := antiExp lam m)
    (g' := fun t => (t ^ m / (m.factorial : ℝ)) * Real.exp (-lam * t))
    (a := 0) (l := 0)
    ((hasDerivAt_antiExp hlam m 0).continuousAt.continuousWithinAt)
    (fun t _ => hasDerivAt_antiExp hlam m t)
    (fun t ht => by have : 0 ≤ t := le_of_lt ht; positivity)
    (tendsto_antiExp_atTop hlam m)
  rw [hval, antiExp_zero hlam m]
  ring

private lemma integrableOn_pow_div_fact_mul_exp_Ioi {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    IntegrableOn (fun t : ℝ => (t ^ m / (m.factorial : ℝ)) * Real.exp (-lam * t)) (Ioi (0 : ℝ)) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
    (g := antiExp lam m)
    (g' := fun t => (t ^ m / (m.factorial : ℝ)) * Real.exp (-lam * t))
    (a := 0) (l := 0)
    ((hasDerivAt_antiExp hlam m 0).continuousAt.continuousWithinAt)
    (fun t _ => hasDerivAt_antiExp hlam m t)
    (fun t ht => by have : 0 ≤ t := le_of_lt ht; positivity)
    (tendsto_antiExp_atTop hlam m)

private lemma integral_moment_eq_Iseries (R : A → A → Prop) (i j : A) (k : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ k * fAux R i j x = Iseries R j k {i} := by
  -- Step 1: Icc 0 1 -> Ioo 0 1 -> change of variables x = exp (-t), t ∈ Ioi 0
  have hIcc_Ioo : ∫ x in Icc (0 : ℝ) 1, x ^ k * fAux R i j x =
      ∫ x in Ioo (0 : ℝ) 1, x ^ k * fAux R i j x :=
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Icc.symm
  rw [hIcc_Ioo]
  have himg : (fun t : ℝ => Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (by linarith)⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx0 hx1), ?_⟩
      rw [neg_neg, Real.exp_log hx0]
  rw [← himg]
  have hinj : Set.InjOn (fun t : ℝ => Real.exp (-t)) (Ioi (0 : ℝ)) :=
    fun t1 _ t2 _ h => neg_injective (Real.exp_injective h)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) (Ioi (0 : ℝ)) t := fun t _ => by
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).neg.exp
    have heq : Real.exp (-t) * (-1) = -Real.exp (-t) := by ring
    rw [← heq]
    exact h1.hasDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  -- Step 2: Simplify integrand to ∑' m, (successes m : ℝ) * (t^m / m!) * exp(-lam * t)
  set N2 : ℝ := (Fintype.card A : ℝ) ^ 2
  set lam : ℝ := N2 + ((k : ℝ) + 2)
  have hlam : 0 < lam := lam_pos (A := A) k
  let g : ℕ → ℝ → ℝ := fun m t =>
    (successes R i j m : ℝ) * ((t ^ m / (m.factorial : ℝ)) * Real.exp (-lam * t))
  have hintegrand : ∀ t : ℝ,
      |-Real.exp (-t)| • (Real.exp (-t) ^ k * fAux R i j (Real.exp (-t))) = ∑' m : ℕ, g m t := by
    intro t
    rw [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-t)), fAux_exp, prob]
    have hexp_comb :
        Real.exp (-t) * (Real.exp (-t) ^ k * (Real.exp (-t) * Real.exp (-N2 * t))) =
          Real.exp (-lam * t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [lam]
      ring
    calc Real.exp (-t) * (Real.exp (-t) ^ k * (Real.exp (-t) *
            (Real.exp (-N2 * t) * ∑' m : ℕ, (successes R i j m : ℝ) * t ^ m / (m.factorial : ℝ))))
        = Real.exp (-lam * t) * ∑' m : ℕ, (successes R i j m : ℝ) * t ^ m / (m.factorial : ℝ) := by
            rw [← hexp_comb]; ring
      _ = ∑' m : ℕ, Real.exp (-lam * t) * ((successes R i j m : ℝ) * t ^ m / (m.factorial : ℝ)) :=
            (tsum_mul_left).symm
      _ = ∑' m : ℕ, g m t := by
            congr 1; ext m; dsimp only [g]; ring
  simp_rw [hintegrand]
  -- Step 3: Swap integral and tsum via `integral_tsum_of_summable_integral_norm`
  have hg_int : ∀ m : ℕ, IntegrableOn (g m) (Ioi (0 : ℝ)) := fun m =>
    (integrableOn_pow_div_fact_mul_exp_Ioi hlam m).const_mul _
  have hg_norm_eq : ∀ m : ℕ, ∫ t in Ioi (0 : ℝ), ‖g m t‖ =
      (succSet R {i} j m : ℝ) / lam ^ (m + 1) := fun m => by
    have hnn : ∀ t ∈ Ioi (0 : ℝ), ‖g m t‖ = g m t := fun t ht => by
      have : 0 ≤ t := le_of_lt ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [g]; positivity)]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hnn]
    dsimp only [g]
    rw [MeasureTheory.integral_const_mul, integral_pow_div_fact_mul_exp_Ioi hlam m,
      succSet_singleton R i j m]
    ring
  have hsum_norm : Summable fun m : ℕ => ∫ t in Ioi (0 : ℝ), ‖g m t‖ := by
    simp_rw [hg_norm_eq]
    exact Iseries_summable R j k {i}
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hsum_norm]
  unfold Iseries
  congr 1; ext m
  dsimp only [g]
  rw [MeasureTheory.integral_const_mul, integral_pow_div_fact_mul_exp_Ioi hlam m,
    succSet_singleton R i j m]
  ring

end Analysis

private theorem mo_264127_R3_H1 : OMA.R_mo_264127_R3.H1 := by
  intro A _ R i j
  refine ⟨solveL R j, fAux R i j, ?_, continuousOn_fAux R i j,
    fun t _ => fAux_exp R i j t, fun k => ?_⟩
  · intro k U
    convert solveL_spec R j k U <;> rfl
  · rw [integral_moment_eq_Iseries R i j k, Iseries_eq_solveL R j k {i}]

end MO264127_H1

theorem OMA.solution : OMA.R_mo_264127_R3.H1 :=
  MO264127_H1.mo_264127_R3_H1
