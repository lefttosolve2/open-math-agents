import OMAReductions.R_Green75_green_75_R1_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Green75.green_75.R1.H2.R1.H1`

Given a finite set `X ⊂ ℝ × ℝ` with `#X ≥ 2` and at most `101` points on any line through two
distinct points of `X`, let `p ∈ X` be the lexicographically smallest point (minimizing `x`-
coordinate, then `y`-coordinate). The remaining points `Y = X.erase p` are preordered by their
slope from `p` in `WithTop ℝ` (assigning `⊤` to points vertically above `p`). Grouping `Y` by
distinct slope values `e 0 < e 1 < ⋯ < e (m - 1)` gives buckets of size at most `100` (since
adding `p` yields a collinear subset of `X` of size at most `101`). As the ray index `i` advances
by `1`, the signed imbalance `L i - R i` drops by at most `200`, starting nonnegative at `i = 0`
and ending nonpositive at `i = m - 1`. At the last index `i₀` where `0 ≤ L i₀ - R i₀`, either
`i₀ = m - 1` (giving imbalance `0`) or one of `i₀`, `i₀ + 1` has `|L i - R i| ≤ 100`.
-/

open Green75
open scoped Finset

theorem OMA.solution : OMA.R_Green75_green_75_R1_H2_R1.H1 := by
  intro X hX hcol
  classical
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  let x₀ : ℝ := (X.image Prod.fst).min' (hXne.image Prod.fst)
  have hx₀_mem : x₀ ∈ X.image Prod.fst := Finset.min'_mem _ _
  let X₀ : Finset (ℝ × ℝ) := X.filter (fun q => q.1 = x₀)
  have hX₀ne : X₀.Nonempty := by
    obtain ⟨q, hq, hq1⟩ := Finset.mem_image.mp hx₀_mem
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hq1⟩⟩
  let y₀ : ℝ := (X₀.image Prod.snd).min' (hX₀ne.image Prod.snd)
  have hy₀_mem : y₀ ∈ X₀.image Prod.snd := Finset.min'_mem _ _
  obtain ⟨p, hpX₀, hp2⟩ := Finset.mem_image.mp hy₀_mem
  have hpX : p ∈ X := (Finset.mem_filter.mp hpX₀).1
  have hp1 : p.1 = x₀ := (Finset.mem_filter.mp hpX₀).2
  let Y : Finset (ℝ × ℝ) := X.erase p
  have hp_lex : ∀ q ∈ Y, p.1 < q.1 ∨ (q.1 = p.1 ∧ p.2 < q.2) := by
    intro q hq
    have ⟨hqp, hqX⟩ := Finset.mem_erase.mp hq
    have hle1 : p.1 ≤ q.1 := by
      rw [hp1]
      exact Finset.min'_le _ q.1 (Finset.mem_image_of_mem Prod.fst hqX)
    rcases lt_or_eq_of_le hle1 with hlt1 | heq1
    · exact Or.inl hlt1
    · right
      refine ⟨heq1.symm, ?_⟩
      have hqX₀ : q ∈ X₀ := Finset.mem_filter.mpr ⟨hqX, heq1.symm.trans hp1⟩
      have hle2 : p.2 ≤ q.2 := by
        rw [hp2]
        exact Finset.min'_le _ q.2 (Finset.mem_image_of_mem Prod.snd hqX₀)
      rcases lt_or_eq_of_le hle2 with hlt2 | heq2
      · exact hlt2
      · exact absurd (Prod.ext heq1.symm heq2.symm) hqp
  let slope : ℝ × ℝ → WithTop ℝ := fun q =>
    if q.1 = p.1 then ⊤ else (((q.2 - p.2) / (q.1 - p.1) : ℝ) : WithTop ℝ)
  have hcross_pos : ∀ q ∈ Y, ∀ x ∈ Y, 0 < cross p q x ↔ slope q < slope x := by
    intro q hq x hx
    rcases hp_lex q hq with hq1 | ⟨hq1, hq2⟩ <;> rcases hp_lex x hx with hx1 | ⟨hx1, hx2⟩
    · have hqne : q.1 ≠ p.1 := ne_of_gt hq1
      have hxne : x.1 ≠ p.1 := ne_of_gt hx1
      simp only [slope, if_neg hqne, if_neg hxne, WithTop.coe_lt_coe]
      have hdq : 0 < q.1 - p.1 := sub_pos.mpr hq1
      have hdx : 0 < x.1 - p.1 := sub_pos.mpr hx1
      have hident : ((x.2 - p.2) / (x.1 - p.1) - (q.2 - p.2) / (q.1 - p.1)) *
          ((q.1 - p.1) * (x.1 - p.1)) = cross p q x := by
        rw [sub_mul]
        have h1 : (x.2 - p.2) / (x.1 - p.1) * ((q.1 - p.1) * (x.1 - p.1)) =
            (q.1 - p.1) * (x.2 - p.2) := by
          rw [mul_left_comm, div_mul_cancel₀ _ hdx.ne']
        have h2 : (q.2 - p.2) / (q.1 - p.1) * ((q.1 - p.1) * (x.1 - p.1)) =
            (q.2 - p.2) * (x.1 - p.1) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hdq.ne']
        rw [h1, h2]
        rfl
      constructor <;> intro h <;> nlinarith [mul_pos hdq hdx, hident]
    · have hqne : q.1 ≠ p.1 := ne_of_gt hq1
      simp only [slope, if_neg hqne, if_pos hx1, WithTop.coe_lt_top, iff_true]
      unfold cross
      rw [hx1]
      nlinarith
    · have hxne : x.1 ≠ p.1 := ne_of_gt hx1
      simp only [slope, if_pos hq1, if_neg hxne, WithTop.not_top_lt, iff_false, not_lt]
      unfold cross
      rw [hq1]
      nlinarith
    · simp only [slope, if_pos hq1, if_pos hx1, lt_self_iff_false, iff_false, not_lt]
      unfold cross
      rw [hq1, hx1]
      linarith
  have hcross_neg : ∀ q ∈ Y, ∀ x ∈ Y, cross p q x < 0 ↔ slope x < slope q := by
    intro q hq x hx
    have hskew : cross p q x = -cross p x q := by
      unfold cross
      ring
    rw [hskew, neg_lt_zero]
    exact hcross_pos x hx q hq
  have hcross_zero : ∀ q ∈ Y, ∀ x ∈ Y, cross p q x = 0 ↔ slope x = slope q := by
    intro q hq x hx
    constructor
    · intro h0
      rcases lt_trichotomy (slope x) (slope q) with hlt | heq | hgt
      · exfalso
        have hneg := (hcross_neg q hq x hx).mpr hlt
        linarith
      · exact heq
      · exfalso
        have hpos := (hcross_pos q hq x hx).mpr hgt
        linarith
    · intro heq
      rcases lt_trichotomy (cross p q x) 0 with hneg | h0 | hpos
      · exfalso
        have hlt := (hcross_neg q hq x hx).mp hneg
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      · exact h0
      · exfalso
        have hgt := (hcross_pos q hq x hx).mp hpos
        rw [heq] at hgt
        exact lt_irrefl _ hgt
  have hleft_eq : ∀ q ∈ Y, leftCount X p q = #{x ∈ Y | slope q < slope x} := by
    intro q hq
    unfold leftCount
    congr 1
    ext x
    simp only [Finset.mem_filter, Y, Finset.mem_erase]
    by_cases hxp : x = p
    · subst hxp
      simp [cross_self_left]
    · constructor
      · rintro ⟨hxX, hpos⟩
        have hxY : x ∈ Y := Finset.mem_erase.mpr ⟨hxp, hxX⟩
        exact ⟨⟨hxp, hxX⟩, (hcross_pos q hq x hxY).mp hpos⟩
      · rintro ⟨⟨_, hxX⟩, hlt⟩
        have hxY : x ∈ Y := Finset.mem_erase.mpr ⟨hxp, hxX⟩
        exact ⟨hxX, (hcross_pos q hq x hxY).mpr hlt⟩
  have hright_eq : ∀ q ∈ Y, rightCount X p q = #{x ∈ Y | slope x < slope q} := by
    intro q hq
    unfold rightCount
    congr 1
    ext x
    simp only [Finset.mem_filter, Y, Finset.mem_erase]
    by_cases hxp : x = p
    · subst hxp
      simp [cross_self_left]
    · constructor
      · rintro ⟨hxX, hneg⟩
        have hxY : x ∈ Y := Finset.mem_erase.mpr ⟨hxp, hxX⟩
        exact ⟨⟨hxp, hxX⟩, (hcross_neg q hq x hxY).mp hneg⟩
      · rintro ⟨⟨_, hxX⟩, hlt⟩
        have hxY : x ∈ Y := Finset.mem_erase.mpr ⟨hxp, hxX⟩
        exact ⟨hxX, (hcross_neg q hq x hxY).mpr hlt⟩
  have hbucket_le : ∀ q ∈ Y, #{x ∈ Y | slope x = slope q} ≤ 100 := by
    intro q hq
    have ⟨hqp, hqX⟩ := Finset.mem_erase.mp hq
    have hp_notMem : p ∉ {x ∈ Y | slope x = slope q} := by
      simp only [Finset.mem_filter, Y, Finset.notMem_erase, false_and, not_false_eq_true]
    have hle : #{x ∈ Y | slope x = slope q} + 1 ≤ 101 := by
      rw [← Finset.card_insert_of_notMem hp_notMem]
      refine le_trans (le_of_eq (congrArg Finset.card ?_)) (hcol p hpX q hqX hqp.symm)
      ext x
      simp only [Finset.mem_insert, Finset.mem_filter, Y, Finset.mem_erase]
      by_cases hxp : x = p
      · subst hxp
        simp [hpX, cross_self_left]
      · constructor
        · rintro (rfl | ⟨⟨_, hxX⟩, heq⟩)
          · exact absurd rfl hxp
          · have hxY : x ∈ Y := Finset.mem_erase.mpr ⟨hxp, hxX⟩
            exact ⟨hxX, (hcross_zero q hq x hxY).mpr heq⟩
        · rintro ⟨hxX, h0⟩
          have hxY : x ∈ Y := Finset.mem_erase.mpr ⟨hxp, hxX⟩
          exact Or.inr ⟨⟨hxp, hxX⟩, (hcross_zero q hq x hxY).mp h0⟩
    omega
  have hYcard : 1 ≤ #Y := by
    rw [Finset.card_erase_of_mem hpX]
    omega
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  let S : Finset (WithTop ℝ) := Y.image slope
  let m : ℕ := #S
  have hm : 0 < m := Finset.card_pos.mpr (hYne.image slope)
  let e : Fin m ↪o WithTop ℝ := S.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin m, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
  have hslope_range : ∀ x ∈ Y, ∃ j : Fin m, e j = slope x := by
    intro x hx
    have hxS : slope x ∈ (S : Set (WithTop ℝ)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem slope hx)
    rw [← Finset.range_orderEmbOfFin S (rfl : #S = m)] at hxS
    exact Set.mem_range.mp hxS
  let B : Fin m → Finset (ℝ × ℝ) := fun i => Y.filter (fun x => slope x = e i)
  let L : Fin m → ℕ := fun i => #{x ∈ Y | e i < slope x}
  let R : Fin m → ℕ := fun i => #{x ∈ Y | slope x < e i}
  let f : Fin m → ℤ := fun i => (L i : ℤ) - (R i : ℤ)
  have hB_le : ∀ i : Fin m, #(B i) ≤ 100 := by
    intro i
    obtain ⟨q, hqY, hqe⟩ := Finset.mem_image.mp (he_mem i)
    have hEq : B i = {x ∈ Y | slope x = slope q} := by
      ext x
      simp only [B, Finset.mem_filter, hqe]
    rw [hEq]
    exact hbucket_le q hqY
  have hR0 : R ⟨0, hm⟩ = 0 := by
    dsimp only [R]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hlt
    obtain ⟨j, hj⟩ := hslope_range x hx
    rw [← hj, e.lt_iff_lt, Fin.lt_def] at hlt
    exact Nat.not_lt_zero j.val hlt
  have hLlast : L ⟨m - 1, by omega⟩ = 0 := by
    dsimp only [L]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hlt
    obtain ⟨j, hj⟩ := hslope_range x hx
    rw [← hj, e.lt_iff_lt, Fin.lt_def] at hlt
    dsimp only at hlt
    have := j.isLt
    omega
  have hstep : ∀ (i : Fin m) (hi : i.val + 1 < m),
      f i - f ⟨i.val + 1, hi⟩ ≤ 200 := by
    intro i hi
    let i' : Fin m := ⟨i.val + 1, hi⟩
    have hLsplit : {x ∈ Y | e i < slope x} = B i' ∪ {x ∈ Y | e i' < slope x} := by
      ext x
      simp only [B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hxY, hlt⟩
        obtain ⟨j, hj⟩ := hslope_range x hxY
        rw [← hj, e.lt_iff_lt, Fin.lt_def] at hlt
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hgt
        · left
          refine ⟨hxY, ?_⟩
          rw [← hj]
          exact congrArg e (Fin.ext heq.symm)
        · right
          refine ⟨hxY, ?_⟩
          rw [← hj, e.lt_iff_lt, Fin.lt_def]
          exact hgt
      · rintro (⟨hxY, heq⟩ | ⟨hxY, hgt⟩)
        · refine ⟨hxY, ?_⟩
          rw [heq, e.lt_iff_lt, Fin.lt_def]
          exact Nat.lt_succ_self i.val
        · refine ⟨hxY, lt_trans ?_ hgt⟩
          rw [e.lt_iff_lt, Fin.lt_def]
          exact Nat.lt_succ_self i.val
    have hLdisj : Disjoint (B i') {x ∈ Y | e i' < slope x} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      rw [h1] at h2
      exact lt_irrefl _ h2
    have hLcard : L i = #(B i') + L i' := by
      dsimp only [L]
      rw [hLsplit, Finset.card_union_of_disjoint hLdisj]
    have hRsplit : {x ∈ Y | slope x < e i'} = {x ∈ Y | slope x < e i} ∪ B i := by
      ext x
      simp only [B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hxY, hlt⟩
        obtain ⟨j, hj⟩ := hslope_range x hxY
        rw [← hj, e.lt_iff_lt, Fin.lt_def] at hlt
        have hle : j.val ≤ i.val := Nat.lt_succ_iff.mp hlt
        rcases lt_or_eq_of_le hle with hlt' | heq
        · left
          refine ⟨hxY, ?_⟩
          rw [← hj, e.lt_iff_lt, Fin.lt_def]
          exact hlt'
        · right
          refine ⟨hxY, ?_⟩
          rw [← hj]
          exact congrArg e (Fin.ext heq)
      · rintro (⟨hxY, hlt⟩ | ⟨hxY, heq⟩)
        · refine ⟨hxY, lt_trans hlt ?_⟩
          rw [e.lt_iff_lt, Fin.lt_def]
          exact Nat.lt_succ_self i.val
        · refine ⟨hxY, ?_⟩
          rw [heq, e.lt_iff_lt, Fin.lt_def]
          exact Nat.lt_succ_self i.val
    have hRdisj : Disjoint {x ∈ Y | slope x < e i} (B i) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      rw [h2] at h1
      exact lt_irrefl _ h1
    have hRcard : R i' = R i + #(B i) := by
      dsimp only [R]
      rw [hRsplit, Finset.card_union_of_disjoint hRdisj]
    have h1 := hB_le i
    have h2 := hB_le i'
    change f i - f i' ≤ 200
    dsimp only [f]
    omega
  have hgoal_of_idx : ∀ i : Fin m, |f i| ≤ 100 →
      ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ 100 := by
    intro i hi
    obtain ⟨q, hqY, hqe⟩ := Finset.mem_image.mp (he_mem i)
    have ⟨hqp, hqX⟩ := Finset.mem_erase.mp hqY
    refine ⟨q, hqX, hqp.symm, ?_⟩
    have hLq : leftCount X p q = L i := by
      rw [hleft_eq q hqY]
      dsimp only [L]
      congr 1
      ext x
      simp only [Finset.mem_filter, hqe]
    have hRq : rightCount X p q = R i := by
      rw [hright_eq q hqY]
      dsimp only [R]
      congr 1
      ext x
      simp only [Finset.mem_filter, hqe]
    unfold imbalance
    rw [hLq, hRq]
    exact hi
  let posIdx : Finset (Fin m) := Finset.univ.filter (fun i => 0 ≤ f i)
  have hpos0 : (⟨0, hm⟩ : Fin m) ∈ posIdx := by
    dsimp only [posIdx]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [f]
    rw [hR0]
    omega
  let i₀ : Fin m := posIdx.max' ⟨⟨0, hm⟩, hpos0⟩
  have hi₀_nonneg : 0 ≤ f i₀ := (Finset.mem_filter.mp (Finset.max'_mem posIdx _)).2
  by_cases hnext : i₀.val + 1 < m
  · let i₁ : Fin m := ⟨i₀.val + 1, hnext⟩
    have hi₁_neg : f i₁ < 0 := by
      by_contra hge
      push Not at hge
      have hmem : i₁ ∈ posIdx := by
        dsimp only [posIdx]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hle : i₁ ≤ i₀ := Finset.le_max' posIdx i₁ hmem
      have hle' : i₁.val ≤ i₀.val := Fin.le_def.mp hle
      dsimp only [i₁] at hle'
      omega
    have hdiff : f i₀ - f i₁ ≤ 200 := hstep i₀ hnext
    by_cases h0le : f i₀ ≤ 100
    · obtain ⟨q, hqX, hpq, himb⟩ := hgoal_of_idx i₀ (by rw [abs_of_nonneg hi₀_nonneg]; exact h0le)
      exact ⟨p, hpX, q, hqX, hpq, himb⟩
    · obtain ⟨q, hqX, hpq, himb⟩ :=
        hgoal_of_idx i₁ (by rw [abs_of_neg hi₁_neg]; omega)
      exact ⟨p, hpX, q, hqX, hpq, himb⟩
  · have hi₀_eq : i₀ = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := i₀.isLt; omega)
    have hL0 : L i₀ = 0 := by rw [hi₀_eq]; exact hLlast
    have hf0 : f i₀ = 0 := by
      dsimp only [f] at hi₀_nonneg ⊢
      rw [hL0] at hi₀_nonneg ⊢
      omega
    obtain ⟨q, hqX, hpq, himb⟩ := hgoal_of_idx i₀ (by rw [hf0, abs_zero]; norm_num)
    exact ⟨p, hpX, q, hqX, hpq, himb⟩
