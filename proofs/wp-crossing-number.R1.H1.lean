import OMAReductions.R_wp_crossing_number_R1

namespace CrossingH1

open Classical
open OMA.S_wp_crossing_number

private lemma side_ne_zero_of_gp {A : Finset P} (hA : GeneralPosition A)
    {p q r : P} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : side p q r ≠ 0 := by
  intro h0
  have hsub : ({p, q, r} : Finset P) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({p, q, r} : Finset P).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]),
      Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
  have hcol : Collinear ℝ (({p, q, r} : Finset P) : Set P) := by
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p, q - p, ?_⟩
    have hne : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hpq
      ext i
      fin_cases i
      · change p 0 = q 0; linarith [hboth.1]
      · change p 1 = q 1; linarith [hboth.2]
    have hr_ex : ∃ t : ℝ, r = t • (q - p) +ᵥ p := by
      rcases hne with hx | hy
      · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul]
          field_simp [hx]; ring
        · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul]
          unfold side at h0
          field_simp [hx]; linarith
      · refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul]
          unfold side at h0
          field_simp [hy]; linarith
        · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul]
          field_simp [hy]; ring
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp [vadd_eq_add]⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · exact hr_ex
  exact hA {p, q, r} hsub hcard hcol

private lemma side_affine (p q x y : P) (t s : ℝ) (hts : t + s = 1) :
    side p q (t • x + s • y) = t * side p q x + s * side p q y := by
  unfold side
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination -((q 1 - p 1) * p 0 - (q 0 - p 0) * p 1) * hts

private lemma convex_side_halfspace (p q : P) (c : ℝ) :
    Convex ℝ {x : P | 0 ≤ c * side p q x} := by
  intro x hx y hy t s ht hs hts
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [side_affine p q x y t s hts]
  have h1 : 0 ≤ t * (c * side p q x) := mul_nonneg ht hx
  have h2 : 0 ≤ s * (c * side p q y) := mul_nonneg hs hy
  linarith

private lemma mem_convexHull_triple_iff (a b c d : P)
    (h1 : side b c d ≠ 0) (h2 : -side a c d ≠ 0) (h3 : side a b d ≠ 0) (h4 : -side a b c ≠ 0) :
    a ∈ convexHull ℝ ({b, c, d} : Set P) ↔
      0 < -(-side a c d) / side b c d ∧
      0 < -(side a b d) / side b c d ∧
      0 < -(-side a b c) / side b c d := by
  set d1 := side b c d
  set d2 := -side a c d
  set d3 := side a b d
  set d4 := -side a b c
  have hsum : d1 + d2 + d3 + d4 = 0 := by
    dsimp only [d1, d2, d3, d4]; unfold side; ring
  have hx0 : d1 * a 0 + d2 * b 0 + d3 * c 0 + d4 * d 0 = 0 := by
    dsimp only [d1, d2, d3, d4]; unfold side; ring
  have hx1 : d1 * a 1 + d2 * b 1 + d3 * c 1 + d4 * d 1 = 0 := by
    dsimp only [d1, d2, d3, d4]; unfold side; ring
  constructor
  · intro ha
    have hhalf : ∀ p q : P, (∀ z ∈ ({b, c, d} : Set P), 0 ≤ (1 / d1) * side p q z) →
        0 ≤ (1 / d1) * side p q a := fun p q hsub =>
      convexHull_min hsub (convex_side_halfspace p q (1 / d1)) ha
    have hge_b : 0 ≤ -d2 / d1 := by
      have hb1 : 0 ≤ (1 / d1) * side c d a := by
        apply hhalf c d
        intro z hz
        rcases hz with hz | hz | hz
        · rw [hz]
          have heq : side c d b = d1 := by dsimp only [d1]; unfold side; ring
          rw [heq]; field_simp [h1]; norm_num
        · rw [hz]
          have heq : side c d c = 0 := by unfold side; ring
          rw [heq, mul_zero]
        · rw [hz]
          have heq : side c d d = 0 := by unfold side; ring
          rw [heq, mul_zero]
      have hsc : side c d a = -d2 := by dsimp only [d2]; unfold side; ring
      rw [hsc] at hb1
      simpa [div_eq_mul_inv, mul_comm] using hb1
    have hge_c : 0 ≤ -d3 / d1 := by
      have hc1 : 0 ≤ (1 / d1) * side d b a := by
        apply hhalf d b
        intro z hz
        rcases hz with hz | hz | hz
        · rw [hz]
          have heq : side d b b = 0 := by unfold side; ring
          rw [heq, mul_zero]
        · rw [hz]
          have heq : side d b c = d1 := by dsimp only [d1]; unfold side; ring
          rw [heq]; field_simp [h1]; norm_num
        · rw [hz]
          have heq : side d b d = 0 := by unfold side; ring
          rw [heq, mul_zero]
      have hsc : side d b a = -d3 := by dsimp only [d3]; unfold side; ring
      rw [hsc] at hc1
      simpa [div_eq_mul_inv, mul_comm] using hc1
    have hge_d : 0 ≤ -d4 / d1 := by
      have hd1 : 0 ≤ (1 / d1) * side b c a := by
        apply hhalf b c
        intro z hz
        rcases hz with hz | hz | hz
        · rw [hz]
          have heq : side b c b = 0 := by unfold side; ring
          rw [heq, mul_zero]
        · rw [hz]
          have heq : side b c c = 0 := by unfold side; ring
          rw [heq, mul_zero]
        · rw [hz]
          have heq : side b c d = d1 := rfl
          rw [heq]; field_simp [h1]; norm_num
      have hsc : side b c a = -d4 := by dsimp only [d4]; unfold side; ring
      rw [hsc] at hd1
      simpa [div_eq_mul_inv, mul_comm] using hd1
    refine ⟨lt_of_le_of_ne hge_b (Ne.symm (div_ne_zero (neg_ne_zero.mpr h2) h1)),
      lt_of_le_of_ne hge_c (Ne.symm (div_ne_zero (neg_ne_zero.mpr h3) h1)),
      lt_of_le_of_ne hge_d (Ne.symm (div_ne_zero (neg_ne_zero.mpr h4) h1))⟩
  · rintro ⟨wb_pos, wc_pos, wd_pos⟩
    set wb := -d2 / d1
    set wc := -d3 / d1
    set wd := -d4 / d1
    have hwsum : wb + wc + wd = 1 := by
      dsimp only [wb, wc, wd]; field_simp [h1]; linarith
    have hwcd : 0 < wc + wd := by linarith
    have hb_mem : b ∈ convexHull ℝ ({b, c, d} : Set P) := subset_convexHull ℝ _ (by simp)
    have hc_mem : c ∈ convexHull ℝ ({b, c, d} : Set P) := subset_convexHull ℝ _ (by simp)
    have hd_mem : d ∈ convexHull ℝ ({b, c, d} : Set P) := subset_convexHull ℝ _ (by simp)
    have hm_mem : (wc / (wc + wd)) • c + (wd / (wc + wd)) • d ∈ convexHull ℝ ({b, c, d} : Set P) :=
      (convex_convexHull ℝ _) hc_mem hd_mem (div_nonneg wc_pos.le hwcd.le)
        (div_nonneg wd_pos.le hwcd.le) (by field_simp [ne_of_gt hwcd])
    have ha_mem : wb • b + (wc + wd) • ((wc / (wc + wd)) • c + (wd / (wc + wd)) • d) ∈
        convexHull ℝ ({b, c, d} : Set P) :=
      (convex_convexHull ℝ _) hb_mem hm_mem wb_pos.le hwcd.le (by linarith)
    have ha_comb : wb • b + wc • c + wd • d = a := by
      ext i
      fin_cases i
      · change wb * b 0 + wc * c 0 + wd * d 0 = a 0
        dsimp only [wb, wc, wd]
        field_simp [h1]
        linarith
      · change wb * b 1 + wc * c 1 + wd * d 1 = a 1
        dsimp only [wb, wc, wd]
        field_simp [h1]
        linarith
    have ha_eq : wb • b + (wc + wd) • ((wc / (wc + wd)) • c + (wd / (wc + wd)) • d) = a := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hwcd),
        mul_div_cancel₀ _ (ne_of_gt hwcd), ← add_assoc]
      exact ha_comb
    rwa [ha_eq] at ha_mem

private def sgn4 (a b c d : Fin 4) : ℤ :=
  let inv :=
    (if b < a then 1 else 0) + (if c < a then 1 else 0) + (if d < a then 1 else 0) +
    (if c < b then 1 else 0) + (if d < b then 1 else 0) + (if d < c then 1 else 0)
  if inv % 2 = 0 then 1 else -1

private def missingIdx (i j k : Fin 4) : Fin 4 :=
  ⟨(6 - i.val - j.val - k.val) % 4, Nat.mod_lt _ (by decide)⟩

private def signOf (s : Fin 4 → Bool) (i j k : Fin 4) : ℤ :=
  if i = j ∨ i = k ∨ j = k then 0
  else
    let m : Fin 4 := missingIdx i j k
    sgn4 m i j k * (if s m then 1 else -1)

private def isTwoTwo (s : Fin 4 → Bool) : Bool :=
  ((if s 0 then 1 else 0) + (if s 1 then 1 else 0) +
   (if s 2 then 1 else 0) + (if s 3 then 1 else 0) : ℕ) == 2

private lemma count_by_signs (b0 b1 b2 b3 : Bool)
    (hne : ¬ (b0 = b1 ∧ b1 = b2 ∧ b2 = b3)) :
    let s : Fin 4 → Bool := ![b0, b1, b2, b3]
    (if isTwoTwo s then 2 else 0) +
      (Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
        signOf s t.1 t.2.1 t.2.2.1 = 1 ∧ signOf s t.1 t.2.1 t.2.2.2 = -1).card = 6 := by
  revert b0 b1 b2 b3 hne
  decide

private lemma side_fin4_eq (f : Fin 4 → P) (i j k : Fin 4) :
    side (f i) (f j) (f k) =
      if i = j ∨ i = k ∨ j = k then 0
      else
        let m : Fin 4 := missingIdx i j k
        let D : Fin 4 → ℝ := ![side (f 1) (f 2) (f 3), -side (f 0) (f 2) (f 3),
                               side (f 0) (f 1) (f 3), -side (f 0) (f 1) (f 2)]
        (sgn4 m i j k : ℝ) * D m := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [missingIdx, sgn4, side] <;> ring

private lemma four_set_contribution {A : Finset P} (hA : GeneralPosition A)
    {T : Finset P} (hTA : T ⊆ A) (hT4 : T.card = 4) :
    (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 2 else 0) +
      ((T ×ˢ T ×ˢ T ×ˢ T).filter fun t =>
        0 < side t.1 t.2.1 t.2.2.1 ∧ side t.1 t.2.1 t.2.2.2 < 0).card = 6 := by
  classical
  have hcard_eq : Fintype.card (Fin 4) = Fintype.card T := by simp [hT4]
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard_eq
  let f : Fin 4 → P := fun i => (e i).val
  have hf_mem : ∀ i : Fin 4, f i ∈ A := fun i => hTA (e i).property
  have hf_inj : Function.Injective f := fun i j h => e.injective (Subtype.ext h)
  have hT_eq : T = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [f]⟩
    · rintro ⟨i, rfl⟩; exact (e i).property
  let D : Fin 4 → ℝ := ![side (f 1) (f 2) (f 3), -side (f 0) (f 2) (f 3),
                         side (f 0) (f 1) (f 3), -side (f 0) (f 1) (f 2)]
  have hD_ne : ∀ m : Fin 4, D m ≠ 0 := by
    intro m
    fin_cases m
    · exact side_ne_zero_of_gp hA (hf_mem 1) (hf_mem 2) (hf_mem 3)
        (hf_inj.ne (by decide)) (hf_inj.ne (by decide)) (hf_inj.ne (by decide))
    · exact neg_ne_zero.mpr (side_ne_zero_of_gp hA (hf_mem 0) (hf_mem 2) (hf_mem 3)
        (hf_inj.ne (by decide)) (hf_inj.ne (by decide)) (hf_inj.ne (by decide)))
    · exact side_ne_zero_of_gp hA (hf_mem 0) (hf_mem 1) (hf_mem 3)
        (hf_inj.ne (by decide)) (hf_inj.ne (by decide)) (hf_inj.ne (by decide))
    · exact neg_ne_zero.mpr (side_ne_zero_of_gp hA (hf_mem 0) (hf_mem 1) (hf_mem 2)
        (hf_inj.ne (by decide)) (hf_inj.ne (by decide)) (hf_inj.ne (by decide)))
  have hD_sum : D 0 + D 1 + D 2 + D 3 = 0 := by
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val]
    unfold side; ring
  let b0 : Bool := decide (0 < D 0)
  let b1 : Bool := decide (0 < D 1)
  let b2 : Bool := decide (0 < D 2)
  let b3 : Bool := decide (0 < D 3)
  let s : Fin 4 → Bool := ![b0, b1, b2, b3]
  have hs_eq : ∀ m : Fin 4, s m = decide (0 < D m) := by
    intro m; fin_cases m <;> rfl
  have hne_all : ¬ (b0 = b1 ∧ b1 = b2 ∧ b2 = b3) := by
    rintro ⟨h01, h12, h23⟩
    cases hb : b0
    · have hb1 : b1 = false := h01.symm.trans hb
      have hb2 : b2 = false := h12.symm.trans hb1
      have hb3 : b3 = false := h23.symm.trans hb2
      have h0 : ¬ 0 < D 0 := by simpa [b0] using hb
      have h1 : ¬ 0 < D 1 := by simpa [b1] using hb1
      have h2 : ¬ 0 < D 2 := by simpa [b2] using hb2
      have h3 : ¬ 0 < D 3 := by simpa [b3] using hb3
      have h0' : D 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (hD_ne 0)
      have h1' : D 1 < 0 := lt_of_le_of_ne (not_lt.mp h1) (hD_ne 1)
      have h2' : D 2 < 0 := lt_of_le_of_ne (not_lt.mp h2) (hD_ne 2)
      have h3' : D 3 < 0 := lt_of_le_of_ne (not_lt.mp h3) (hD_ne 3)
      linarith
    · have hb1 : b1 = true := h01.symm.trans hb
      have hb2 : b2 = true := h12.symm.trans hb1
      have hb3 : b3 = true := h23.symm.trans hb2
      have h0 : 0 < D 0 := by simpa [b0] using hb
      have h1 : 0 < D 1 := by simpa [b1] using hb1
      have h2 : 0 < D 2 := by simpa [b2] using hb2
      have h3 : 0 < D 3 := by simpa [b3] using hb3
      linarith
  have hpos_iff : ∀ i j k : Fin 4, 0 < side (f i) (f j) (f k) ↔ signOf s i j k = 1 := by
    intro i j k
    rw [side_fin4_eq f i j k]
    unfold signOf
    by_cases hdup : i = j ∨ i = k ∨ j = k
    · simp [hdup]
    · simp only [if_neg hdup]
      set m : Fin 4 := missingIdx i j k
      have hDm := hD_ne m
      have hsm := hs_eq m
      have hsgn : sgn4 m i j k = 1 ∨ sgn4 m i j k = -1 := by
        have h1 : ∀ (p : Prop) [Decidable p], (if p then (1 : ℤ) else -1) = 1 ∨ (if p then (1 : ℤ) else -1) = -1 :=
          fun p _ => by by_cases hp : p <;> simp [hp]
        exact h1 _
      rcases hsgn with hsg | hsg <;> rw [hsg] <;> cases hbm : s m
      · have hlt : D m < 0 := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (hsm.symm.trans hbm))) hDm
        simp; linarith
      · have hgt : 0 < D m := of_decide_eq_true (hsm.symm.trans hbm)
        simp; linarith
      · have hlt : D m < 0 := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (hsm.symm.trans hbm))) hDm
        simp; linarith
      · have hgt : 0 < D m := of_decide_eq_true (hsm.symm.trans hbm)
        simp; linarith
  have hneg_iff : ∀ i j k : Fin 4, side (f i) (f j) (f k) < 0 ↔ signOf s i j k = -1 := by
    intro i j k
    rw [side_fin4_eq f i j k]
    unfold signOf
    by_cases hdup : i = j ∨ i = k ∨ j = k
    · simp [hdup]
    · simp only [if_neg hdup]
      set m : Fin 4 := missingIdx i j k
      have hDm := hD_ne m
      have hsm := hs_eq m
      have hsgn : sgn4 m i j k = 1 ∨ sgn4 m i j k = -1 := by
        have h1 : ∀ (p : Prop) [Decidable p], (if p then (1 : ℤ) else -1) = 1 ∨ (if p then (1 : ℤ) else -1) = -1 :=
          fun p _ => by by_cases hp : p <;> simp [hp]
        exact h1 _
      rcases hsgn with hsg | hsg <;> rw [hsg] <;> cases hbm : s m
      · have hlt : D m < 0 := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (hsm.symm.trans hbm))) hDm
        simp; linarith
      · have hgt : 0 < D m := of_decide_eq_true (hsm.symm.trans hbm)
        simp; linarith
      · have hlt : D m < 0 := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (hsm.symm.trans hbm))) hDm
        simp; linarith
      · have hgt : 0 < D m := of_decide_eq_true (hsm.symm.trans hbm)
        simp; linarith
  have hcard_quad :
      ((T ×ˢ T ×ˢ T ×ˢ T).filter fun t =>
        0 < side t.1 t.2.1 t.2.2.1 ∧ side t.1 t.2.1 t.2.2.2 < 0).card =
      (Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
        signOf s t.1 t.2.1 t.2.2.1 = 1 ∧ signOf s t.1 t.2.1 t.2.2.2 = -1).card := by
    let map4 : Fin 4 × Fin 4 × Fin 4 × Fin 4 → P × P × P × P :=
      fun t => (f t.1, f t.2.1, f t.2.2.1, f t.2.2.2)
    have hmap_inj : Function.Injective map4 := by
      rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ h
      simp only [map4, Prod.mk.injEq] at h
      exact Prod.ext (hf_inj h.1) (Prod.ext (hf_inj h.2.1) (Prod.ext (hf_inj h.2.2.1) (hf_inj h.2.2.2)))
    have himg : ((Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
        signOf s t.1 t.2.1 t.2.2.1 = 1 ∧ signOf s t.1 t.2.1 t.2.2.2 = -1).image map4) =
        (T ×ˢ T ×ˢ T ×ˢ T).filter fun t =>
          0 < side t.1 t.2.1 t.2.2.1 ∧ side t.1 t.2.1 t.2.2.2 < 0 := by
      ext ⟨p, q, r, u⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, hT_eq, map4, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, j, k, l⟩, ⟨h1, h2⟩, rfl, rfl, rfl, rfl⟩
        exact ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩, ⟨l, rfl⟩⟩,
          (hpos_iff i j k).mpr h1, (hneg_iff i j l).mpr h2⟩
      · rintro ⟨⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩, ⟨l, rfl⟩⟩, h1, h2⟩
        exact ⟨(i, j, k, l), ⟨(hpos_iff i j k).mp h1, (hneg_iff i j l).mp h2⟩, rfl, rfl, rfl, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hmap_inj]
  -- Equivalence between convex position and isTwoTwo s
  have hmem_hull_iff : ∀ m : Fin 4,
      f m ∈ convexHull ℝ ((T.erase (f m) : Finset P) : Set P) ↔
        ∀ k : Fin 4, k ≠ m → s k ≠ s m := by
    have hdiv_neg : ∀ u v : ℝ, u ≠ 0 → v ≠ 0 →
        (0 < -u / v ↔ decide (0 < u) ≠ decide (0 < v)) := by
      intro u v hu hv
      by_cases hu' : 0 < u <;> by_cases hv' : 0 < v
      · simp only [hu', hv', decide_true, ne_eq, not_true_eq_false, iff_false, not_lt]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hv'.le
      · have hvlt : v < 0 := lt_of_le_of_ne (not_lt.mp hv') hv
        simp only [hu', hv', decide_true, decide_false, ne_eq, Bool.true_eq_false, not_false_eq_true, iff_true]
        exact div_pos_of_neg_of_neg (by linarith) hvlt
      · have hult : u < 0 := lt_of_le_of_ne (not_lt.mp hu') hu
        simp only [hu', hv', decide_false, decide_true, ne_eq, Bool.false_eq_true, not_false_eq_true, iff_true]
        exact div_pos (by linarith) hv'
      · have hult : u < 0 := lt_of_le_of_ne (not_lt.mp hu') hu
        have hvlt : v < 0 := lt_of_le_of_ne (not_lt.mp hv') hv
        simp only [hu', hv', decide_false, ne_eq, not_true_eq_false, iff_false, not_lt]
        exact div_nonpos_of_nonneg_of_nonpos (by linarith) hvlt.le
    intro m
    have herase : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ((T.erase (f a) : Finset P) : Set P) = {f b, f c, f d} := by
      intro a b c d hab hac had hbc hbd hcd
      ext x
      simp only [Finset.mem_coe, Finset.mem_erase, hT_eq, Finset.mem_image, Finset.mem_univ,
        true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hne, i, rfl⟩
        have hia : i ≠ a := fun h => hne (congrArg f h)
        have hcases : i = a ∨ i = b ∨ i = c ∨ i = d := by
          have hcard4 : ({a, b, c, d} : Finset (Fin 4)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
              Finset.card_insert_of_notMem (by simp [hbc, hbd]),
              Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
          have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa using hcard4)
          have hi : i ∈ ({a, b, c, d} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ i
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
        rcases hcases with rfl | rfl | rfl | rfl
        · exact False.elim (hia rfl)
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨hf_inj.ne hab.symm, b, rfl⟩
        · exact ⟨hf_inj.ne hac.symm, c, rfl⟩
        · exact ⟨hf_inj.ne had.symm, d, rfl⟩
    fin_cases m
    · change f 0 ∈ convexHull ℝ ((T.erase (f 0) : Finset P) : Set P) ↔ ∀ k : Fin 4, k ≠ 0 → s k ≠ s 0
      rw [herase 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [mem_convexHull_triple_iff (f 0) (f 1) (f 2) (f 3) (hD_ne 0) (hD_ne 1) (hD_ne 2) (hD_ne 3)]
      change (0 < -D 1 / D 0 ∧ 0 < -D 2 / D 0 ∧ 0 < -D 3 / D 0) ↔ ∀ k : Fin 4, k ≠ 0 → s k ≠ s 0
      rw [hdiv_neg _ _ (hD_ne 1) (hD_ne 0), hdiv_neg _ _ (hD_ne 2) (hD_ne 0),
        hdiv_neg _ _ (hD_ne 3) (hD_ne 0)]
      simp only [← hs_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩ k hk
        fin_cases k <;> first | exact False.elim (hk rfl) | assumption
      · intro h
        exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
    · change f 1 ∈ convexHull ℝ ((T.erase (f 1) : Finset P) : Set P) ↔ ∀ k : Fin 4, k ≠ 1 → s k ≠ s 1
      rw [herase 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      have e1 : side (f 0) (f 3) (f 2) = D 1 := by simp [D, side]; ring
      have e2 : -side (f 1) (f 3) (f 2) = D 0 := by simp [D, side]; ring
      have e3 : side (f 1) (f 0) (f 2) = D 3 := by simp [D, side]; ring
      have e4 : -side (f 1) (f 0) (f 3) = D 2 := by simp [D, side]; ring
      rw [mem_convexHull_triple_iff (f 1) (f 0) (f 3) (f 2)
        (e1 ▸ hD_ne 1) (e2 ▸ hD_ne 0) (e3 ▸ hD_ne 3) (e4 ▸ hD_ne 2)]
      rw [e1, e2, e3, e4, hdiv_neg _ _ (hD_ne 0) (hD_ne 1), hdiv_neg _ _ (hD_ne 3) (hD_ne 1),
        hdiv_neg _ _ (hD_ne 2) (hD_ne 1)]
      simp only [← hs_eq]
      constructor
      · rintro ⟨h0, h3, h2⟩ k hk
        fin_cases k <;> first | exact False.elim (hk rfl) | assumption
      · intro h
        exact ⟨h 0 (by decide), h 3 (by decide), h 2 (by decide)⟩
    · change f 2 ∈ convexHull ℝ ((T.erase (f 2) : Finset P) : Set P) ↔ ∀ k : Fin 4, k ≠ 2 → s k ≠ s 2
      rw [herase 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      have e1 : side (f 0) (f 1) (f 3) = D 2 := by simp [D, side]
      have e2 : -side (f 2) (f 1) (f 3) = D 0 := by simp [D, side]; ring
      have e3 : side (f 2) (f 0) (f 3) = D 1 := by simp [D, side]; ring
      have e4 : -side (f 2) (f 0) (f 1) = D 3 := by simp [D, side]; ring
      rw [mem_convexHull_triple_iff (f 2) (f 0) (f 1) (f 3)
        (e1 ▸ hD_ne 2) (e2 ▸ hD_ne 0) (e3 ▸ hD_ne 1) (e4 ▸ hD_ne 3)]
      rw [e1, e2, e3, e4, hdiv_neg _ _ (hD_ne 0) (hD_ne 2), hdiv_neg _ _ (hD_ne 1) (hD_ne 2),
        hdiv_neg _ _ (hD_ne 3) (hD_ne 2)]
      simp only [← hs_eq]
      constructor
      · rintro ⟨h0, h1, h3⟩ k hk
        fin_cases k <;> first | exact False.elim (hk rfl) | assumption
      · intro h
        exact ⟨h 0 (by decide), h 1 (by decide), h 3 (by decide)⟩
    · change f 3 ∈ convexHull ℝ ((T.erase (f 3) : Finset P) : Set P) ↔ ∀ k : Fin 4, k ≠ 3 → s k ≠ s 3
      rw [herase 3 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      have e1 : side (f 0) (f 2) (f 1) = D 3 := by simp [D, side]; ring
      have e2 : -side (f 3) (f 2) (f 1) = D 0 := by simp [D, side]; ring
      have e3 : side (f 3) (f 0) (f 1) = D 2 := by simp [D, side]; ring
      have e4 : -side (f 3) (f 0) (f 2) = D 1 := by simp [D, side]; ring
      rw [mem_convexHull_triple_iff (f 3) (f 0) (f 2) (f 1)
        (e1 ▸ hD_ne 3) (e2 ▸ hD_ne 0) (e3 ▸ hD_ne 2) (e4 ▸ hD_ne 1)]
      rw [e1, e2, e3, e4, hdiv_neg _ _ (hD_ne 0) (hD_ne 3), hdiv_neg _ _ (hD_ne 2) (hD_ne 3),
        hdiv_neg _ _ (hD_ne 1) (hD_ne 3)]
      simp only [← hs_eq]
      constructor
      · rintro ⟨h0, h2, h1⟩ k hk
        fin_cases k <;> first | exact False.elim (hk rfl) | assumption
      · intro h
        exact ⟨h 0 (by decide), h 2 (by decide), h 1 (by decide)⟩
  have hconv_iff : (∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P)) ↔ isTwoTwo s = true := by
    have hfor : (∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P)) ↔
        ∀ m : Fin 4, ¬ (∀ k : Fin 4, k ≠ m → s k ≠ s m) := by
      constructor
      · intro h m
        rw [← hmem_hull_iff m]
        exact h (f m) (by rw [hT_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · intro h x hx
        rw [hT_eq] at hx
        rcases Finset.mem_image.mp hx with ⟨m, -, rfl⟩
        rw [hmem_hull_iff m]
        exact h m
    rw [hfor]
    have hbool : ∀ a b c d : Bool, ¬ (a = b ∧ b = c ∧ c = d) →
        ((∀ m : Fin 4, ¬ ∀ k : Fin 4, k ≠ m → (![a, b, c, d] : Fin 4 → Bool) k ≠ ![a, b, c, d] m) ↔
          isTwoTwo ![a, b, c, d] = true) := by decide
    exact hbool b0 b1 b2 b3 hne_all
  rw [hcard_quad]
  have hif : (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 2 else 0) =
      (if isTwoTwo s then 2 else 0) := by
    by_cases h : isTwoTwo s = true
    · rw [if_pos (hconv_iff.mpr h), if_pos h]
    · rw [if_neg (fun hc => h (hconv_iff.mp hc)), if_neg h]
  rw [hif]
  exact count_by_signs b0 b1 b2 b3 hne_all

end CrossingH1

theorem OMA.solution : OMA.R_wp_crossing_number_R1.H1 := by
  classical
  intro A hA
  open OMA.S_wp_crossing_number in
  let Q : Finset (P × P × P × P) :=
    (A ×ˢ A ×ˢ A ×ˢ A).filter fun t =>
      0 < side t.1 t.2.1 t.2.2.1 ∧ side t.1 t.2.1 t.2.2.2 < 0
  have hsum_eq_Q :
      (∑ p ∈ A, ∑ q ∈ A,
        (A.filter (fun r => 0 < side p q r)).card *
          (A.filter (fun r => side p q r < 0)).card) = Q.card := by
    have hQ_eq : Q = A.biUnion fun p => A.biUnion fun q =>
        (A.filter (fun r => 0 < side p q r)).biUnion fun r =>
          (A.filter (fun u => side p q u < 0)).image fun u => (p, q, r, u) := by
      ext ⟨p, q, r, u⟩
      simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hp, hq, hr, hu⟩, hpos, hneg⟩
        exact ⟨p, hp, q, hq, r, ⟨hr, hpos⟩, u, ⟨hu, hneg⟩, rfl, rfl, rfl, rfl⟩
      · rintro ⟨p', hp', q', hq', r', ⟨hr', hpos⟩, u', ⟨hu', hneg⟩, rfl, rfl, rfl, rfl⟩
        exact ⟨⟨hp', hq', hr', hu'⟩, hpos, hneg⟩
    rw [hQ_eq]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (fun r _ => Finset.card_image_of_injective _
              (fun u1 u2 h => by simp only [Prod.mk.injEq] at h; exact h.2.2.2))]
          rw [Finset.sum_const, smul_eq_mul]
        · intro r1 _ r2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨u1, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨u2, _, heq⟩
          simp only [Prod.mk.injEq] at heq
          exact hne heq.2.2.1.symm
      · intro q1 _ q2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_biUnion.mp hx1 with ⟨r1, _, hr1⟩
        rcases Finset.mem_image.mp hr1 with ⟨u1, _, rfl⟩
        rcases Finset.mem_biUnion.mp hx2 with ⟨r2, _, hr2⟩
        rcases Finset.mem_image.mp hr2 with ⟨u2, _, heq⟩
        simp only [Prod.mk.injEq] at heq
        exact hne heq.2.1.symm
    · intro p1 _ p2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx1 with ⟨q1, _, hq1⟩
      rcases Finset.mem_biUnion.mp hq1 with ⟨r1, _, hr1⟩
      rcases Finset.mem_image.mp hr1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨q2, _, hq2⟩
      rcases Finset.mem_biUnion.mp hq2 with ⟨r2, _, hr2⟩
      rcases Finset.mem_image.mp hr2 with ⟨u2, _, heq⟩
      simp only [Prod.mk.injEq] at heq
      exact hne heq.1.symm
  let toSet : P × P × P × P → Finset P := fun t => {t.1, t.2.1, t.2.2.1, t.2.2.2}
  have hmaps : ∀ t ∈ Q, toSet t ∈ A.powersetCard 4 := by
    rintro ⟨p, q, r, u⟩ ht
    simp only [Q, Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ⟨⟨hp, hq, hr, hu⟩, hpos, hneg⟩
    have hpq : p ≠ q := by rintro rfl; unfold side at hpos; linarith
    have hpr : p ≠ r := by rintro rfl; unfold side at hpos; linarith
    have hqr : q ≠ r := by rintro rfl; unfold side at hpos; linarith
    have hpu : p ≠ u := by rintro rfl; unfold side at hneg; linarith
    have hqu : q ≠ u := by rintro rfl; unfold side at hneg; linarith
    have hru : r ≠ u := by rintro rfl; linarith
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [toSet, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · dsimp only [toSet]
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr, hpu]),
        Finset.card_insert_of_notMem (by simp [hqr, hqu]),
        Finset.card_insert_of_notMem (by simp [hru]), Finset.card_singleton]
  have hfiber : ∀ T ∈ A.powersetCard 4,
      (Q.filter (fun t => toSet t = T)).card =
        ((T ×ˢ T ×ˢ T ×ˢ T).filter fun t =>
          0 < side t.1 t.2.1 t.2.2.1 ∧ side t.1 t.2.1 t.2.2.2 < 0).card := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rcases hT with ⟨hTA, hT4⟩
    congr 1
    ext ⟨p, q, r, u⟩
    simp only [Finset.mem_filter, Q, Finset.mem_product]
    constructor
    · rintro ⟨⟨_, hpos, hneg⟩, hset⟩
      have hp : p ∈ T := by rw [← hset]; simp [toSet]
      have hq : q ∈ T := by rw [← hset]; simp [toSet]
      have hr : r ∈ T := by rw [← hset]; simp [toSet]
      have hu : u ∈ T := by rw [← hset]; simp [toSet]
      exact ⟨⟨hp, hq, hr, hu⟩, hpos, hneg⟩
    · rintro ⟨⟨hp, hq, hr, hu⟩, hpos, hneg⟩
      have hpq : p ≠ q := by rintro rfl; unfold side at hpos; linarith
      have hpr : p ≠ r := by rintro rfl; unfold side at hpos; linarith
      have hqr : q ≠ r := by rintro rfl; unfold side at hpos; linarith
      have hpu : p ≠ u := by rintro rfl; unfold side at hneg; linarith
      have hqu : q ≠ u := by rintro rfl; unfold side at hneg; linarith
      have hru : r ≠ u := by rintro rfl; linarith
      have hsub : toSet (p, q, r, u) ⊆ T := by
        intro x hx
        simp only [toSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard4 : (toSet (p, q, r, u)).card = 4 := by
        dsimp only [toSet]
        rw [Finset.card_insert_of_notMem (by simp [hpq, hpr, hpu]),
          Finset.card_insert_of_notMem (by simp [hqr, hqu]),
          Finset.card_insert_of_notMem (by simp [hru]), Finset.card_singleton]
      exact ⟨⟨⟨hTA hp, hTA hq, hTA hr, hTA hu⟩, hpos, hneg⟩,
        Finset.eq_of_subset_of_card_le hsub (by omega)⟩
  have hQ_sum : Q.card = ∑ T ∈ A.powersetCard 4,
      ((T ×ˢ T ×ˢ T ×ˢ T).filter fun t =>
        0 < side t.1 t.2.1 t.2.2.1 ∧ side t.1 t.2.1 t.2.2.2 < 0).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_congr rfl hfiber
  have hrect : 2 * rectCross A = ∑ T ∈ A.powersetCard 4,
      (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 2 else 0) := by
    unfold rectCross
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum_eq_Q, hQ_sum, hrect, ← Finset.sum_add_distrib]
  have heach : ∀ T ∈ A.powersetCard 4,
      (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 2 else 0) +
        ((T ×ˢ T ×ˢ T ×ˢ T).filter fun t =>
          0 < side t.1 t.2.1 t.2.2.1 ∧ side t.1 t.2.1 t.2.2.2 < 0).card = 6 := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    exact CrossingH1.four_set_contribution hA hT.1 hT.2
  rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]
