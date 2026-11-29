import OMAStatements.S_oeis_a194772

/-!
# Three-color lower triangular arrays with at most one unequal neighbor

Source: https://oeis.org/A194772. R. H. Hardin (2011) defined the arrays
and gave the empirical recurrence. Colin Barker (2018) conjectured the
generating function and the two parity formulas.

We prove all four parts via an S_3 orbit reduction to raw colorings, an
exact bijection between raw colorings and valid horizontal/vertical cut
pairs, and a Jacobsthal convolution closed form.
-/

namespace OMA.P_oeis_a194772

open OMA.S_oeis_a194772

private def RawValid {m : ℕ} (w : Cell m → Fin 3) : Prop :=
  ∀ u, Nat.card {v : Cell m // neighbors u v ∧ w u ≠ w v} ≤ 1

private def RowMajorNew {m : ℕ} (w : Cell m → Fin 3) : Prop :=
  ∀ u c, c < w u → ∃ v : Cell m,
    m * v.val.1.val + v.val.2.val < m * u.val.1.val + u.val.2.val ∧ w v = c

private noncomputable def raw (m : ℕ) : ℕ :=
  Nat.card {w : Cell m → Fin 3 // RawValid w}

private def cellIdx {m : ℕ} (u : Cell m) : ℕ :=
  m * u.val.1.val + u.val.2.val

private lemma cellIdx_injective {m : ℕ} : Function.Injective (@cellIdx m) := by
  intro u v h
  have hu := u.val.2.isLt
  have hv := v.val.2.isLt
  unfold cellIdx at h
  have hr : u.val.1.val = v.val.1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : m * (u.val.1.val + 1) ≤ m * v.val.1.val := Nat.mul_le_mul_left m hlt
      rw [mul_add, mul_one] at hmul; omega
    · have hmul : m * (v.val.1.val + 1) ≤ m * u.val.1.val := Nat.mul_le_mul_left m hgt
      rw [mul_add, mul_one] at hmul; omega
  have hc : u.val.2.val = v.val.2.val := by rw [hr] at h; omega
  apply Subtype.ext
  exact Prod.ext (Fin.ext hr) (Fin.ext hc)

private lemma rawValid_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin 3)) {w : Cell m → Fin 3}
    (hw : RawValid w) : RawValid (σ ∘ w) := by
  intro u
  have heq : {v : Cell m // neighbors u v ∧ (σ ∘ w) u ≠ (σ ∘ w) v} =
      {v : Cell m // neighbors u v ∧ w u ≠ w v} := by
    congr 1; ext v
    exact and_congr_right fun _ => σ.injective.ne_iff
  rw [heq]
  exact hw u

private lemma perm_fin3_unique {a b : Fin 3} (hab : a ≠ b) (σ τ : Equiv.Perm (Fin 3))
    (ha : σ a = τ a) (hb : σ b = τ b) : σ = τ := by
  ext x
  by_cases hxa : x = a
  · rw [hxa, ha]
  by_cases hxb : x = b
  · rw [hxb, hb]
  have h1 : σ x ≠ σ a := σ.injective.ne hxa
  have h2 : σ x ≠ σ b := σ.injective.ne hxb
  have h3 : τ x ≠ τ a := τ.injective.ne hxa
  have h4 : τ x ≠ τ b := τ.injective.ne hxb
  rw [ha] at h1; rw [hb] at h2
  have h5 : τ a ≠ τ b := τ.injective.ne hab
  fin_cases x <;> fin_cases a <;> fin_cases b <;> omega

private lemma exists_perm_fin3 {a b : Fin 3} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 3), σ a = 0 ∧ σ b = 1 := by
  fin_cases a <;> fin_cases b
  · contradiction
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  · contradiction
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
  · contradiction

private lemma exists_unique_perm_rowMajor {m : ℕ} (hm : 1 ≤ m) {w : Cell m → Fin 3}
    (hnc : ∃ u v, w u ≠ w v) :
    ∃! σ : Equiv.Perm (Fin 3), RowMajorNew (σ ∘ w) := by
  let u0 : Cell m := ⟨(⟨0, hm⟩, ⟨0, hm⟩), le_rfl⟩
  have hu0_idx : cellIdx u0 = 0 := by simp [cellIdx, u0]
  have hne_u0 : ∃ u : Cell m, w u ≠ w u0 := by
    rcases hnc with ⟨u, v, huv⟩
    by_cases h1 : w u = w u0
    · exact ⟨v, fun h2 => huv (h1.trans h2.symm)⟩
    · exact ⟨u, h1⟩
  let S : Finset (Cell m) := Finset.univ.filter (fun u => w u ≠ w u0)
  have hS : S.Nonempty := by
    rcases hne_u0 with ⟨u, hu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  obtain ⟨u1, hu1_mem, hu1_min⟩ := S.exists_min_image cellIdx hS
  have hu1_ne : w u1 ≠ w u0 := (Finset.mem_filter.mp hu1_mem).2
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_fin3 hu1_ne.symm
  refine ⟨σ, ?_, ?_⟩
  · intro u c hc
    simp only [Function.comp_apply] at hc
    have hcu : c.val < (σ (w u)).val := hc
    have hc_cases : c = 0 ∨ c = 1 := by omega
    rcases hc_cases with rfl | rfl
    · refine ⟨u0, ?_, hσ0⟩
      have hu_ne : u ≠ u0 := by
        intro heq; rw [heq, hσ0] at hc; exact Fin.not_lt_zero _ hc
      have : cellIdx u ≠ 0 := by
        intro h0; exact hu_ne (cellIdx_injective (h0.trans hu0_idx.symm))
      change cellIdx u0 < cellIdx u
      omega
    · refine ⟨u1, ?_, hσ1⟩
      have hwu_ne0 : w u ≠ w u0 := by
        intro heq; rw [heq, hσ0] at hc; exact Fin.not_lt_zero _ hc
      have hwu_ne1 : w u ≠ w u1 := by
        intro heq; rw [heq, hσ1] at hc; exact lt_irrefl _ hc
      have hle : cellIdx u1 ≤ cellIdx u :=
        hu1_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hwu_ne0⟩)
      have hne : u1 ≠ u := fun heq => hwu_ne1 (congrArg w heq.symm)
      have hne_idx : cellIdx u1 ≠ cellIdx u := fun h => hne (cellIdx_injective h)
      change cellIdx u1 < cellIdx u
      omega
  · intro τ hτ
    have hτ0 : τ (w u0) = 0 := by
      by_contra hne
      have hpos : (0 : Fin 3) < τ (w u0) := Fin.pos_of_ne_zero hne
      obtain ⟨v, hv, _⟩ := hτ u0 0 hpos
      change cellIdx v < cellIdx u0 at hv
      omega
    have hτ1 : τ (w u1) = 1 := by
      have hne0 : τ (w u1) ≠ 0 := by
        rw [← hτ0]; exact τ.injective.ne hu1_ne
      by_contra hne1
      have h2 : τ (w u1) = 2 := by
        have hlt3 := (τ (w u1)).isLt
        have hv0 : (τ (w u1)).val ≠ 0 := fun h => hne0 (Fin.ext h)
        have hv1 : (τ (w u1)).val ≠ 1 := fun h => hne1 (Fin.ext h)
        exact Fin.ext (by omega)
      have hlt : (1 : Fin 3) < τ (w u1) := by rw [h2]; decide
      obtain ⟨v, hv, hv1⟩ := hτ u1 1 hlt
      simp only [Function.comp_apply] at hv1
      have hwv_ne0 : w v ≠ w u0 := by
        intro heq; rw [heq, hτ0] at hv1; exact absurd hv1 (by decide)
      have hle : cellIdx u1 ≤ cellIdx v :=
        hu1_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hwv_ne0⟩)
      change cellIdx v < cellIdx u1 at hv
      omega
    exact perm_fin3_unique hu1_ne.symm τ σ (hτ0.trans hσ0.symm) (hτ1.trans hσ1.symm)

private lemma six_mul_valid_eq_raw_add_three {m : ℕ} (hm : 1 ≤ m) :
    6 * Nat.card {w : Cell m → Fin 3 // valid w} = raw m + 3 := by
  let IsConst (w : Cell m → Fin 3) : Prop := ∀ u v, w u = w v
  let R := {w : Cell m → Fin 3 // RawValid w}
  let V := {w : Cell m → Fin 3 // valid w}
  let RC := {w : R // IsConst w.1}
  let RNC := {w : R // ¬ IsConst w.1}
  let VC := {w : V // IsConst w.1}
  let VNC := {w : V // ¬ IsConst w.1}
  have hR_split : Nat.card R = Nat.card RC + Nat.card RNC := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun w : R => IsConst w.1)).symm
  have hV_split : Nat.card V = Nat.card VC + Nat.card VNC := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun w : V => IsConst w.1)).symm
  let u0 : Cell m := ⟨(⟨0, hm⟩, ⟨0, hm⟩), le_rfl⟩
  have hRC_card : Nat.card RC = 3 := by
    have e : RC ≃ Fin 3 :=
      { toFun := fun w => w.1.1 u0
        invFun := fun c => ⟨⟨fun _ => c, fun u => by
          have : IsEmpty {v : Cell m // neighbors u v ∧ c ≠ c} := ⟨fun x => x.2.2 rfl⟩
          simp⟩, fun _ _ => rfl⟩
        left_inv := fun w => by
          apply Subtype.ext; apply Subtype.ext; funext u; exact (w.2 u u0).symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_fin]
  have hVC_card : Nat.card VC = 1 := by
    have e : VC ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨fun _ => 0, ⟨fun u => by
          have : IsEmpty {v : Cell m // neighbors u v ∧ (0 : Fin 3) ≠ 0} := ⟨fun x => x.2.2 rfl⟩
          simp, fun _ c hc => absurd hc (Fin.not_lt_zero c)⟩⟩, fun _ _ => rfl⟩
        left_inv := fun w => by
          apply Subtype.ext; apply Subtype.ext; funext u
          have hu0 : w.1.1 u0 = 0 := by
            by_contra hne
            obtain ⟨v, hv, _⟩ := w.1.2.2 u0 0 (Fin.pos_of_ne_zero hne)
            change cellIdx v < cellIdx u0 at hv
            have : cellIdx u0 = 0 := by simp [cellIdx, u0]
            omega
          exact ((w.2 u u0).trans hu0).symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  have hNC_card : Nat.card RNC = 6 * Nat.card VNC := by
    have hperm6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
    rw [← hperm6, ← Nat.card_prod]
    classical
    have hnc_ex : ∀ w : RNC, ∃ u v, w.1.1 u ≠ w.1.1 v := fun w => by
      have h := w.2; dsimp [IsConst] at h; push Not at h; exact h
    let pickPerm : RNC → Equiv.Perm (Fin 3) := fun w =>
      (exists_unique_perm_rowMajor hm (hnc_ex w)).choose
    have hpick_spec : ∀ w : RNC, RowMajorNew (pickPerm w ∘ w.1.1) := fun w =>
      (exists_unique_perm_rowMajor hm (hnc_ex w)).choose_spec.1
    have hpick_uniq : ∀ (w : RNC) (τ : Equiv.Perm (Fin 3)),
        RowMajorNew (τ ∘ w.1.1) → τ = pickPerm w := fun w τ hτ =>
      (exists_unique_perm_rowMajor hm (hnc_ex w)).choose_spec.2 τ hτ
    let e : Equiv.Perm (Fin 3) × VNC ≃ RNC :=
      { toFun := fun ⟨σ, w⟩ =>
          ⟨⟨σ ∘ w.1.1, rawValid_comp_perm σ w.1.2.1⟩, fun hc => w.2 fun u v =>
            σ.injective (hc u v)⟩
        invFun := fun w =>
          ((pickPerm w).symm,
            ⟨⟨pickPerm w ∘ w.1.1, rawValid_comp_perm (pickPerm w) w.1.2, hpick_spec w⟩,
             fun hc => w.2 fun u v => (pickPerm w).injective (hc u v)⟩)
        left_inv := fun ⟨σ, w⟩ => by
          have hw_nc : ¬ IsConst (σ ∘ w.1.1) := fun hc => w.2 fun u v => σ.injective (hc u v)
          let r : RNC := ⟨⟨σ ∘ w.1.1, rawValid_comp_perm σ w.1.2.1⟩, hw_nc⟩
          have hσ : σ.symm = pickPerm r := by
            apply hpick_uniq r σ.symm
            have : σ.symm ∘ (σ ∘ w.1.1) = w.1.1 := by ext u; simp
            rw [this]; exact w.1.2.2
          apply Prod.ext
          · simp [r, ← hσ]
          · apply Subtype.ext; apply Subtype.ext; ext u
            simp [r, ← hσ]
        right_inv := fun w => by
          apply Subtype.ext; apply Subtype.ext; ext u; simp }
    exact (Nat.card_congr e).symm
  change 6 * Nat.card V = Nat.card R + 3
  omega

-- Part 2: Exact (H, V) cut bijection for raw m

private lemma eq_of_ne_neighbor {m : ℕ} {w : Cell m → Fin 3} (hw : RawValid w)
    {u v1 v2 : Cell m} (h1 : neighbors u v1) (h2 : neighbors u v2)
    (hne : v1 ≠ v2) (hw1 : w u ≠ w v1) : w u = w v2 := by
  by_contra hw2
  have hle := hw u
  have hsub : Subsingleton {v : Cell m // neighbors u v ∧ w u ≠ w v} :=
    (Finite.card_le_one_iff_subsingleton).mp hle
  have := hsub.elim ⟨v1, h1, hw1⟩ ⟨v2, h2, hw2⟩
  exact hne (congrArg Subtype.val this)

private def mkCell {m : ℕ} (r c : ℕ) (hr : r < m) (hcr : c ≤ r) : Cell m :=
  ⟨(⟨r, hr⟩, ⟨c, lt_of_le_of_lt hcr hr⟩), hcr⟩

private lemma neighbors_mkCell_v {m : ℕ} (r c : ℕ) (hr : r + 1 < m) (hcr : c ≤ r) :
    neighbors (mkCell r c (by omega) hcr) (mkCell (r + 1) c hr (by omega)) := by
  simp [neighbors, mkCell, Nat.dist]

private lemma neighbors_mkCell_h {m : ℕ} (r c : ℕ) (hr : r < m) (hcr : c + 1 ≤ r) :
    neighbors (mkCell r c hr (by omega)) (mkCell r (c + 1) hr hcr) := by
  simp [neighbors, mkCell, Nat.dist]

private lemma neighbors_symm {m : ℕ} {u v : Cell m} (h : neighbors u v) : neighbors v u := by
  simpa [neighbors, Nat.dist_comm] using h

private lemma row_const_of_vert_ne {m : ℕ} {w : Cell m → Fin 3} (hw : RawValid w)
    {r c : ℕ} (hr : r + 1 < m) (hcr : c ≤ r)
    (hne : w (mkCell r c (by omega) hcr) ≠ w (mkCell (r + 1) c hr (by omega))) :
    (∀ c' (hc' : c' ≤ r), w (mkCell r c' (by omega) hc') = w (mkCell r c (by omega) hcr) ∧
      w (mkCell (r + 1) c' hr (by omega)) = w (mkCell (r + 1) c hr (by omega))) ∧
    w (mkCell (r + 1) (r + 1) hr le_rfl) = w (mkCell (r + 1) c hr (by omega)) := by
  have step_right : ∀ k (hk : k + 1 ≤ r),
      w (mkCell r k (by omega) (by omega)) ≠ w (mkCell (r + 1) k hr (by omega)) →
      w (mkCell r (k + 1) (by omega) hk) = w (mkCell r k (by omega) (by omega)) ∧
      w (mkCell (r + 1) (k + 1) hr (by omega)) = w (mkCell (r + 1) k hr (by omega)) := by
    intro k hk hne_k
    constructor
    · exact (eq_of_ne_neighbor hw (neighbors_mkCell_v r k hr (by omega))
        (neighbors_mkCell_h r k (by omega) hk) (by intro h; simp [mkCell] at h) hne_k).symm
    · exact (eq_of_ne_neighbor hw (neighbors_symm (neighbors_mkCell_v r k hr (by omega)))
        (neighbors_mkCell_h (r + 1) k hr (by omega)) (by intro h; simp [mkCell] at h) hne_k.symm).symm
  have step_left : ∀ k (hk : k + 1 ≤ r),
      w (mkCell r (k + 1) (by omega) hk) ≠ w (mkCell (r + 1) (k + 1) hr (by omega)) →
      w (mkCell r k (by omega) (by omega)) = w (mkCell r (k + 1) (by omega) hk) ∧
      w (mkCell (r + 1) k hr (by omega)) = w (mkCell (r + 1) (k + 1) hr (by omega)) := by
    intro k hk hne_k
    constructor
    · exact (eq_of_ne_neighbor hw (neighbors_mkCell_v r (k + 1) hr hk)
        (neighbors_symm (neighbors_mkCell_h r k (by omega) hk))
        (by intro h; simp [mkCell] at h) hne_k).symm
    · exact (eq_of_ne_neighbor hw (neighbors_symm (neighbors_mkCell_v r (k + 1) hr hk))
        (neighbors_symm (neighbors_mkCell_h (r + 1) k hr (by omega)))
        (by intro h; simp [mkCell] at h) hne_k.symm).symm
  have hright : ∀ d (hd : c + d ≤ r),
      w (mkCell r (c + d) (by omega) hd) = w (mkCell r c (by omega) hcr) ∧
      w (mkCell (r + 1) (c + d) hr (by omega)) = w (mkCell (r + 1) c hr (by omega)) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hne_d : w (mkCell r (c + d) (by omega) (by omega)) ≠
          w (mkCell (r + 1) (c + d) hr (by omega)) := by rw [h1, h2]; exact hne
      obtain ⟨s1, s2⟩ := step_right (c + d) hd hne_d
      exact ⟨s1.trans h1, s2.trans h2⟩
  have hleft : ∀ d (hd : d ≤ c),
      w (mkCell r (c - d) (by omega) (by omega)) = w (mkCell r c (by omega) hcr) ∧
      w (mkCell (r + 1) (c - d) hr (by omega)) = w (mkCell (r + 1) c hr (by omega)) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hsub : c - (d + 1) + 1 = c - d := by omega
      have hne_d : w (mkCell r (c - (d + 1) + 1) (by omega) (by omega)) ≠
          w (mkCell (r + 1) (c - (d + 1) + 1) hr (by omega)) := by
        convert hne using 1
        · simp only [hsub]; exact h1
        · simp only [hsub]; exact h2
      obtain ⟨s1, s2⟩ := step_left (c - (d + 1)) (by omega) hne_d
      refine ⟨s1.trans ?_, s2.trans ?_⟩
      · simp only [hsub]; exact h1
      · simp only [hsub]; exact h2
  have hall : ∀ c' (hc' : c' ≤ r),
      w (mkCell r c' (by omega) hc') = w (mkCell r c (by omega) hcr) ∧
      w (mkCell (r + 1) c' hr (by omega)) = w (mkCell (r + 1) c hr (by omega)) := by
    intro c' hc'
    rcases le_total c c' with hle | hle
    · have := hright (c' - c) (by omega)
      convert this using 2 <;> simp [mkCell, Nat.add_sub_of_le hle]
    · have := hleft (c - c') (by omega)
      convert this using 2 <;> simp [mkCell, Nat.sub_sub_self hle]
  refine ⟨hall, ?_⟩
  obtain ⟨hr1, hr2⟩ := hall r le_rfl
  have hne_r : w (mkCell (r + 1) r hr (by omega)) ≠ w (mkCell r r (by omega) le_rfl) := by
    rw [hr1, hr2]; exact hne.symm
  have hdiag := eq_of_ne_neighbor hw
    (neighbors_symm (neighbors_mkCell_v r r hr le_rfl))
    (neighbors_mkCell_h (r + 1) r hr le_rfl)
    (by intro h; simp [mkCell] at h) hne_r
  exact hdiag.symm.trans hr2

private lemma col_const_of_horiz_ne {m : ℕ} {w : Cell m → Fin 3} (hw : RawValid w)
    {r c : ℕ} (hr : r < m) (hcr : c + 1 ≤ r)
    (hne : w (mkCell r c hr (by omega)) ≠ w (mkCell r (c + 1) hr hcr)) :
    (∀ r' (hr' : r' < m) (hcr' : c + 1 ≤ r'),
      w (mkCell r' c hr' (by omega)) = w (mkCell r c hr (by omega)) ∧
      w (mkCell r' (c + 1) hr' hcr') = w (mkCell r (c + 1) hr hcr)) ∧
    w (mkCell c c (by omega) le_rfl) = w (mkCell r c hr (by omega)) := by
  have step_down : ∀ k (hk : k + 1 < m) (hck : c + 1 ≤ k),
      w (mkCell k c (by omega) (by omega)) ≠ w (mkCell k (c + 1) (by omega) hck) →
      w (mkCell (k + 1) c hk (by omega)) = w (mkCell k c (by omega) (by omega)) ∧
      w (mkCell (k + 1) (c + 1) hk (by omega)) = w (mkCell k (c + 1) (by omega) hck) := by
    intro k hk hck hne_k
    constructor
    · exact (eq_of_ne_neighbor hw (neighbors_mkCell_h k c (by omega) hck)
        (neighbors_mkCell_v k c hk (by omega)) (by intro h; simp [mkCell] at h) hne_k).symm
    · exact (eq_of_ne_neighbor hw (neighbors_symm (neighbors_mkCell_h k c (by omega) hck))
        (neighbors_mkCell_v k (c + 1) hk hck) (by intro h; simp [mkCell] at h) hne_k.symm).symm
  have step_up : ∀ k (hk : k + 1 < m) (hck : c + 1 ≤ k),
      w (mkCell (k + 1) c hk (by omega)) ≠ w (mkCell (k + 1) (c + 1) hk (by omega)) →
      w (mkCell k c (by omega) (by omega)) = w (mkCell (k + 1) c hk (by omega)) ∧
      w (mkCell k (c + 1) (by omega) hck) = w (mkCell (k + 1) (c + 1) hk (by omega)) := by
    intro k hk hck hne_k
    constructor
    · exact (eq_of_ne_neighbor hw (neighbors_mkCell_h (k + 1) c hk (by omega))
        (neighbors_symm (neighbors_mkCell_v k c hk (by omega)))
        (by intro h; simp [mkCell] at h) hne_k).symm
    · exact (eq_of_ne_neighbor hw (neighbors_symm (neighbors_mkCell_h (k + 1) c hk (by omega)))
        (neighbors_symm (neighbors_mkCell_v k (c + 1) hk hck))
        (by intro h; simp [mkCell] at h) hne_k.symm).symm
  have hdown : ∀ d (hd : r + d < m),
      w (mkCell (r + d) c hd (by omega)) = w (mkCell r c hr (by omega)) ∧
      w (mkCell (r + d) (c + 1) hd (by omega)) = w (mkCell r (c + 1) hr hcr) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hne_d : w (mkCell (r + d) c (by omega) (by omega)) ≠
          w (mkCell (r + d) (c + 1) (by omega) (by omega)) := by rw [h1, h2]; exact hne
      obtain ⟨s1, s2⟩ := step_down (r + d) hd (by omega) hne_d
      exact ⟨s1.trans h1, s2.trans h2⟩
  have hup : ∀ d (hd : c + 1 + d ≤ r),
      w (mkCell (r - d) c (by omega) (by omega)) = w (mkCell r c hr (by omega)) ∧
      w (mkCell (r - d) (c + 1) (by omega) (by omega)) = w (mkCell r (c + 1) hr hcr) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hsub : r - (d + 1) + 1 = r - d := by omega
      have hne_d : w (mkCell (r - (d + 1) + 1) c (by omega) (by omega)) ≠
          w (mkCell (r - (d + 1) + 1) (c + 1) (by omega) (by omega)) := by
        convert hne using 1
        · simp only [hsub]; exact h1
        · simp only [hsub]; exact h2
      obtain ⟨s1, s2⟩ := step_up (r - (d + 1)) (by omega) (by omega) hne_d
      refine ⟨s1.trans ?_, s2.trans ?_⟩
      · simp only [hsub]; exact h1
      · simp only [hsub]; exact h2
  have hall : ∀ r' (hr' : r' < m) (hcr' : c + 1 ≤ r'),
      w (mkCell r' c hr' (by omega)) = w (mkCell r c hr (by omega)) ∧
      w (mkCell r' (c + 1) hr' hcr') = w (mkCell r (c + 1) hr hcr) := by
    intro r' hr' hcr'
    rcases le_total r r' with hle | hle
    · have := hdown (r' - r) (by omega)
      convert this using 2 <;> simp [mkCell, Nat.add_sub_of_le hle]
    · have := hup (r - r') (by omega)
      convert this using 2 <;> simp [mkCell, Nat.sub_sub_self hle]
  refine ⟨hall, ?_⟩
  obtain ⟨hc1, hc2⟩ := hall (c + 1) (by omega) le_rfl
  have hne_c : w (mkCell (c + 1) c (by omega) (by omega)) ≠
      w (mkCell (c + 1) (c + 1) (by omega) le_rfl) := by
    rw [hc1, hc2]; exact hne
  have hdiag := eq_of_ne_neighbor hw
    (neighbors_mkCell_h (c + 1) c (by omega) le_rfl)
    (neighbors_symm (neighbors_mkCell_v c c (by omega) le_rfl))
    (by intro h; simp [mkCell] at h) hne_c
  exact hdiag.symm.trans hc1

private def IsIndep {k : ℕ} (S : Finset (Fin k)) : Prop :=
  ∀ i ∈ S, ∀ j : Fin k, j.val = i.val + 1 → j ∉ S

private instance {k : ℕ} (S : Finset (Fin k)) : Decidable (IsIndep S) := by
  unfold IsIndep; infer_instance

private abbrev ValidCutPair (m : ℕ) :=
  {p : Finset (Fin (m - 1)) × Finset (Fin (m - 1)) //
    IsIndep p.1 ∧ IsIndep p.2 ∧ ∀ i ∈ p.1, ∀ j ∈ p.2, i.val < j.val}

private def stepFin3 (b : Fin 2) : Fin 3 := ⟨b.val + 1, by omega⟩

private lemma stepFin3_ne_zero (b : Fin 2) : stepFin3 b ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [stepFin3] at this

private def unstepFin3 (x : Fin 3) : Fin 2 := ⟨x.val - 1, by omega⟩

private lemma stepFin3_unstepFin3 {x : Fin 3} (hx : x ≠ 0) : stepFin3 (unstepFin3 x) = x := by
  ext; simp [stepFin3, unstepFin3]
  have : x.val ≠ 0 := fun h => hx (Fin.ext h)
  omega

private lemma unstepFin3_stepFin3 (b : Fin 2) : unstepFin3 (stepFin3 b) = b := by
  ext; simp [stepFin3, unstepFin3]

private def cutH {m : ℕ} (hm : 1 ≤ m) (w : Cell m → Fin 3) : Finset (Fin (m - 1)) :=
  Finset.univ.filter fun i =>
    w (mkCell i.val 0 (by omega) (Nat.zero_le _)) ≠
    w (mkCell (i.val + 1) 0 (by omega) (Nat.zero_le _))

private def cutV {m : ℕ} (hm : 1 ≤ m) (w : Cell m → Fin 3) : Finset (Fin (m - 1)) :=
  Finset.univ.filter fun j =>
    w (mkCell (m - 1) j.val (by omega) (by omega)) ≠
    w (mkCell (m - 1) (j.val + 1) (by omega) (by omega))

private lemma cutHV_valid {m : ℕ} (hm : 1 ≤ m) {w : Cell m → Fin 3} (hw : RawValid w) :
    IsIndep (cutH hm w) ∧ IsIndep (cutV hm w) ∧
    ∀ i ∈ cutH hm w, ∀ j ∈ cutV hm w, i.val < j.val := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj hj_mem
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj_mem).2
    have hneq := eq_of_ne_neighbor hw
      (neighbors_symm (neighbors_mkCell_v i.val 0 (by omega) (Nat.zero_le _)))
      (neighbors_mkCell_v (i.val + 1) 0 (by omega) (Nat.zero_le _))
      (by intro h; simp [mkCell] at h; omega) hi'.symm
    apply hj'
    convert hneq using 2 <;> simp [mkCell, hj]
  · intro i hi j hj hj_mem
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj_mem).2
    have hneq := eq_of_ne_neighbor hw
      (neighbors_symm (neighbors_mkCell_h (m - 1) i.val (by omega) (by omega)))
      (neighbors_mkCell_h (m - 1) (i.val + 1) (by omega) (by omega))
      (by intro h; simp [mkCell] at h; omega) hi'.symm
    apply hj'
    convert hneq using 2 <;> simp [mkCell, hj]
  · intro i hi j hj
    by_contra hle
    push Not at hle
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    obtain ⟨hrow, hrow_diag⟩ := row_const_of_vert_ne hw (by omega) (Nat.zero_le _) hi'
    obtain ⟨hcol, _⟩ := col_const_of_horiz_ne hw (by omega) (by omega) hj'
    have h1 := (hcol (i.val + 1) (by omega) (by omega)).1
    have h2 := (hcol (i.val + 1) (by omega) (by omega)).2
    have hrow_j : w (mkCell (i.val + 1) j.val (by omega) (by omega)) =
        w (mkCell (i.val + 1) 0 (by omega) (Nat.zero_le _)) := (hrow j.val hle).2
    have hrow_j1 : w (mkCell (i.val + 1) (j.val + 1) (by omega) (by omega)) =
        w (mkCell (i.val + 1) 0 (by omega) (Nat.zero_le _)) := by
      by_cases hlt : j.val + 1 ≤ i.val
      · exact (hrow (j.val + 1) hlt).2
      · have heq : j.val + 1 = i.val + 1 := by omega
        convert hrow_diag using 2; simp [mkCell, heq]
    exact hj' (h1.symm.trans (hrow_j.trans (hrow_j1.symm.trans h2)))

private def evalCut {m : ℕ} (HV : ValidCutPair m) (c0 : Fin 3)
    (fH : HV.1.1 → Fin 2) (fV : HV.1.2 → Fin 2) (u : Cell m) : Fin 3 :=
  c0 +
  (∑ i ∈ HV.1.1.attach.filter (fun i => u.val.1.val ≤ i.1.val), stepFin3 (fH i)) +
  (∑ j ∈ HV.1.2.attach.filter (fun j => j.1.val < u.val.2.val), stepFin3 (fV j))

private lemma evalCut_diff_v {m : ℕ} (HV : ValidCutPair m) (c0 : Fin 3)
    (fH : HV.1.1 → Fin 2) (fV : HV.1.2 → Fin 2)
    {r c : ℕ} (hr : r + 1 < m) (hcr : c ≤ r) :
    evalCut HV c0 fH fV (mkCell r c (by omega) hcr) -
    evalCut HV c0 fH fV (mkCell (r + 1) c hr (by omega)) =
    if h : ⟨r, by omega⟩ ∈ HV.1.1 then stepFin3 (fH ⟨⟨r, by omega⟩, h⟩) else 0 := by
  unfold evalCut mkCell
  simp only
  have hdiff : ∀ (a b c d : Fin 3), (a + b + d) - (a + c + d) = b - c := by
    intro a b c d; abel
  rw [hdiff]
  by_cases h : (⟨r, by omega⟩ : Fin (m - 1)) ∈ HV.1.1
  · rw [dif_pos h]
    let x : {i // i ∈ HV.1.1} := ⟨⟨r, by omega⟩, h⟩
    have hmem : x ∉ HV.1.1.attach.filter (fun i => r + 1 ≤ i.1.val) := by
      simp [x]
    have hfilt : HV.1.1.attach.filter (fun i => r ≤ i.1.val) =
        insert x (HV.1.1.attach.filter (fun i => r + 1 ≤ i.1.val)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert, x]
      constructor
      · intro hy
        rcases eq_or_lt_of_le hy with heq | hlt
        · left; apply Subtype.ext; exact Fin.ext heq.symm
        · right; omega
      · rintro (rfl | hy)
        · exact le_rfl
        · omega
    rw [hfilt, Finset.sum_insert hmem]; abel
  · rw [dif_neg h]
    have hfilt : HV.1.1.attach.filter (fun i => r ≤ i.1.val) =
        HV.1.1.attach.filter (fun i => r + 1 ≤ i.1.val) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · intro hy
        rcases eq_or_lt_of_le hy with heq | hlt
        · exfalso; apply h; convert y.2
        · omega
      · intro hy; omega
    rw [hfilt, sub_self]

private lemma evalCut_diff_h {m : ℕ} (HV : ValidCutPair m) (c0 : Fin 3)
    (fH : HV.1.1 → Fin 2) (fV : HV.1.2 → Fin 2)
    {r c : ℕ} (hr : r < m) (hcr : c + 1 ≤ r) :
    evalCut HV c0 fH fV (mkCell r (c + 1) hr hcr) -
    evalCut HV c0 fH fV (mkCell r c hr (by omega)) =
    if h : ⟨c, by omega⟩ ∈ HV.1.2 then stepFin3 (fV ⟨⟨c, by omega⟩, h⟩) else 0 := by
  unfold evalCut mkCell
  simp only
  have hdiff : ∀ (a b c d : Fin 3), (a + b + c) - (a + b + d) = c - d := by
    intro a b c d; abel
  rw [hdiff]
  by_cases h : (⟨c, by omega⟩ : Fin (m - 1)) ∈ HV.1.2
  · rw [dif_pos h]
    let x : {j // j ∈ HV.1.2} := ⟨⟨c, by omega⟩, h⟩
    have hmem : x ∉ HV.1.2.attach.filter (fun j => j.1.val < c) := by
      simp [x]
    have hfilt : HV.1.2.attach.filter (fun j => j.1.val < c + 1) =
        insert x (HV.1.2.attach.filter (fun j => j.1.val < c)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert, x]
      constructor
      · intro hy
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hy) with heq | hlt
        · left; apply Subtype.ext; exact Fin.ext heq
        · right; exact hlt
      · rintro (rfl | hy)
        · exact Nat.lt_succ_self _
        · omega
    rw [hfilt, Finset.sum_insert hmem]; abel
  · rw [dif_neg h]
    have hfilt : HV.1.2.attach.filter (fun j => j.1.val < c + 1) =
        HV.1.2.attach.filter (fun j => j.1.val < c) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · intro hy
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hy) with heq | hlt
        · exfalso; apply h
          have hy_eq : (⟨c, by omega⟩ : Fin (m - 1)) = y.1 := Fin.ext heq.symm
          rw [hy_eq]; exact y.2
        · exact hlt
      · intro hy; omega
    rw [hfilt, sub_self]

private lemma evalCut_rawValid {m : ℕ} (HV : ValidCutPair m) (c0 : Fin 3)
    (fH : HV.1.1 → Fin 2) (fV : HV.1.2 → Fin 2) :
    RawValid (evalCut HV c0 fH fV) := by
  intro u
  rw [Finite.card_le_one_iff_subsingleton]
  constructor
  rintro ⟨v1, hn1, hw1⟩ ⟨v2, hn2, hw2⟩
  apply Subtype.ext
  dsimp only
  have dir_cond : ∀ v : Cell m, neighbors u v → evalCut HV c0 fH fV u ≠ evalCut HV c0 fH fV v →
      (v.val.1.val + 1 = u.val.1.val ∧ v.val.2.val = u.val.2.val ∧
        ∃ h : v.val.1.val < m - 1, ⟨v.val.1.val, h⟩ ∈ HV.1.1) ∨
      (v.val.1.val = u.val.1.val + 1 ∧ v.val.2.val = u.val.2.val ∧
        ∃ h : u.val.1.val < m - 1, ⟨u.val.1.val, h⟩ ∈ HV.1.1) ∨
      (v.val.1.val = u.val.1.val ∧ v.val.2.val + 1 = u.val.2.val ∧
        ∃ h : v.val.2.val < m - 1, ⟨v.val.2.val, h⟩ ∈ HV.1.2) ∨
      (v.val.1.val = u.val.1.val ∧ v.val.2.val = u.val.2.val + 1 ∧
        ∃ h : u.val.2.val < m - 1, ⟨u.val.2.val, h⟩ ∈ HV.1.2) := by
    intro v hn hwne
    have hd : Nat.dist u.val.1.val v.val.1.val + Nat.dist u.val.2.val v.val.2.val = 1 := hn
    have hcases : (v.val.1.val + 1 = u.val.1.val ∧ v.val.2.val = u.val.2.val) ∨
        (v.val.1.val = u.val.1.val + 1 ∧ v.val.2.val = u.val.2.val) ∨
        (v.val.1.val = u.val.1.val ∧ v.val.2.val + 1 = u.val.2.val) ∨
        (v.val.1.val = u.val.1.val ∧ v.val.2.val = u.val.2.val + 1) := by
      unfold Nat.dist at hd; omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨h1, h2, by have := u.val.1.isLt; omega, ?_⟩
      have hdiff := evalCut_diff_v HV c0 fH fV (r := v.val.1.val) (c := v.val.2.val)
        (by have := u.val.1.isLt; omega) v.2
      have hsub : evalCut HV c0 fH fV (mkCell v.val.1.val v.val.2.val v.val.1.isLt v.2) -
          evalCut HV c0 fH fV (mkCell (v.val.1.val + 1) v.val.2.val (by have := u.val.1.isLt; omega) (by have := u.2; omega)) ≠ 0 := by
        apply sub_ne_zero.mpr
        have hv_eq : mkCell v.val.1.val v.val.2.val v.val.1.isLt v.2 = v := rfl
        have hu_eq : mkCell (v.val.1.val + 1) v.val.2.val (by have := u.val.1.isLt; omega) (by have := u.2; omega) = u := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkCell, h1, h2]
        rw [hv_eq, hu_eq]; exact hwne.symm
      rw [hdiff] at hsub
      by_contra hnot
      rw [dif_neg hnot] at hsub; exact hsub rfl
    · right; left; refine ⟨h1, h2, by have := v.val.1.isLt; omega, ?_⟩
      have hdiff := evalCut_diff_v HV c0 fH fV (r := u.val.1.val) (c := u.val.2.val)
        (by have := v.val.1.isLt; omega) u.2
      have hsub : evalCut HV c0 fH fV (mkCell u.val.1.val u.val.2.val u.val.1.isLt u.2) -
          evalCut HV c0 fH fV (mkCell (u.val.1.val + 1) u.val.2.val (by have := v.val.1.isLt; omega) (by have := u.2; omega)) ≠ 0 := by
        apply sub_ne_zero.mpr
        have hu_eq : mkCell u.val.1.val u.val.2.val u.val.1.isLt u.2 = u := rfl
        have hv_eq : mkCell (u.val.1.val + 1) u.val.2.val (by have := v.val.1.isLt; omega) (by have := u.2; omega) = v := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkCell, h1, h2]
        rw [hu_eq, hv_eq]; exact hwne
      rw [hdiff] at hsub
      by_contra hnot
      rw [dif_neg hnot] at hsub; exact hsub rfl
    · right; right; left; refine ⟨h1, h2, by have := u.val.2.isLt; omega, ?_⟩
      have hdiff := evalCut_diff_h HV c0 fH fV (r := u.val.1.val) (c := v.val.2.val)
        u.val.1.isLt (by have := u.2; omega)
      have hsub : evalCut HV c0 fH fV (mkCell u.val.1.val (v.val.2.val + 1) u.val.1.isLt (by have := u.2; omega)) -
          evalCut HV c0 fH fV (mkCell u.val.1.val v.val.2.val u.val.1.isLt (by have := u.2; omega)) ≠ 0 := by
        apply sub_ne_zero.mpr
        have hu_eq : mkCell u.val.1.val (v.val.2.val + 1) u.val.1.isLt (by have := u.2; omega) = u := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkCell, h2]
        have hv_eq : mkCell u.val.1.val v.val.2.val u.val.1.isLt (by have := u.2; omega) = v := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkCell, h1]
        rw [hu_eq, hv_eq]; exact hwne
      rw [hdiff] at hsub
      by_contra hnot
      rw [dif_neg hnot] at hsub; exact hsub rfl
    · right; right; right; refine ⟨h1, h2, by have := v.val.2.isLt; omega, ?_⟩
      have hdiff := evalCut_diff_h HV c0 fH fV (r := u.val.1.val) (c := u.val.2.val)
        u.val.1.isLt (by have := v.2; omega)
      have hsub : evalCut HV c0 fH fV (mkCell u.val.1.val (u.val.2.val + 1) u.val.1.isLt (by have := v.2; omega)) -
          evalCut HV c0 fH fV (mkCell u.val.1.val u.val.2.val u.val.1.isLt u.2) ≠ 0 := by
        apply sub_ne_zero.mpr
        have hv_eq : mkCell u.val.1.val (u.val.2.val + 1) u.val.1.isLt (by have := v.2; omega) = v := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkCell, h1, h2]
        have hu_eq : mkCell u.val.1.val u.val.2.val u.val.1.isLt u.2 = u := rfl
        rw [hv_eq, hu_eq]; exact hwne.symm
      rw [hdiff] at hsub
      by_contra hnot
      rw [dif_neg hnot] at hsub; exact hsub rfl
  have c1 := dir_cond v1 hn1 hw1
  have c2 := dir_cond v2 hn2 hw2
  have hu := u.2
  have hindH := HV.2.1
  have hindV := HV.2.2.1
  have hord := HV.2.2.2
  rcases c1 with ⟨a1, b1, hlt1, hm1⟩ | ⟨a1, b1, hlt1, hm1⟩ | ⟨a1, b1, hlt1, hm1⟩ | ⟨a1, b1, hlt1, hm1⟩ <;>
  rcases c2 with ⟨a2, b2, hlt2, hm2⟩ | ⟨a2, b2, hlt2, hm2⟩ | ⟨a2, b2, hlt2, hm2⟩ | ⟨a2, b2, hlt2, hm2⟩
  · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> omega
  · exfalso; exact hindH _ hm1 _ (by simp only; omega) hm2
  · exfalso; have := hord _ hm1 _ hm2; simp only at this; omega
  · exfalso; have := v2.2; have := hord _ hm1 _ hm2; simp only at this; omega
  · exfalso; exact hindH _ hm2 _ (by simp only; omega) hm1
  · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> omega
  · exfalso; have := hord _ hm1 _ hm2; simp only at this; omega
  · exfalso; have := v2.2; have := hord _ hm1 _ hm2; simp only at this; omega
  · exfalso; have := hord _ hm2 _ hm1; simp only at this; omega
  · exfalso; have := hord _ hm2 _ hm1; simp only at this; omega
  · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> omega
  · exfalso; exact hindV _ hm1 _ (by simp only; omega) hm2
  · exfalso; have := v1.2; have := hord _ hm2 _ hm1; simp only at this; omega
  · exfalso; have := v1.2; have := hord _ hm2 _ hm1; simp only at this; omega
  · exfalso; exact hindV _ hm2 _ (by simp only; omega) hm1
  · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> omega

private lemma sigma_cut_ext {m : ℕ}
    {HV1 HV2 : ValidCutPair m} {c1 c2 : Fin 3}
    {fH1 : HV1.1.1 → Fin 2} {fH2 : HV2.1.1 → Fin 2}
    {fV1 : HV1.1.2 → Fin 2} {fV2 : HV2.1.2 → Fin 2}
    (hHV : HV1 = HV2) (hc : c1 = c2)
    (hfH : ∀ i (h1 : i ∈ HV1.1.1) (h2 : i ∈ HV2.1.1), fH1 ⟨i, h1⟩ = fH2 ⟨i, h2⟩)
    (hfV : ∀ j (h1 : j ∈ HV1.1.2) (h2 : j ∈ HV2.1.2), fV1 ⟨j, h1⟩ = fV2 ⟨j, h2⟩) :
    (⟨HV1, (c1, fH1, fV1)⟩ : Σ HV : ValidCutPair m, Fin 3 × (HV.1.1 → Fin 2) × (HV.1.2 → Fin 2)) =
    ⟨HV2, (c2, fH2, fV2)⟩ := by
  subst hHV; subst hc
  congr 1; refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext ⟨i, hi⟩; exact hfH i hi hi
  · funext ⟨j, hj⟩; exact hfV j hj hj

private lemma raw_eq_three_mul_sum_cutPairs {m : ℕ} (hm : 1 ≤ m) :
    raw m = 3 * ∑ HV : ValidCutPair m, 2 ^ (HV.1.1.card + HV.1.2.card) := by
  let T := Σ HV : ValidCutPair m, Fin 3 × (HV.1.1 → Fin 2) × (HV.1.2 → Fin 2)
  have e : T ≃ {w : Cell m → Fin 3 // RawValid w} :=
    { toFun := fun ⟨HV, c0, fH, fV⟩ => ⟨evalCut HV c0 fH fV, evalCut_rawValid HV c0 fH fV⟩
      invFun := fun ⟨w, hw⟩ =>
        ⟨⟨(cutH hm w, cutV hm w), cutHV_valid hm hw⟩,
         w (mkCell (m - 1) 0 (by omega) (Nat.zero_le _)),
         fun i => unstepFin3 (w (mkCell i.1.val 0 (by omega) (Nat.zero_le _)) -
           w (mkCell (i.1.val + 1) 0 (by omega) (Nat.zero_le _))),
         fun j => unstepFin3 (w (mkCell (m - 1) (j.1.val + 1) (by omega) (by omega)) -
           w (mkCell (m - 1) j.1.val (by omega) (by omega)))⟩
      left_inv := fun ⟨HV, c0, fH, fV⟩ => by
        dsimp only
        have hH : cutH hm (evalCut HV c0 fH fV) = HV.1.1 := by
          ext i
          simp only [cutH, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← sub_ne_zero, evalCut_diff_v]
          by_cases h : i ∈ HV.1.1
          · simp [h, stepFin3_ne_zero]
          · simp [h]
        have hV : cutV hm (evalCut HV c0 fH fV) = HV.1.2 := by
          ext j
          simp only [cutV, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ne_comm, ← sub_ne_zero, evalCut_diff_h]
          by_cases h : j ∈ HV.1.2
          · simp [h, stepFin3_ne_zero]
          · simp [h]
        have hHV : (⟨(cutH hm (evalCut HV c0 fH fV), cutV hm (evalCut HV c0 fH fV)),
            cutHV_valid hm (evalCut_rawValid HV c0 fH fV)⟩ : ValidCutPair m) = HV := by
          apply Subtype.ext; exact Prod.ext hH hV
        have hc0 : evalCut HV c0 fH fV (mkCell (m - 1) 0 (by omega) (Nat.zero_le _)) = c0 := by
          unfold evalCut mkCell
          have h1 : HV.1.1.attach.filter (fun i => m - 1 ≤ i.1.val) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.notMem_empty,
              iff_false, not_le]
            exact x.1.isLt
          have h2 : HV.1.2.attach.filter (fun j => j.1.val < 0) = ∅ := by
            ext x; simp
          simp only [h1, h2, Finset.sum_empty, add_zero]
        refine sigma_cut_ext hHV hc0 ?_ ?_
        · intro i _ hi
          have hdiff := evalCut_diff_v HV c0 fH fV (r := i.val) (c := 0) (by omega) (Nat.zero_le _)
          simp only [hi, ↓reduceDIte] at hdiff
          rw [hdiff, unstepFin3_stepFin3]
        · intro j _ hj
          have hdiff := evalCut_diff_h HV c0 fH fV (r := m - 1) (c := j.val) (by omega) (by omega)
          simp only [hj, ↓reduceDIte] at hdiff
          rw [hdiff, unstepFin3_stepFin3]
      right_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext; funext u
        dsimp only
        let HV : ValidCutPair m := ⟨(cutH hm w, cutV hm w), cutHV_valid hm hw⟩
        let c0 := w (mkCell (m - 1) 0 (by omega) (Nat.zero_le _))
        let fH : HV.1.1 → Fin 2 := fun i => unstepFin3
          (w (mkCell i.1.val 0 (by omega) (Nat.zero_le _)) -
           w (mkCell (i.1.val + 1) 0 (by omega) (Nat.zero_le _)))
        let fV : HV.1.2 → Fin 2 := fun j => unstepFin3
          (w (mkCell (m - 1) (j.1.val + 1) (by omega) (by omega)) -
           w (mkCell (m - 1) j.1.val (by omega) (by omega)))
        change evalCut HV c0 fH fV u = w u
        have hcol0 : ∀ d (hd : d ≤ m - 1),
            evalCut HV c0 fH fV (mkCell (m - 1 - d) 0 (by omega) (Nat.zero_le _)) =
            w (mkCell (m - 1 - d) 0 (by omega) (Nat.zero_le _)) := by
          intro d
          induction d with
          | zero =>
            intro _
            unfold evalCut mkCell c0
            have h1 : HV.1.1.attach.filter (fun i => m - 1 - 0 ≤ i.1.val) = ∅ := by
              ext x; simp only [Nat.sub_zero, Finset.mem_filter, Finset.mem_attach, true_and,
                Finset.notMem_empty, iff_false, not_le]
              exact x.1.isLt
            have h2 : HV.1.2.attach.filter (fun j => j.1.val < 0) = ∅ := by
              ext x; simp
            simp only [h1, h2, Finset.sum_empty, add_zero]
            rfl
          | succ d ih =>
            intro hd
            have hprev := ih (by omega)
            have hsub : m - 1 - (d + 1) + 1 = m - 1 - d := by omega
            have hdiff := evalCut_diff_v HV c0 fH fV (r := m - 1 - (d + 1)) (c := 0)
              (by omega) (Nat.zero_le _)
            have hprev' : evalCut HV c0 fH fV (mkCell (m - 1 - (d + 1) + 1) 0 (by omega) (Nat.zero_le _)) =
                w (mkCell (m - 1 - (d + 1) + 1) 0 (by omega) (Nat.zero_le _)) := by
              convert hprev using 2 <;> simp [mkCell, hsub]
            by_cases hmem : (⟨m - 1 - (d + 1), by omega⟩ : Fin (m - 1)) ∈ HV.1.1
            · rw [dif_pos hmem] at hdiff
              have hne : w (mkCell (m - 1 - (d + 1)) 0 (by omega) (Nat.zero_le _)) -
                  w (mkCell (m - 1 - (d + 1) + 1) 0 (by omega) (Nat.zero_le _)) ≠ 0 :=
                sub_ne_zero.mpr (Finset.mem_filter.mp hmem).2
              have hstep : stepFin3 (fH ⟨⟨m - 1 - (d + 1), by omega⟩, hmem⟩) =
                  w (mkCell (m - 1 - (d + 1)) 0 (by omega) (Nat.zero_le _)) -
                  w (mkCell (m - 1 - (d + 1) + 1) 0 (by omega) (Nat.zero_le _)) :=
                stepFin3_unstepFin3 hne
              rw [hstep, hprev'] at hdiff
              exact eq_of_sub_eq_zero (by rw [sub_eq_iff_eq_add] at hdiff; rw [hdiff]; abel)
            · rw [dif_neg hmem] at hdiff
              have heq : w (mkCell (m - 1 - (d + 1)) 0 (by omega) (Nat.zero_le _)) =
                  w (mkCell (m - 1 - (d + 1) + 1) 0 (by omega) (Nat.zero_le _)) := by
                by_contra hne
                exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              rw [hprev', ← heq] at hdiff
              exact eq_of_sub_eq_zero hdiff
        have hrowm : ∀ c (hc : c < m),
            evalCut HV c0 fH fV (mkCell (m - 1) c (by omega) (by omega)) =
            w (mkCell (m - 1) c (by omega) (by omega)) := by
          intro c
          induction c with
          | zero =>
            intro _
            simpa using hcol0 0 (Nat.zero_le _)
          | succ c ih =>
            intro hc
            have hprev := ih (by omega)
            have hdiff := evalCut_diff_h HV c0 fH fV (r := m - 1) (c := c) (by omega) (by omega)
            by_cases hmem : (⟨c, by omega⟩ : Fin (m - 1)) ∈ HV.1.2
            · rw [dif_pos hmem] at hdiff
              have hne : w (mkCell (m - 1) (c + 1) (by omega) (by omega)) -
                  w (mkCell (m - 1) c (by omega) (by omega)) ≠ 0 :=
                sub_ne_zero.mpr (Finset.mem_filter.mp hmem).2.symm
              have hstep : stepFin3 (fV ⟨⟨c, by omega⟩, hmem⟩) =
                  w (mkCell (m - 1) (c + 1) (by omega) (by omega)) -
                  w (mkCell (m - 1) c (by omega) (by omega)) :=
                stepFin3_unstepFin3 hne
              rw [hstep, hprev] at hdiff
              exact eq_of_sub_eq_zero (by rw [sub_eq_iff_eq_add] at hdiff; rw [hdiff]; abel)
            · rw [dif_neg hmem] at hdiff
              have heq : w (mkCell (m - 1) c (by omega) (by omega)) =
                  w (mkCell (m - 1) (c + 1) (by omega) (by omega)) := by
                by_contra hne
                exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              rw [hprev, heq] at hdiff
              exact eq_of_sub_eq_zero hdiff
        by_cases hVempty : ∀ j ∈ HV.1.2, u.val.2.val ≤ j.val
        · have hev : evalCut HV c0 fH fV u =
              evalCut HV c0 fH fV (mkCell u.val.1.val 0 u.val.1.isLt (Nat.zero_le _)) := by
            unfold evalCut mkCell
            have h1 : HV.1.2.attach.filter (fun j => j.1.val < u.val.2.val) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.notMem_empty,
                iff_false, not_lt]
              exact hVempty x.1 x.2
            have h2 : HV.1.2.attach.filter (fun j => j.1.val < 0) = ∅ := by ext x; simp
            simp [h1]
          rw [hev]
          have hcol_u : evalCut HV c0 fH fV (mkCell u.val.1.val 0 u.val.1.isLt (Nat.zero_le _)) =
              w (mkCell u.val.1.val 0 u.val.1.isLt (Nat.zero_le _)) := by
            have := hcol0 (m - 1 - u.val.1.val) (by omega)
            have heq : m - 1 - (m - 1 - u.val.1.val) = u.val.1.val := by
              have := u.val.1.isLt; omega
            convert this using 2 <;> simp [mkCell, heq]
          rw [hcol_u]
          suffices hwalk : ∀ c (hc : c ≤ u.val.2.val),
              w (mkCell u.val.1.val c u.val.1.isLt (le_trans hc u.2)) =
              w (mkCell u.val.1.val 0 u.val.1.isLt (Nat.zero_le _)) by
            have hfinal := hwalk u.val.2.val le_rfl
            have hu_eq : mkCell u.val.1.val u.val.2.val u.val.1.isLt u.2 = u := rfl
            rw [hu_eq] at hfinal
            exact hfinal.symm
          intro c
          induction c with
          | zero => intro _; rfl
          | succ c ih =>
            intro hc
            have hstep : w (mkCell u.val.1.val (c + 1) u.val.1.isLt (le_trans hc u.2)) =
                w (mkCell u.val.1.val c u.val.1.isLt (by have := u.2; omega)) := by
              by_contra hne
              have hne' : w (mkCell u.val.1.val c u.val.1.isLt (by have := u.2; omega)) ≠
                  w (mkCell u.val.1.val (c + 1) u.val.1.isLt (le_trans hc u.2)) := Ne.symm hne
              obtain ⟨hcol, _⟩ := col_const_of_horiz_ne hw u.val.1.isLt (le_trans hc u.2) hne'
              have hm1 := hcol (m - 1) (by omega) (by have := u.val.1.isLt; omega)
              have hmem : (⟨c, by have := u.val.1.isLt; omega⟩ : Fin (m - 1)) ∈ HV.1.2 := by
                apply Finset.mem_filter.mpr
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [hm1.1, hm1.2]; exact hne'
              have := hVempty _ hmem
              simp only at this
              omega
            exact hstep.trans (ih (by omega))
        · push Not at hVempty
          obtain ⟨j0, hj0_mem, hj0_lt⟩ := hVempty
          have hHempty : ∀ i ∈ HV.1.1, i.val < u.val.1.val := by
            intro i hi
            have := HV.2.2.2 i hi j0 hj0_mem
            have := u.2
            omega
          have hev : evalCut HV c0 fH fV u =
              evalCut HV c0 fH fV (mkCell (m - 1) u.val.2.val (by omega) (by have := u.val.2.isLt; omega)) := by
            unfold evalCut mkCell
            have h1 : HV.1.1.attach.filter (fun i => u.val.1.val ≤ i.1.val) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.notMem_empty,
                iff_false, not_le]
              exact hHempty x.1 x.2
            have h2 : HV.1.1.attach.filter (fun i => m - 1 ≤ i.1.val) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.notMem_empty,
                iff_false, not_le]
              exact x.1.isLt
            simp only [h1, h2, Finset.sum_empty, add_zero]
          rw [hev, hrowm u.val.2.val u.val.2.isLt]
          suffices hwalk : ∀ d (hd : u.val.1.val + d ≤ m - 1),
              w (mkCell (u.val.1.val + d) u.val.2.val (by omega) (by have := u.2; omega)) =
              w u by
            have hfinal := hwalk (m - 1 - u.val.1.val) (by have := u.val.1.isLt; omega)
            have heq : u.val.1.val + (m - 1 - u.val.1.val) = m - 1 := by
              have := u.val.1.isLt; omega
            have hcell : mkCell (m := m) (u.val.1.val + (m - 1 - u.val.1.val)) u.val.2.val
                (by have := u.val.1.isLt; omega) (by have := u.2; omega) =
                mkCell (m := m) (m - 1) u.val.2.val (by omega) (by have := u.val.2.isLt; omega) := by
              apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [mkCell, heq]
            rw [hcell] at hfinal
            exact hfinal
          intro d
          induction d with
          | zero =>
            intro _
            rfl
          | succ d ih =>
            intro hd
            have hstep : w (mkCell (u.val.1.val + d + 1) u.val.2.val (by omega) (by have := u.2; omega)) =
                w (mkCell (u.val.1.val + d) u.val.2.val (by omega) (by have := u.2; omega)) := by
              by_contra hne
              have hne' : w (mkCell (u.val.1.val + d) u.val.2.val (by omega) (by have := u.2; omega)) ≠
                  w (mkCell (u.val.1.val + d + 1) u.val.2.val (by omega) (by have := u.2; omega)) := Ne.symm hne
              obtain ⟨hrow, _⟩ := row_const_of_vert_ne hw (r := u.val.1.val + d) (c := u.val.2.val)
                (by omega) (by have := u.2; omega) hne'
              have h0 := hrow 0 (Nat.zero_le _)
              have hmem : (⟨u.val.1.val + d, by omega⟩ : Fin (m - 1)) ∈ HV.1.1 := by
                apply Finset.mem_filter.mpr
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [h0.1, h0.2]; exact hne'
              have := hHempty _ hmem
              simp only at this
              omega
            exact hstep.trans (ih (by omega)) }
  unfold raw
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro HV _
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe]
  ring

-- Part 3: Jacobsthal numbers and convolution

private abbrev IndepSet (k : ℕ) := {S : Finset (Fin k) // IsIndep S}

private def F (k : ℕ) : ℕ :=
  ∑ S : IndepSet k, 2 ^ S.1.card

private lemma F_zero : F 0 = 1 := by
  unfold F
  have : Unique (IndepSet 0) :=
    { default := ⟨∅, fun i hi => by simp at hi⟩
      uniq := fun S => by apply Subtype.ext; ext x; exact Fin.elim0 x }
  rw [Fintype.sum_unique]
  have hdef : (default : IndepSet 0).1 = ∅ := by ext x; exact Fin.elim0 x
  rw [hdef]; simp

private lemma F_one : F 1 = 3 := by
  decide

private lemma F_recurrence (k : ℕ) : F (k + 2) = F (k + 1) + 2 * F k := by
  let p : IndepSet (k + 2) → Prop := fun S => Fin.last (k + 1) ∈ S.1
  have hsplit : F (k + 2) =
      (∑ S ∈ Finset.univ.filter (fun S : IndepSet (k + 2) => ¬ p S), 2 ^ S.1.card) +
      (∑ S ∈ Finset.univ.filter p, 2 ^ S.1.card) := by
    unfold F
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ p _).symm.trans (add_comm _ _)
  rw [hsplit]
  congr 1
  · unfold F
    refine Finset.sum_bij
      (fun S _ => ⟨S.1.preimage Fin.castSucc (Fin.castSucc_injective _).injOn, by
        intro i hi j hj hj_mem
        rw [Finset.mem_preimage] at hi hj_mem
        exact S.2 (Fin.castSucc i) hi (Fin.castSucc j) (by simpa using hj) hj_mem⟩)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro S1 hS1 S2 hS2 heq
      have h1 : Fin.last (k + 1) ∉ S1.1 := (Finset.mem_filter.mp hS1).2
      have h2 : Fin.last (k + 1) ∉ S2.1 := (Finset.mem_filter.mp hS2).2
      apply Subtype.ext; ext x
      refine Fin.lastCases ?_ (fun y => ?_) x
      · simp [h1, h2]
      · have := Finset.ext_iff.mp (congrArg Subtype.val heq) y
        simpa [Finset.mem_preimage] using this
    · intro T _
      refine ⟨⟨T.1.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩, ?_⟩, ?_, ?_⟩
      · intro i hi j hj hj_mem
        rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hj_mem with ⟨b, hb, rfl⟩
        exact T.2 a ha b (by simpa using hj) hb
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [p, Finset.mem_map, not_exists, not_and]
          intro a _ ha
          exact Fin.castSucc_ne_last a ha⟩
      · apply Subtype.ext; ext y; simp
    · intro S hS
      have h1 : Fin.last (k + 1) ∉ S.1 := (Finset.mem_filter.mp hS).2
      have hmap : (S.1.preimage Fin.castSucc (Fin.castSucc_injective _).injOn).map
          ⟨Fin.castSucc, Fin.castSucc_injective _⟩ = S.1 := by
        ext x
        refine Fin.lastCases ?_ (fun y => ?_) x
        · simp only [Finset.mem_map, Finset.mem_preimage, h1, iff_false, not_exists, not_and]
          intro a _ ha; exact Fin.castSucc_ne_last a ha
        · simp
      have hcard : (S.1.preimage Fin.castSucc (Fin.castSucc_injective _).injOn).card = S.1.card := by
        rw [← Finset.card_map ⟨Fin.castSucc, Fin.castSucc_injective _⟩, hmap]
      rw [hcard]
  · unfold F
    rw [Finset.mul_sum]
    let emb : Fin k ↪ Fin (k + 2) :=
      ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hemb_val : ∀ i : Fin k, (emb i).val = i.val := fun _ => rfl
    refine Finset.sum_bij
      (fun S _ => ⟨S.1.preimage emb emb.injective.injOn, by
        intro i hi j hj hj_mem
        rw [Finset.mem_preimage] at hi hj_mem
        exact S.2 (emb i) hi (emb j) (by rw [hemb_val, hemb_val]; exact hj) hj_mem⟩)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro S1 hS1 S2 hS2 heq
      have h1 : Fin.last (k + 1) ∈ S1.1 := (Finset.mem_filter.mp hS1).2
      have h2 : Fin.last (k + 1) ∈ S2.1 := (Finset.mem_filter.mp hS2).2
      have h1' : (⟨k, by omega⟩ : Fin (k + 2)) ∉ S1.1 := by
        intro hm; exact S1.2 _ hm (Fin.last (k + 1)) (by simp) h1
      have h2' : (⟨k, by omega⟩ : Fin (k + 2)) ∉ S2.1 := by
        intro hm; exact S2.2 _ hm (Fin.last (k + 1)) (by simp) h2
      apply Subtype.ext; ext x
      by_cases hxk : x.val < k
      · have h0 := Finset.ext_iff.mp (congrArg Subtype.val heq) ⟨x.val, hxk⟩
        simp only [Finset.mem_preimage] at h0
        have hx_eq : emb ⟨x.val, hxk⟩ = x := Fin.ext rfl
        rwa [hx_eq] at h0
      · by_cases hxeq : x.val = k
        · have hx : x = ⟨k, by omega⟩ := Fin.ext hxeq
          rw [hx]; simp [h1', h2']
        · have hx : x = Fin.last (k + 1) := Fin.ext (by rw [Fin.val_last]; omega)
          rw [hx]; simp [h1, h2]
    · intro T _
      refine ⟨⟨insert (Fin.last (k + 1)) (T.1.map emb), ?_⟩, ?_, ?_⟩
      · intro i hi j hj hj_mem
        rw [Finset.mem_insert] at hi hj_mem
        rcases hi with rfl | hi
        · have hlast : (Fin.last (k + 1)).val = k + 1 := Fin.val_last _
          have hjlt := j.isLt
          omega
        · rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
          rcases hj_mem with rfl | hj_mem
          · rw [hemb_val] at hj
            have hlast : (Fin.last (k + 1)).val = k + 1 := Fin.val_last _
            omega
          · rcases Finset.mem_map.mp hj_mem with ⟨b, hb, rfl⟩
            rw [hemb_val, hemb_val] at hj
            exact T.2 a ha b hj hb
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      · apply Subtype.ext; ext y
        simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map]
        constructor
        · rintro (h | ⟨a, ha, h⟩)
          · exfalso
            have hv := congrArg Fin.val h
            rw [hemb_val, Fin.val_last] at hv
            omega
          · exact (emb.injective h) ▸ ha
        · intro hy; right; exact ⟨y, hy, rfl⟩
    · intro S hS
      have h1 : Fin.last (k + 1) ∈ S.1 := (Finset.mem_filter.mp hS).2
      have h1' : (⟨k, by omega⟩ : Fin (k + 2)) ∉ S.1 := by
        intro hm; exact S.2 _ hm (Fin.last (k + 1)) (by simp) h1
      have hcard : S.1.card = (S.1.preimage emb emb.injective.injOn).card + 1 := by
        have herase : S.1.erase (Fin.last (k + 1)) =
            (S.1.preimage emb emb.injective.injOn).map emb := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_preimage]
          constructor
          · rintro ⟨hne, hx⟩
            have hxk : x.val < k := by
              have hne1 : x.val ≠ k + 1 := fun h => hne (Fin.ext (by rw [Fin.val_last]; exact h))
              have hne2 : x.val ≠ k := fun h => h1' ((Fin.ext h : x = ⟨k, by omega⟩) ▸ hx)
              omega
            refine ⟨⟨x.val, hxk⟩, ?_, Fin.ext rfl⟩
            have hx_eq : emb ⟨x.val, hxk⟩ = x := Fin.ext rfl
            rwa [hx_eq]
          · rintro ⟨a, ha, rfl⟩
            refine ⟨fun h => ?_, ha⟩
            have hv := congrArg Fin.val h
            rw [hemb_val, Fin.val_last] at hv
            omega
        have := Finset.card_erase_add_one h1
        rw [herase, Finset.card_map] at this
        omega
      rw [hcard, pow_succ']

private lemma three_mul_F (k : ℕ) :
    3 * (F k : ℤ) = (2 : ℤ) ^ (k + 2) - (-1 : ℤ) ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [F_zero]
  | one => simp [F_one]
  | more k ih0 ih1 =>
    have hrec : (F (k + 2) : ℤ) = (F (k + 1) : ℤ) + 2 * (F k : ℤ) := by
      exact_mod_cast F_recurrence k
    have hpow : (2 : ℤ) ^ (k + 4) = 2 * (2 : ℤ) ^ (k + 3) := by ring
    have hpow2 : (2 : ℤ) ^ (k + 3) = 2 * (2 : ℤ) ^ (k + 2) := by ring
    have hneg1 : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by ring
    have hneg2 : (-1 : ℤ) ^ (k + 1) = -(-1 : ℤ) ^ k := by ring
    linarith

private lemma sum_validCutPair_eq (n : ℕ) (hn : 1 ≤ n) :
    (∑ HV : ValidCutPair (n + 2), 2 ^ (HV.1.1.card + HV.1.2.card)) =
    F (n + 1) + 2 * F n + ∑ r ∈ Finset.range n, 2 * F r * F (n - 1 - r) := by
  let S_empty := Finset.univ.filter (fun HV : ValidCutPair (n + 2) => HV.1.1 = ∅)
  let S_nonempty := Finset.univ.filter (fun HV : ValidCutPair (n + 2) => HV.1.1.Nonempty)
  have hpart : (∑ HV : ValidCutPair (n + 2), 2 ^ (HV.1.1.card + HV.1.2.card)) =
      (∑ HV ∈ S_empty, 2 ^ (HV.1.1.card + HV.1.2.card)) +
      (∑ HV ∈ S_nonempty, 2 ^ (HV.1.1.card + HV.1.2.card)) := by
    rw [← Finset.sum_union]
    · congr 1; ext HV
      simp [S_empty, S_nonempty, Finset.nonempty_iff_ne_empty, em]
    · rw [Finset.disjoint_filter]
      intro HV _ h1 h2; exact h2.ne_empty h1
  have h1 : ∑ HV ∈ S_empty, 2 ^ (HV.1.1.card + HV.1.2.card) = F (n + 1) := by
    unfold F
    refine Finset.sum_bij (fun HV _ => ⟨HV.1.2, HV.2.2.1⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      apply Subtype.ext; exact Prod.ext (ha'.trans hb'.symm) (congrArg Subtype.val heq)
    · intro T _
      refine ⟨⟨(∅, T.1), fun i hi => by simp at hi, T.2, fun i hi => by simp at hi⟩,
        by simp [S_empty], by rfl⟩
    · intro HV hHV
      have h0 := (Finset.mem_filter.mp hHV).2
      simp [h0]
  let S_max (r : Fin (n + 1)) :=
    Finset.univ.filter (fun HV : ValidCutPair (n + 2) => ∃ h : HV.1.1.Nonempty, HV.1.1.max' h = r)
  have hpart2 : ∑ HV ∈ S_nonempty, 2 ^ (HV.1.1.card + HV.1.2.card) =
      ∑ r : Fin (n + 1), ∑ HV ∈ S_max r, 2 ^ (HV.1.1.card + HV.1.2.card) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext HV
      simp only [S_nonempty, S_max, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨HV.1.1.max' h, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    · intro r1 _ r2 _ hne
      dsimp only [Function.onFun, S_max]
      rw [Finset.disjoint_filter]
      rintro HV _ ⟨h1, hr1⟩ ⟨h2, hr2⟩
      exact hne (hr1.symm.trans hr2)
  have hmax_zero : ∑ HV ∈ S_max ⟨0, by omega⟩, 2 ^ (HV.1.1.card + HV.1.2.card) = 2 * F n := by
    unfold F
    rw [Finset.mul_sum]
    let emb : Fin n ↪ Fin (n + 1) :=
      ⟨fun j => ⟨j.val + 1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hemb_val : ∀ j : Fin n, (emb j).val = j.val + 1 := fun _ => rfl
    refine Finset.sum_bij
      (fun HV _ => ⟨HV.1.2.preimage emb emb.injective.injOn, by
        intro i hi j hj hj_mem
        rw [Finset.mem_preimage] at hi hj_mem
        exact HV.2.2.1 (emb i) hi (emb j) (by rw [hemb_val, hemb_val]; omega) hj_mem⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb heq
      obtain ⟨ha_ne, ha_max⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hb_ne, hb_max⟩ := (Finset.mem_filter.mp hb).2
      have haH : a.1.1 = {⟨0, by omega⟩} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hle := Finset.le_max' a.1.1 x hx
          rw [ha_max] at hle
          exact Fin.ext (Nat.eq_zero_of_le_zero hle)
        · rintro rfl; rw [← ha_max]; exact Finset.max'_mem _ _
      have hbH : b.1.1 = {⟨0, by omega⟩} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hle := Finset.le_max' b.1.1 x hx
          rw [hb_max] at hle
          exact Fin.ext (Nat.eq_zero_of_le_zero hle)
        · rintro rfl; rw [← hb_max]; exact Finset.max'_mem _ _
      have haV0 : (⟨0, by omega⟩ : Fin (n + 1)) ∉ a.1.2 := by
        intro h0
        have := a.2.2.2 ⟨0, by omega⟩ (by rw [haH]; simp) ⟨0, by omega⟩ h0
        simp at this
      have hbV0 : (⟨0, by omega⟩ : Fin (n + 1)) ∉ b.1.2 := by
        intro h0
        have := b.2.2.2 ⟨0, by omega⟩ (by rw [hbH]; simp) ⟨0, by omega⟩ h0
        simp at this
      apply Subtype.ext; apply Prod.ext (haH.trans hbH.symm)
      ext x
      by_cases hx0 : x.val = 0
      · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0
        rw [hx]; exact iff_of_false haV0 hbV0
      · have h0 := Finset.ext_iff.mp (congrArg Subtype.val heq) ⟨x.val - 1, by omega⟩
        simp only [Finset.mem_preimage] at h0
        have hemb : emb ⟨x.val - 1, by omega⟩ = x := Fin.ext (by rw [hemb_val]; dsimp; omega)
        rwa [hemb] at h0
    · intro T _
      refine ⟨⟨({⟨0, by omega⟩}, T.1.map emb), ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro i hi j hj hj_mem
        simp only [Finset.mem_singleton] at hi hj_mem
        rw [hi, hj_mem] at hj; simp at hj
      · intro i hi j hj hj_mem
        rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hj_mem with ⟨b, hb, rfl⟩
        rw [hemb_val, hemb_val] at hj
        exact T.2 a ha b (by omega) hb
      · intro i hi j hj
        simp only [Finset.mem_singleton] at hi
        rcases Finset.mem_map.mp hj with ⟨b, _, rfl⟩
        rw [hi, hemb_val]; simp
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _, Finset.max'_singleton _⟩
      · apply Subtype.ext; ext y; simp
    · intro HV hHV
      obtain ⟨h_ne, h_max⟩ := (Finset.mem_filter.mp hHV).2
      have hH : HV.1.1 = {⟨0, by omega⟩} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hle := Finset.le_max' HV.1.1 x hx
          rw [h_max] at hle
          exact Fin.ext (Nat.eq_zero_of_le_zero hle)
        · rintro rfl; rw [← h_max]; exact Finset.max'_mem _ _
      have hV0 : (⟨0, by omega⟩ : Fin (n + 1)) ∉ HV.1.2 := by
        intro h0
        have := HV.2.2.2 ⟨0, by omega⟩ (by rw [hH]; simp) ⟨0, by omega⟩ h0
        simp at this
      have hcardV : (HV.1.2.preimage emb emb.injective.injOn).card = HV.1.2.card := by
        have hmap : (HV.1.2.preimage emb emb.injective.injOn).map emb = HV.1.2 := by
          ext x
          simp only [Finset.mem_map, Finset.mem_preimage]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hx
            have hx0 : x.val ≠ 0 := fun h => hV0 ((Fin.ext h : x = ⟨0, by omega⟩) ▸ hx)
            have hemb : emb ⟨x.val - 1, by omega⟩ = x := Fin.ext (by rw [hemb_val]; dsimp; omega)
            exact ⟨⟨x.val - 1, by omega⟩, by rwa [hemb], hemb⟩
        rw [← Finset.card_map emb, hmap]
      change 2 ^ (HV.1.1.card + HV.1.2.card) = 2 * 2 ^ (HV.1.2.preimage emb emb.injective.injOn).card
      rw [hH, Finset.card_singleton, hcardV, add_comm, pow_succ']
  have hmax_succ : ∀ r : Fin n,
      ∑ HV ∈ S_max ⟨r.val + 1, by omega⟩, 2 ^ (HV.1.1.card + HV.1.2.card) =
      2 * F r.val * F (n - 1 - r.val) := by
    intro r
    have hrhs : 2 * F r.val * F (n - 1 - r.val) =
        ∑ p : IndepSet r.val × IndepSet (n - 1 - r.val), 2 * (2 ^ p.1.1.card * 2 ^ p.2.1.card) := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      unfold F; ring
    rw [hrhs]
    let embH : Fin r.val ↪ Fin (n + 1) :=
      ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let embV : Fin (n - 1 - r.val) ↪ Fin (n + 1) :=
      ⟨fun j => ⟨j.val + r.val + 2, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hembH_val : ∀ i : Fin r.val, (embH i).val = i.val := fun _ => rfl
    have hembV_val : ∀ j : Fin (n - 1 - r.val), (embV j).val = j.val + r.val + 2 := fun _ => rfl
    refine Finset.sum_bij
      (fun HV _ =>
        (⟨HV.1.1.preimage embH embH.injective.injOn, by
          intro i hi j hj hj_mem
          rw [Finset.mem_preimage] at hi hj_mem
          exact HV.2.1 (embH i) hi (embH j) (by rw [hembH_val, hembH_val]; exact hj) hj_mem⟩,
         ⟨HV.1.2.preimage embV embV.injective.injOn, by
          intro i hi j hj hj_mem
          rw [Finset.mem_preimage] at hi hj_mem
          exact HV.2.2.1 (embV i) hi (embV j) (by rw [hembV_val, hembV_val]; omega) hj_mem⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb heq
      obtain ⟨ha_ne, ha_max⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hb_ne, hb_max⟩ := (Finset.mem_filter.mp hb).2
      have hH_mem : ∀ (HV : ValidCutPair (n + 2)) (h_ne : HV.1.1.Nonempty),
          HV.1.1.max' h_ne = ⟨r.val + 1, by omega⟩ →
          (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ∈ HV.1.1 ∧
          (⟨r.val, by omega⟩ : Fin (n + 1)) ∉ HV.1.1 ∧
          ∀ x ∈ HV.1.1, x.val ≤ r.val + 1 := by
        intro HV hne hmax
        have hm : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ∈ HV.1.1 := hmax ▸ Finset.max'_mem _ _
        refine ⟨hm, fun hr => HV.2.1 _ hr _ (by simp) hm, fun x hx => ?_⟩
        have := Finset.le_max' HV.1.1 x hx
        rw [hmax] at this; exact this
      obtain ⟨ha_r1, ha_r0, ha_le⟩ := hH_mem a ha_ne ha_max
      obtain ⟨hb_r1, hb_r0, hb_le⟩ := hH_mem b hb_ne hb_max
      apply Subtype.ext; apply Prod.ext
      · ext x
        by_cases hxr : x.val < r.val
        · have h0 := Finset.ext_iff.mp (congrArg (fun p => p.1.1) heq) ⟨x.val, hxr⟩
          simp only [Finset.mem_preimage] at h0
          have hemb : embH ⟨x.val, hxr⟩ = x := Fin.ext rfl
          rwa [hemb] at h0
        · by_cases hxeq : x.val = r.val
          · have hx : x = ⟨r.val, by omega⟩ := Fin.ext hxeq
            rw [hx]; simp [ha_r0, hb_r0]
          · by_cases hxeq1 : x.val = r.val + 1
            · have hx : x = ⟨r.val + 1, by omega⟩ := Fin.ext hxeq1
              rw [hx]; simp [ha_r1, hb_r1]
            · constructor
              · intro hx; exfalso; have := ha_le x hx; omega
              · intro hx; exfalso; have := hb_le x hx; omega
      · ext x
        by_cases hxr : r.val + 2 ≤ x.val
        · have h0 := Finset.ext_iff.mp (congrArg (fun p => p.2.1) heq) ⟨x.val - (r.val + 2), by omega⟩
          simp only [Finset.mem_preimage] at h0
          have hemb : embV ⟨x.val - (r.val + 2), by omega⟩ = x := Fin.ext (by rw [hembV_val]; dsimp; omega)
          rwa [hemb] at h0
        · constructor
          · intro hx; exfalso; have := a.2.2.2 _ ha_r1 x hx; simp at this; omega
          · intro hx; exfalso; have := b.2.2.2 _ hb_r1 x hx; simp at this; omega
    · intro ⟨TH, TV⟩ _
      refine ⟨⟨(insert ⟨r.val + 1, by omega⟩ (TH.1.map embH), TV.1.map embV), ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro i hi j hj hj_mem
        rw [Finset.mem_insert] at hi hj_mem
        rcases hi with rfl | hi
        · rcases hj_mem with rfl | hj_mem
          · simp at hj
          · rcases Finset.mem_map.mp hj_mem with ⟨b, _, rfl⟩
            rw [hembH_val] at hj; simp at hj; omega
        · rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
          rcases hj_mem with rfl | hj_mem
          · rw [hembH_val] at hj; simp at hj; omega
          · rcases Finset.mem_map.mp hj_mem with ⟨b, hb, rfl⟩
            rw [hembH_val, hembH_val] at hj
            exact TH.2 a ha b hj hb
      · intro i hi j hj hj_mem
        rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hj_mem with ⟨b, hb, rfl⟩
        rw [hembV_val, hembV_val] at hj
        exact TV.2 a ha b (by omega) hb
      · intro i hi j hj
        rcases Finset.mem_map.mp hj with ⟨b, _, rfl⟩
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · rw [hembV_val]; dsimp; omega
        · rcases Finset.mem_map.mp hi with ⟨a, _, rfl⟩
          rw [hembH_val, hembV_val]; omega
      · simp only [S_max, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.insert_nonempty _ _, ?_⟩
        apply le_antisymm
        · rw [Finset.max'_le_iff]
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact le_rfl
          · rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
            show (embH a).val ≤ r.val + 1; rw [hembH_val]; omega
        · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
      · apply Prod.ext
        · apply Subtype.ext; ext y
          simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map]
          constructor
          · rintro (h | ⟨a, ha, h⟩)
            · exfalso; have := congrArg Fin.val h; rw [hembH_val] at this; simp at this; omega
            · exact embH.injective h ▸ ha
          · intro hy; right; exact ⟨y, hy, rfl⟩
        · apply Subtype.ext; ext y; simp
    · intro HV hHV
      obtain ⟨h_ne, h_max⟩ := (Finset.mem_filter.mp hHV).2
      have hr1 : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) ∈ HV.1.1 := h_max ▸ Finset.max'_mem _ _
      have hr0 : (⟨r.val, by omega⟩ : Fin (n + 1)) ∉ HV.1.1 :=
        fun h => HV.2.1 _ h _ (by simp) hr1
      have hcardH : HV.1.1.card = (HV.1.1.preimage embH embH.injective.injOn).card + 1 := by
        have herase : HV.1.1.erase ⟨r.val + 1, by omega⟩ =
            (HV.1.1.preimage embH embH.injective.injOn).map embH := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_preimage]
          constructor
          · rintro ⟨hne, hx⟩
            have hle := Finset.le_max' HV.1.1 x hx
            rw [h_max] at hle
            have hlt : x.val < r.val := by
              have h1 : x.val ≠ r.val + 1 := fun h => hne (Fin.ext h)
              have h2 : x.val ≠ r.val := fun h => hr0 ((Fin.ext h : x = ⟨r.val, by omega⟩) ▸ hx)
              have : x.val ≤ r.val + 1 := hle
              omega
            refine ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
            have hemb : embH ⟨x.val, hlt⟩ = x := Fin.ext rfl
            rwa [hemb]
          · rintro ⟨a, ha, rfl⟩
            refine ⟨fun h => ?_, ha⟩
            have := congrArg Fin.val h; rw [hembH_val] at this; simp at this; omega
        have := Finset.card_erase_add_one hr1
        rw [herase, Finset.card_map] at this; omega
      have hcardV : (HV.1.2.preimage embV embV.injective.injOn).card = HV.1.2.card := by
        have hmap : (HV.1.2.preimage embV embV.injective.injOn).map embV = HV.1.2 := by
          ext x
          simp only [Finset.mem_map, Finset.mem_preimage]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hx
            have hgt := HV.2.2.2 _ hr1 x hx
            dsimp at hgt
            have hemb : embV ⟨x.val - (r.val + 2), by omega⟩ = x := Fin.ext (by rw [hembV_val]; dsimp; omega)
            exact ⟨⟨x.val - (r.val + 2), by omega⟩, by rwa [hemb], hemb⟩
        rw [← Finset.card_map embV, hmap]
      rw [hcardH, ← hcardV]
      ring
  rw [hpart, h1, hpart2, Fin.sum_univ_succ]
  have hzero_eq : (0 : Fin (n + 1)) = ⟨0, by omega⟩ := rfl
  rw [hzero_eq, hmax_zero]
  have hsucc_sum : ∑ r : Fin n, ∑ HV ∈ S_max r.succ, 2 ^ (HV.1.1.card + HV.1.2.card) =
      ∑ r ∈ Finset.range n, 2 * F r * F (n - 1 - r) := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => 2 * F r * F (n - 1 - r)) n]
    apply Finset.sum_congr rfl
    intro r _
    exact hmax_succ r
  rw [hsucc_sum, add_assoc]

private lemma three_mul_alt_geom (n : ℕ) :
    3 * (∑ r ∈ Finset.range n, (-1 : ℤ) ^ r * (2 : ℤ) ^ (n - 1 - r)) =
    (2 : ℤ) ^ n - (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ r ∈ Finset.range n, (-1 : ℤ) ^ r * (2 : ℤ) ^ (n - r) =
        2 * ∑ r ∈ Finset.range n, (-1 : ℤ) ^ r * (2 : ℤ) ^ (n - 1 - r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r < n := Finset.mem_range.mp hr
      have heq : n - r = (n - 1 - r) + 1 := by omega
      rw [heq, pow_succ']; ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [hsplit]
    have hpow : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
    have hneg : (-1 : ℤ) ^ (n + 1) = -(-1 : ℤ) ^ n := by ring
    linarith

private lemma fiftyfour_mul_a (n : ℕ) (hn : 1 ≤ n) :
    54 * (a n : ℤ) =
    2 * (3 * (n : ℤ) + 8) * (2 : ℤ) ^ (n + 3) + (-6 * (n : ℤ) + 7) * (-1 : ℤ) ^ n + 27 := by
  have ha_def : a n = Nat.card {w : Cell (n + 2) → Fin 3 // valid w} := by
    unfold a; rw [if_neg (by omega)]
  have h6 := six_mul_valid_eq_raw_add_three (m := n + 2) (by omega)
  rw [← ha_def, raw_eq_three_mul_sum_cutPairs (by omega), sum_validCutPair_eq n hn] at h6
  have h2 : 2 * (a n : ℤ) = (F (n + 1) : ℤ) + 2 * (F n : ℤ) +
      2 * (∑ r ∈ Finset.range n, (F r : ℤ) * (F (n - 1 - r) : ℤ)) + 1 := by
    have h6z : 6 * (a n : ℤ) = 3 * ((F (n + 1) : ℤ) + 2 * (F n : ℤ) +
        ∑ r ∈ Finset.range n, 2 * (F r : ℤ) * (F (n - 1 - r) : ℤ)) + 3 := by
      exact_mod_cast h6
    have hsum2 : ∑ r ∈ Finset.range n, 2 * (F r : ℤ) * (F (n - 1 - r) : ℤ) =
        2 * ∑ r ∈ Finset.range n, (F r : ℤ) * (F (n - 1 - r) : ℤ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
    linarith
  have hconv : 27 * (∑ r ∈ Finset.range n, (F r : ℤ) * (F (n - 1 - r) : ℤ)) =
      3 * (n : ℤ) * (2 : ℤ) ^ (n + 3) - 3 * (n : ℤ) * (-1 : ℤ) ^ n -
      8 * ((2 : ℤ) ^ n - (-1 : ℤ) ^ n) := by
    have h9 : 9 * (∑ r ∈ Finset.range n, (F r : ℤ) * (F (n - 1 - r) : ℤ)) =
        ∑ r ∈ Finset.range n, (3 * (F r : ℤ)) * (3 * (F (n - 1 - r) : ℤ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
    have hexp : ∑ r ∈ Finset.range n, (3 * (F r : ℤ)) * (3 * (F (n - 1 - r) : ℤ)) =
        (n : ℤ) * (2 : ℤ) ^ (n + 3) - (n : ℤ) * (-1 : ℤ) ^ n -
        8 * (∑ r ∈ Finset.range n, (-1 : ℤ) ^ r * (2 : ℤ) ^ (n - 1 - r)) := by
      have hterm : ∀ r ∈ Finset.range n,
          (3 * (F r : ℤ)) * (3 * (F (n - 1 - r) : ℤ)) =
          (2 : ℤ) ^ (n + 3) - (-1 : ℤ) ^ n -
          4 * ((-1 : ℤ) ^ (n - 1 - r) * (2 : ℤ) ^ r) -
          4 * ((-1 : ℤ) ^ r * (2 : ℤ) ^ (n - 1 - r)) := by
        intro r hr
        have hr' : r < n := Finset.mem_range.mp hr
        rw [three_mul_F r, three_mul_F (n - 1 - r)]
        have hp1 : (2 : ℤ) ^ (r + 2) * (2 : ℤ) ^ (n - 1 - r + 2) = (2 : ℤ) ^ (n + 3) := by
          rw [← pow_add]; congr 1; omega
        have hp2 : (-1 : ℤ) ^ r * (-1 : ℤ) ^ (n - 1 - r) = -(-1 : ℤ) ^ n := by
          rw [← pow_add]
          have : r + (n - 1 - r) = n - 1 := by omega
          rw [this]
          have : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n - 1 + 1) := by congr 1; omega
          rw [this, pow_succ]; ring
        have hp3 : (2 : ℤ) ^ (r + 2) = 4 * (2 : ℤ) ^ r := by ring
        have hp4 : (2 : ℤ) ^ (n - 1 - r + 2) = 4 * (2 : ℤ) ^ (n - 1 - r) := by ring
        calc ((2 : ℤ) ^ (r + 2) - (-1 : ℤ) ^ r) * ((2 : ℤ) ^ (n - 1 - r + 2) - (-1 : ℤ) ^ (n - 1 - r))
            = (2 : ℤ) ^ (r + 2) * (2 : ℤ) ^ (n - 1 - r + 2) + (-1 : ℤ) ^ r * (-1 : ℤ) ^ (n - 1 - r) -
              (-1 : ℤ) ^ (n - 1 - r) * (2 : ℤ) ^ (r + 2) - (-1 : ℤ) ^ r * (2 : ℤ) ^ (n - 1 - r + 2) := by ring
          _ = (2 : ℤ) ^ (n + 3) - (-1 : ℤ) ^ n -
              4 * ((-1 : ℤ) ^ (n - 1 - r) * (2 : ℤ) ^ r) -
              4 * ((-1 : ℤ) ^ r * (2 : ℤ) ^ (n - 1 - r)) := by rw [hp1, hp2, hp3, hp4]; ring
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      have hrev : ∑ r ∈ Finset.range n, (-1 : ℤ) ^ (n - 1 - r) * (2 : ℤ) ^ r =
          ∑ r ∈ Finset.range n, (-1 : ℤ) ^ r * (2 : ℤ) ^ (n - 1 - r) := by
        rw [← Finset.sum_range_reflect (fun r => (-1 : ℤ) ^ r * (2 : ℤ) ^ (n - 1 - r)) n]
        apply Finset.sum_congr rfl
        intro r hr
        have hr' : r < n := Finset.mem_range.mp hr
        have : n - 1 - (n - 1 - r) = r := by omega
        rw [this]
      rw [hrev]; ring
    have hgeom := three_mul_alt_geom n
    linarith
  have hFn1 := three_mul_F (n + 1)
  have hFn := three_mul_F n
  have hp1 : (2 : ℤ) ^ (n + 3) = 8 * (2 : ℤ) ^ n := by ring
  have hp2 : (2 : ℤ) ^ (n + 2) = 4 * (2 : ℤ) ^ n := by ring
  have hneg : (-1 : ℤ) ^ (n + 1) = -(-1 : ℤ) ^ n := by ring
  linarith

private lemma a_even (n : ℕ) (hn : 1 ≤ n) (he : n % 2 = 0) :
    27 * (a n : ℤ) = -3 * (n : ℤ) + (2 : ℤ) ^ (n + 3) * (3 * (n : ℤ) + 8) + 17 := by
  have h := fiftyfour_mul_a n hn
  have hneg : (-1 : ℤ) ^ n = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    simp [pow_mul]
  rw [hneg] at h; linarith

private lemma a_odd (n : ℕ) (hn : 1 ≤ n) (ho : n % 2 = 1) :
    27 * (a n : ℤ) = 3 * (n : ℤ) + (2 : ℤ) ^ (n + 3) * (3 * (n : ℤ) + 8) + 10 := by
  have h := fiftyfour_mul_a n hn
  have hneg : (-1 : ℤ) ^ n = -1 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    simp [pow_add, pow_mul]
  rw [hneg] at h; linarith

private lemma a_rec (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℤ) = 3 * a (n - 1) + a (n - 2) - 7 * a (n - 3) + 4 * a (n - 5) := by
  have h0 := fiftyfour_mul_a n (by omega)
  have h1 := fiftyfour_mul_a (n - 1) (by omega)
  have h2 := fiftyfour_mul_a (n - 2) (by omega)
  have h3 := fiftyfour_mul_a (n - 3) (by omega)
  have h5 := fiftyfour_mul_a (n - 5) (by omega)
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have hn3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have hn5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
  rw [hn1] at h1; rw [hn2] at h2; rw [hn3] at h3; rw [hn5] at h5
  have hp0 : (2 : ℤ) ^ (n + 3) = 32 * (2 : ℤ) ^ (n - 5 + 3) := by
    have : n + 3 = (n - 5 + 3) + 5 := by omega
    rw [this, pow_add]; ring
  have hp1 : (2 : ℤ) ^ (n - 1 + 3) = 16 * (2 : ℤ) ^ (n - 5 + 3) := by
    have : n - 1 + 3 = (n - 5 + 3) + 4 := by omega
    rw [this, pow_add]; ring
  have hp2 : (2 : ℤ) ^ (n - 2 + 3) = 8 * (2 : ℤ) ^ (n - 5 + 3) := by
    have : n - 2 + 3 = (n - 5 + 3) + 3 := by omega
    rw [this, pow_add]; ring
  have hp3 : (2 : ℤ) ^ (n - 3 + 3) = 4 * (2 : ℤ) ^ (n - 5 + 3) := by
    have : n - 3 + 3 = (n - 5 + 3) + 2 := by omega
    rw [this, pow_add]; ring
  have hs0 : (-1 : ℤ) ^ n = -(-1 : ℤ) ^ (n - 5) := by
    calc (-1 : ℤ) ^ n = (-1 : ℤ) ^ ((n - 5) + 5) := by congr 1; omega
      _ = -(-1 : ℤ) ^ (n - 5) := by rw [pow_add]; ring
  have hs1 : (-1 : ℤ) ^ (n - 1) = (-1 : ℤ) ^ (n - 5) := by
    calc (-1 : ℤ) ^ (n - 1) = (-1 : ℤ) ^ ((n - 5) + 4) := by congr 1; omega
      _ = (-1 : ℤ) ^ (n - 5) := by rw [pow_add]; ring
  have hs2 : (-1 : ℤ) ^ (n - 2) = -(-1 : ℤ) ^ (n - 5) := by
    calc (-1 : ℤ) ^ (n - 2) = (-1 : ℤ) ^ ((n - 5) + 3) := by congr 1; omega
      _ = -(-1 : ℤ) ^ (n - 5) := by rw [pow_add]; ring
  have hs3 : (-1 : ℤ) ^ (n - 3) = (-1 : ℤ) ^ (n - 5) := by
    calc (-1 : ℤ) ^ (n - 3) = (-1 : ℤ) ^ ((n - 5) + 2) := by congr 1; omega
      _ = (-1 : ℤ) ^ (n - 5) := by rw [pow_add]; ring
  rw [hp0, hs0] at h0
  rw [hp1, hs1] at h1
  rw [hp2, hs2] at h2
  rw [hp3, hs3] at h3
  linarith

private lemma a_vals :
    (a 0 : ℤ) = 0 ∧ (a 1 : ℤ) = 7 ∧ (a 2 : ℤ) = 17 ∧
    (a 3 : ℤ) = 41 ∧ (a 4 : ℤ) = 95 ∧ (a 5 : ℤ) = 219 := by
  have h0 : a 0 = 0 := by simp [a]
  have h1 := a_odd 1 (by omega) (by omega)
  have h2 := a_even 2 (by omega) (by omega)
  have h3 := a_odd 3 (by omega) (by omega)
  have h4 := a_even 4 (by omega) (by omega)
  have h5 := a_odd 5 (by omega) (by omega)
  norm_num at h1 h2 h3 h4 h5
  refine ⟨by exact_mod_cast h0, by linarith, by linarith, by linarith, by linarith, by linarith⟩

open PowerSeries in
private lemma proof_main : type_of% @OMA.S_oeis_a194772.main := by
  refine ⟨a_rec, ?_, a_even, a_odd⟩
  have hpoly : (1 - X : ℤ⟦X⟧) * (1 + X) ^ 2 * (1 - 2 * X) ^ 2 =
      1 - C 3 * X ^ 1 - X ^ 2 + C 7 * X ^ 3 - C 4 * X ^ 5 := by
    simp only [map_ofNat]; ring
  rw [hpoly]
  have hrhs : X * (7 - 4 * X - 17 * X ^ 2 + 4 * X ^ 3 + 12 * X ^ 4 : ℤ⟦X⟧) =
      C 7 * X ^ 1 - C 4 * X ^ 2 - C 17 * X ^ 3 + C 4 * X ^ 4 + C 12 * X ^ 5 := by
    simp only [map_ofNat]; ring
  rw [hrhs]
  ext n
  have hmul : (1 - C 3 * X ^ 1 - X ^ 2 + C 7 * X ^ 3 - C 4 * X ^ 5 : ℤ⟦X⟧) *
      PowerSeries.mk (fun k => (a k : ℤ)) =
      PowerSeries.mk (fun k => (a k : ℤ)) -
      C 3 * (X ^ 1 * PowerSeries.mk (fun k => (a k : ℤ))) -
      X ^ 2 * PowerSeries.mk (fun k => (a k : ℤ)) +
      C 7 * (X ^ 3 * PowerSeries.mk (fun k => (a k : ℤ))) -
      C 4 * (X ^ 5 * PowerSeries.mk (fun k => (a k : ℤ))) := by ring
  rw [hmul]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := a_vals
  rcases n with _ | _ | _ | _ | _ | _ | n
  · simp [h0]
  · simp [h0, h1]
  · simp [h0, h1, h2]
  · simp [h0, h1, h2, h3]
  · simp [h1, h2, h3, h4]
  · simp [h0, h2, h3, h4, h5]
  · have hrec := a_rec (n + 6) (by omega)
    have h1' : n + 6 - 1 = n + 5 := by omega
    have h2' : n + 6 - 2 = n + 4 := by omega
    have h3' : n + 6 - 3 = n + 3 := by omega
    have h5' : n + 6 - 5 = n + 1 := by omega
    rw [h1', h2', h3', h5'] at hrec
    have hc1 : 1 ≤ n + 6 := by omega
    have hc2 : 2 ≤ n + 6 := by omega
    have hc3 : 3 ≤ n + 6 := by omega
    have hc5 : 5 ≤ n + 6 := by omega
    have hne1 : n + 6 ≠ 1 := by omega
    have hne2 : n + 6 ≠ 2 := by omega
    have hne3 : n + 6 ≠ 3 := by omega
    have hne4 : n + 6 ≠ 4 := by omega
    have hne5 : n + 6 ≠ 5 := by omega
    simp only [hc1, hc2, hc3, hc5, hne1, hne2, hne3, hne4, hne5,
      ↓reduceIte, h1', h2', h3', h5']
    linarith

end OMA.P_oeis_a194772

theorem OMA.solution : type_of% @OMA.S_oeis_a194772.main := OMA.P_oeis_a194772.proof_main
