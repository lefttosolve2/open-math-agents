import OMAStatements.S_mo_176316

/-!
# Proof of MathOverflow 176316: Conway's M₁₃ groupoid on PG(2, 3)

We prove all parts of `OMA.S_mo_176316.main`:
1. Finite projective plane axioms for `PG(2, 3)` (`13` points/lines, `4` points/line,
   `4` lines/point, unique join, unique meet).
2. Exact structure and even parity (`sign = 1`) of Conway's `M₁₃` moves.
3. Collinear Klein four-group composition law `conwayMove p q * conwayMove p₀ p = conwayMove p₀ q`.
4. Groupoid loop stabilizer and parity for any closed walk `walkPerm p₀ w`.
5. `PGL₃(𝔽₃)` bijectivity and equivariance with `conwayMove`.
-/

namespace OMA.P_mo_176316

open OMA.S_mo_176316

private lemma pg23_card : Fintype.card PG23Point = 13 := by
  decide

private lemma pg23_line_card (l : PG23Point) :
    (Finset.univ.filter (fun p : PG23Point => incident p l)).card = 4 := by
  revert l
  decide

private lemma pg23_point_card (p : PG23Point) :
    (Finset.univ.filter (fun l : PG23Point => incident p l)).card = 4 := by
  revert p
  decide

private lemma cross3_eq_zero_iff (a b : PG23Point) :
    cross3 a.vec b.vec = 0 ↔ a = b := by
  revert a b
  decide

private lemma dot_cross3_left (u v : Fin 3 → ZMod 3) :
    (∑ k : Fin 3, u k * cross3 u v k) = 0 := by
  simp only [Fin.sum_univ_three, cross3]
  ring

private lemma dot_cross3_right (u v : Fin 3 → ZMod 3) :
    (∑ k : Fin 3, v k * cross3 u v k) = 0 := by
  simp only [Fin.sum_univ_three, cross3]
  ring

private lemma cross3_triple (w u v : Fin 3 → ZMod 3) :
    cross3 w (cross3 u v) =
      (∑ k : Fin 3, w k * v k) • u - (∑ k : Fin 3, w k * u k) • v := by
  funext x
  match x with
  | 0 => simp only [cross3, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  | 1 => simp only [cross3, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  | 2 => simp only [cross3, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma pg23_unique_join (p q : PG23Point) (hpq : p ≠ q) :
    incident p (lineThrough p q) ∧ incident q (lineThrough p q) ∧
      ∀ l : PG23Point, incident p l → incident q l → l = lineThrough p q := by
  have hcr : cross3 p.vec q.vec ≠ 0 := by
    intro h
    exact hpq ((cross3_eq_zero_iff p q).mp h)
  have hline : lineThrough p q = mkPoint (cross3 p.vec q.vec) hcr := by
    dsimp only [lineThrough]
    rw [dif_pos hcr]
  have hvec : ∃ c : ZMod 3, c ≠ 0 ∧ (lineThrough p q).vec = c • cross3 p.vec q.vec := by
    rw [hline]
    clear hline
    by_cases h0 : cross3 p.vec q.vec 0 = 0
    · by_cases h1 : cross3 p.vec q.vec 1 = 0
      · have h2 : cross3 p.vec q.vec 2 ≠ 0 := by
          intro h2; apply hcr; ext i; fin_cases i <;> simp [h0, h1, h2]
        exact ⟨cross3 p.vec q.vec 2, h2, by ext i; simp [mkPoint, normalizeVec, h0, h1, h2]⟩
      · exact ⟨cross3 p.vec q.vec 1, h1, by ext i; simp [mkPoint, normalizeVec, h0, h1]⟩
    · exact ⟨cross3 p.vec q.vec 0, h0, by ext i; simp [mkPoint, normalizeVec, h0]⟩
  rcases hvec with ⟨c, _, hcvec⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [incident, hcvec, Pi.smul_apply, smul_eq_mul]
    have : (∑ k : Fin 3, p.vec k * (c * cross3 p.vec q.vec k)) =
        c * ∑ k : Fin 3, p.vec k * cross3 p.vec q.vec k := by
      simp only [Fin.sum_univ_three]; ring
    rw [this, dot_cross3_left, mul_zero]
  · simp only [incident, hcvec, Pi.smul_apply, smul_eq_mul]
    have : (∑ k : Fin 3, q.vec k * (c * cross3 p.vec q.vec k)) =
        c * ∑ k : Fin 3, q.vec k * cross3 p.vec q.vec k := by
      simp only [Fin.sum_univ_three]; ring
    rw [this, dot_cross3_right, mul_zero]
  · intro l hpl hql
    have hdot_p : (∑ k : Fin 3, l.vec k * p.vec k) = 0 := by
      simpa [incident, mul_comm] using hpl
    have hdot_q : (∑ k : Fin 3, l.vec k * q.vec k) = 0 := by
      simpa [incident, mul_comm] using hql
    have htr : cross3 l.vec (cross3 p.vec q.vec) = 0 := by
      rw [cross3_triple, hdot_p, hdot_q, zero_smul, zero_smul, sub_zero]
    have htr' : cross3 l.vec (lineThrough p q).vec = 0 := by
      rw [hcvec]
      have h0 : cross3 l.vec (cross3 p.vec q.vec) 0 = 0 := congrFun htr 0
      have h1 : cross3 l.vec (cross3 p.vec q.vec) 1 = 0 := congrFun htr 1
      have h2 : cross3 l.vec (cross3 p.vec q.vec) 2 = 0 := congrFun htr 2
      simp only [cross3] at h0 h1 h2
      ext ⟨i, hi⟩
      rcases i with _ | _ | _ | _
      · change cross3 l.vec (c • cross3 p.vec q.vec) 0 = 0
        simp only [cross3, Pi.smul_apply, smul_eq_mul]
        calc l.vec 1 * (c * (p.vec 0 * q.vec 1 - p.vec 1 * q.vec 0)) -
              l.vec 2 * (c * (p.vec 2 * q.vec 0 - p.vec 0 * q.vec 2))
            = c * (l.vec 1 * (p.vec 0 * q.vec 1 - p.vec 1 * q.vec 0) -
                l.vec 2 * (p.vec 2 * q.vec 0 - p.vec 0 * q.vec 2)) := by ring
          _ = c * 0 := by rw [h0]
          _ = 0 := mul_zero c
      · change cross3 l.vec (c • cross3 p.vec q.vec) 1 = 0
        simp only [cross3, Pi.smul_apply, smul_eq_mul]
        calc l.vec 2 * (c * (p.vec 1 * q.vec 2 - p.vec 2 * q.vec 1)) -
              l.vec 0 * (c * (p.vec 0 * q.vec 1 - p.vec 1 * q.vec 0))
            = c * (l.vec 2 * (p.vec 1 * q.vec 2 - p.vec 2 * q.vec 1) -
                l.vec 0 * (p.vec 0 * q.vec 1 - p.vec 1 * q.vec 0)) := by ring
          _ = c * 0 := by rw [h1]
          _ = 0 := mul_zero c
      · change cross3 l.vec (c • cross3 p.vec q.vec) 2 = 0
        simp only [cross3, Pi.smul_apply, smul_eq_mul]
        calc l.vec 0 * (c * (p.vec 2 * q.vec 0 - p.vec 0 * q.vec 2)) -
              l.vec 1 * (c * (p.vec 1 * q.vec 2 - p.vec 2 * q.vec 1))
            = c * (l.vec 0 * (p.vec 2 * q.vec 0 - p.vec 0 * q.vec 2) -
                l.vec 1 * (p.vec 1 * q.vec 2 - p.vec 2 * q.vec 1)) := by ring
          _ = c * 0 := by rw [h2]
          _ = 0 := mul_zero c
      · omega
    exact (cross3_eq_zero_iff l (lineThrough p q)).mp htr'

private lemma incident_comm (p l : PG23Point) : incident p l ↔ incident l p := by
  simp only [incident]
  have : (∑ k : Fin 3, p.vec k * l.vec k) = ∑ k : Fin 3, l.vec k * p.vec k := by
    simp only [Fin.sum_univ_three]; ring
  rw [this]

private lemma pg23_unique_meet (l₁ l₂ : PG23Point) (hl : l₁ ≠ l₂) :
    ∃! p : PG23Point, incident p l₁ ∧ incident p l₂ := by
  have hj := pg23_unique_join l₁ l₂ hl
  refine ⟨lineThrough l₁ l₂, ⟨(incident_comm _ _).mpr hj.1, (incident_comm _ _).mpr hj.2.1⟩, ?_⟩
  intro p hp
  exact hj.2.2 p ((incident_comm _ _).mp hp.1) ((incident_comm _ _).mp hp.2)

private lemma conway_qr_ne (p₀ p : PG23Point) (hp : p₀ ≠ p) :
    p₀.vec + p.vec ≠ 0 ∧ p₀.vec - p.vec ≠ 0 := by
  revert p₀ p hp
  decide

private lemma conway_pts_disjoint (p₀ p : PG23Point) (hp : p₀ ≠ p)
    (hq : p₀.vec + p.vec ≠ 0) (hr : p₀.vec - p.vec ≠ 0) :
    let q := mkPoint (p₀.vec + p.vec) hq
    let r := mkPoint (p₀.vec - p.vec) hr
    q ≠ r ∧ q ≠ p₀ ∧ q ≠ p ∧ r ≠ p₀ ∧ r ≠ p := by
  revert p₀ p hp hq hr
  decide

private lemma pg23_vec_ne_zero (p : PG23Point) : p.vec ≠ 0 := by
  intro h
  rcases p.norm with h0 | ⟨_, h1⟩ | ⟨_, _, h2⟩ <;> simp [h] at *

private lemma normalizeVec_smul (c : ZMod 3) (hc : c ≠ 0) (v : Fin 3 → ZMod 3) :
    normalizeVec (c • v) = normalizeVec v := by
  have hcc : c * c = 1 := by
    revert c hc
    decide
  have hne : ∀ x : ZMod 3, c * x ≠ 0 ↔ x ≠ 0 := by
    revert c hc
    decide
  ext i
  simp only [normalizeVec, Pi.smul_apply, smul_eq_mul, hne]
  split_ifs with h0 h1 h2
  · calc (c * v 0) * (c * v i) = (c * c) * (v 0 * v i) := by ring
      _ = v 0 * v i := by rw [hcc, one_mul]
  · calc (c * v 1) * (c * v i) = (c * c) * (v 1 * v i) := by ring
      _ = v 1 * v i := by rw [hcc, one_mul]
  · calc (c * v 2) * (c * v i) = (c * c) * (v 2 * v i) := by ring
      _ = v 2 * v i := by rw [hcc, one_mul]
  · rfl

private lemma mkPoint_congr {u v : Fin 3 → ZMod 3} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u = v) : mkPoint u hu = mkPoint v hv := by
  subst h
  rfl

private lemma mkPoint_smul (c : ZMod 3) (hc : c ≠ 0) (v : Fin 3 → ZMod 3)
    (hv : v ≠ 0) (hcv : c • v ≠ 0) :
    mkPoint (c • v) hcv = mkPoint v hv := by
  cases h1 : mkPoint (c • v) hcv
  cases h2 : mkPoint v hv
  have hvec : (mkPoint (c • v) hcv).vec = (mkPoint v hv).vec := by
    simp only [mkPoint]
    exact normalizeVec_smul c hc v
  rw [h1, h2] at hvec
  simp only at hvec
  subst hvec
  rfl

private lemma mkPoint_self (p : PG23Point) :
    mkPoint p.vec (pg23_vec_ne_zero p) = p := by
  have hvec : normalizeVec p.vec = p.vec := by
    rcases p.norm with h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
    · ext i; simp [normalizeVec, h0]
    · ext i; simp [normalizeVec, h0, h1]
    · ext i; simp [normalizeVec, h0, h1, h2]
  cases p
  case mk vec norm =>
    simp only [mkPoint]
    congr 1

private lemma conway_move_symm (p₀ p : PG23Point) :
    conwayMove p₀ p = conwayMove p p₀ := by
  by_cases hp : p₀ = p
  · subst hp; rfl
  · have hp' : p ≠ p₀ := Ne.symm hp
    have hqr0 := conway_qr_ne p₀ p hp
    have hqr1 := conway_qr_ne p p₀ hp'
    dsimp only [conwayMove]
    rw [dif_pos hp, dif_pos hp', dif_pos hqr0.1, dif_pos hqr0.2, dif_pos hqr1.1, dif_pos hqr1.2]
    have hq : mkPoint (p₀.vec + p.vec) hqr0.1 = mkPoint (p.vec + p₀.vec) hqr1.1 :=
      mkPoint_congr hqr0.1 hqr1.1 (add_comm p₀.vec p.vec)
    have hr : mkPoint (p₀.vec - p.vec) hqr0.2 = mkPoint (p.vec - p₀.vec) hqr1.2 := by
      have hneg : (-1 : ZMod 3) • (p₀.vec - p.vec) = p.vec - p₀.vec := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
      have hne : (-1 : ZMod 3) • (p₀.vec - p.vec) ≠ 0 := by rw [hneg]; exact hqr1.2
      exact (mkPoint_smul (-1) (by decide) (p₀.vec - p.vec) hqr0.2 hne).symm.trans
        (mkPoint_congr hne hqr1.2 hneg)
    rw [hq, hr, Equiv.swap_comm p₀ p]

private lemma conway_move_sq (p₀ p : PG23Point) (hp : p₀ ≠ p) :
    conwayMove p₀ p ^ 2 = 1 := by
  have hqr := conway_qr_ne p₀ p hp
  have hdisj := conway_pts_disjoint p₀ p hp hqr.1 hqr.2
  dsimp only [conwayMove]
  rw [dif_pos hp, dif_pos hqr.1, dif_pos hqr.2]
  let q := mkPoint (p₀.vec + p.vec) hqr.1
  let r := mkPoint (p₀.vec - p.vec) hqr.2
  change (Equiv.swap p₀ p * Equiv.swap q r) ^ 2 = 1
  ext x
  simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq]
  by_cases hxp0 : x = p₀
  · subst hxp0
    rw [Equiv.swap_apply_of_ne_of_ne hdisj.2.1.symm hdisj.2.2.2.1.symm, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hdisj.2.2.1.symm hdisj.2.2.2.2.symm, Equiv.swap_apply_right]
  · by_cases hxp : x = p
    · subst hxp
      rw [Equiv.swap_apply_of_ne_of_ne hdisj.2.2.1.symm hdisj.2.2.2.2.symm, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hdisj.2.1.symm hdisj.2.2.2.1.symm, Equiv.swap_apply_left]
    · by_cases hxq : x = q
      · subst hxq
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hdisj.2.2.2.1 hdisj.2.2.2.2,
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hdisj.2.1 hdisj.2.2.1]
      · by_cases hxr : x = r
        · subst hxr
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hdisj.2.1 hdisj.2.2.1,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hdisj.2.2.2.1 hdisj.2.2.2.2]
        · rw [Equiv.swap_apply_of_ne_of_ne hxq hxr, Equiv.swap_apply_of_ne_of_ne hxp0 hxp,
            Equiv.swap_apply_of_ne_of_ne hxq hxr, Equiv.swap_apply_of_ne_of_ne hxp0 hxp]

private lemma conway_move_apply_l (p₀ p : PG23Point) (hp : p₀ ≠ p) :
    conwayMove p₀ p p₀ = p := by
  have hqr := conway_qr_ne p₀ p hp
  have hdisj := conway_pts_disjoint p₀ p hp hqr.1 hqr.2
  dsimp only [conwayMove]
  rw [dif_pos hp, dif_pos hqr.1, dif_pos hqr.2, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne hdisj.2.1.symm hdisj.2.2.2.1.symm, Equiv.swap_apply_left]

private lemma conway_move_apply_r (p₀ p : PG23Point) (hp : p₀ ≠ p) :
    conwayMove p₀ p p = p₀ := by
  rw [conway_move_symm p₀ p]
  exact conway_move_apply_l p p₀ (Ne.symm hp)

private lemma conway_qr_incident (p₀ p : PG23Point) (hp : p₀ ≠ p)
    (hq : p₀.vec + p.vec ≠ 0) (hr : p₀.vec - p.vec ≠ 0) :
    incident (mkPoint (p₀.vec + p.vec) hq) (lineThrough p₀ p) ∧
    incident (mkPoint (p₀.vec - p.vec) hr) (lineThrough p₀ p) := by
  revert p₀ p hp hq hr
  decide

private lemma conway_line_mem_iff (p₀ p x : PG23Point) (hp : p₀ ≠ p)
    (hq : p₀.vec + p.vec ≠ 0) (hr : p₀.vec - p.vec ≠ 0) :
    incident x (lineThrough p₀ p) ↔
      x = p₀ ∨ x = p ∨ x = mkPoint (p₀.vec + p.vec) hq ∨ x = mkPoint (p₀.vec - p.vec) hr := by
  have hjoin := pg23_unique_join p₀ p hp
  have hqr_inc := conway_qr_incident p₀ p hp hq hr
  have hdisj := conway_pts_disjoint p₀ p hp hq hr
  let q := mkPoint (p₀.vec + p.vec) hq
  let r := mkPoint (p₀.vec - p.vec) hr
  let s : Finset PG23Point := {p₀, p, q, r}
  have hs_card : s.card = 4 := by
    have h1 : p₀ ∉ ({p, q, r} : Finset PG23Point) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hp, hdisj.2.1.symm, hdisj.2.2.2.1.symm⟩
    have h2 : p ∉ ({q, r} : Finset PG23Point) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hdisj.2.2.1.symm, hdisj.2.2.2.2.symm⟩
    have h3 : q ∉ ({r} : Finset PG23Point) := by
      exact Finset.notMem_singleton.mpr hdisj.1
    simp [s, Finset.card_insert_of_notMem, h1, h2, h3]
  have hs_sub : s ⊆ Finset.univ.filter (fun y : PG23Point => incident y (lineThrough p₀ p)) := by
    intro y hy
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | rfl | rfl | rfl
    · exact hjoin.1
    · exact hjoin.2.1
    · exact hqr_inc.1
    · exact hqr_inc.2
  have hs_eq : s = Finset.univ.filter (fun y : PG23Point => incident y (lineThrough p₀ p)) :=
    Finset.eq_of_subset_of_card_le hs_sub (by rw [hs_card, pg23_line_card])
  have hx_mem : incident x (lineThrough p₀ p) ↔ x ∈ s := by
    rw [hs_eq, Finset.mem_filter]
    simp
  simpa [s, q, r] using hx_mem

private lemma conway_move_no_fix_on_line (p₀ p x : PG23Point) (hp : p₀ ≠ p)
    (hx : incident x (lineThrough p₀ p)) : conwayMove p₀ p x ≠ x := by
  have hqr := conway_qr_ne p₀ p hp
  have hdisj := conway_pts_disjoint p₀ p hp hqr.1 hqr.2
  have hmem := (conway_line_mem_iff p₀ p x hp hqr.1 hqr.2).mp hx
  let q := mkPoint (p₀.vec + p.vec) hqr.1
  let r := mkPoint (p₀.vec - p.vec) hqr.2
  dsimp only [conwayMove]
  rw [dif_pos hp, dif_pos hqr.1, dif_pos hqr.2, Equiv.Perm.coe_mul, Function.comp_apply]
  rcases hmem with rfl | rfl | rfl | rfl
  · rw [Equiv.swap_apply_of_ne_of_ne hdisj.2.1.symm hdisj.2.2.2.1.symm, Equiv.swap_apply_left]
    exact hp.symm
  · rw [Equiv.swap_apply_of_ne_of_ne hdisj.2.2.1.symm hdisj.2.2.2.2.symm, Equiv.swap_apply_right]
    exact hp
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hdisj.2.2.2.1 hdisj.2.2.2.2]
    exact hdisj.1.symm
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hdisj.2.1 hdisj.2.2.1]
    exact hdisj.1

private lemma conway_move_fix_off_line (p₀ p x : PG23Point) (hp : p₀ ≠ p)
    (hx : ¬ incident x (lineThrough p₀ p)) : conwayMove p₀ p x = x := by
  have hqr := conway_qr_ne p₀ p hp
  have hnot : ¬ (x = p₀ ∨ x = p ∨ x = mkPoint (p₀.vec + p.vec) hqr.1 ∨
      x = mkPoint (p₀.vec - p.vec) hqr.2) := by
    intro h
    exact hx ((conway_line_mem_iff p₀ p x hp hqr.1 hqr.2).mpr h)
  push Not at hnot
  rcases hnot with ⟨h1, h2, h3, h4⟩
  dsimp only [conwayMove]
  rw [dif_pos hp, dif_pos hqr.1, dif_pos hqr.2, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma conway_move_sign (p₀ p : PG23Point) (hp : p₀ ≠ p) :
    Equiv.Perm.sign (conwayMove p₀ p) = 1 := by
  have hqr := conway_qr_ne p₀ p hp
  have hdisj := conway_pts_disjoint p₀ p hp hqr.1 hqr.2
  dsimp only [conwayMove]
  rw [dif_pos hp, dif_pos hqr.1, dif_pos hqr.2, map_mul,
    Equiv.Perm.sign_swap hp, Equiv.Perm.sign_swap hdisj.1]
  decide

private lemma conway_move_mem_of_mem (l p₀ p x : PG23Point) (hp : p₀ ≠ p)
    (hl0 : incident p₀ l) (hlp : incident p l) (hx : incident x l) :
    incident (conwayMove p₀ p x) l := by
  have hline : l = lineThrough p₀ p := (pg23_unique_join p₀ p hp).2.2 l hl0 hlp
  subst hline
  have hqr := conway_qr_ne p₀ p hp
  have hdisj := conway_pts_disjoint p₀ p hp hqr.1 hqr.2
  have hmem := (conway_line_mem_iff p₀ p x hp hqr.1 hqr.2).mp hx
  apply (conway_line_mem_iff p₀ p _ hp hqr.1 hqr.2).mpr
  dsimp only [conwayMove]
  rw [dif_pos hp, dif_pos hqr.1, dif_pos hqr.2, Equiv.Perm.coe_mul, Function.comp_apply]
  rcases hmem with rfl | rfl | rfl | rfl
  · rw [Equiv.swap_apply_of_ne_of_ne hdisj.2.1.symm hdisj.2.2.2.1.symm, Equiv.swap_apply_left]
    right; left; rfl
  · rw [Equiv.swap_apply_of_ne_of_ne hdisj.2.2.1.symm hdisj.2.2.2.2.symm, Equiv.swap_apply_right]
    left; rfl
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hdisj.2.2.2.1 hdisj.2.2.2.2]
    right; right; right; rfl
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hdisj.2.1 hdisj.2.2.1]
    right; right; left; rfl

private lemma conway_collinear_v4 (l p₀ p q : PG23Point)
    (hp₀p : p₀ ≠ p) (hp₀q : p₀ ≠ q) (hpq : p ≠ q)
    (hl0 : incident p₀ l) (hlp : incident p l) (hlq : incident q l) :
    conwayMove p q * conwayMove p₀ p = conwayMove p₀ q := by
  have hline : l = lineThrough p₀ p := (pg23_unique_join p₀ p hp₀p).2.2 l hl0 hlp
  have hline_pq : l = lineThrough p q := (pg23_unique_join p q hpq).2.2 l hlp hlq
  have hline_p0q : l = lineThrough p₀ q := (pg23_unique_join p₀ q hp₀q).2.2 l hl0 hlq
  have hqr := conway_qr_ne p₀ p hp₀p
  have hmem_q := (conway_line_mem_iff p₀ p q hp₀p hqr.1 hqr.2).mp (hline ▸ hlq)
  let q' := mkPoint (p₀.vec + p.vec) hqr.1
  let r' := mkPoint (p₀.vec - p.vec) hqr.2
  have hdisj := conway_pts_disjoint p₀ p hp₀p hqr.1 hqr.2
  -- Obtain the 4th point `r` on `l` distinct from `p₀, p, q`
  have hr_ex : ∃ r : PG23Point, incident r l ∧ r ≠ p₀ ∧ r ≠ p ∧ r ≠ q := by
    rcases hmem_q with h | h | h | h
    · exact False.elim (hp₀q h.symm)
    · exact False.elim (hpq h.symm)
    · refine ⟨r', ?_, hdisj.2.2.2.1, hdisj.2.2.2.2, ?_⟩
      · rw [hline]; exact (conway_qr_incident p₀ p hp₀p hqr.1 hqr.2).2
      · rw [h]; exact hdisj.1.symm
    · refine ⟨q', ?_, hdisj.2.1, hdisj.2.2.1, ?_⟩
      · rw [hline]; exact (conway_qr_incident p₀ p hp₀p hqr.1 hqr.2).1
      · rw [h]; exact hdisj.1
  rcases hr_ex with ⟨r, hlr, hr0, hrp, hrq⟩
  -- Helper characterizing any involution `conwayMove a b` on `{p₀, p, q, r}`
  have hchar : ∀ a b c d : PG23Point,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      incident a l → incident b l → incident c l → incident d l →
      conwayMove a b a = b ∧ conwayMove a b b = a ∧
      conwayMove a b c = d ∧ conwayMove a b d = c ∧
      (∀ x : PG23Point, ¬ incident x l → conwayMove a b x = x) := by
    intro a b c d hab hac had hbc hbd hcd hla hlb hlc hld
    have hl_ab : l = lineThrough a b := (pg23_unique_join a b hab).2.2 l hla hlb
    have hmc : conwayMove a b c ≠ c :=
      conway_move_no_fix_on_line a b c hab (hl_ab ▸ hlc)
    have hmd : conwayMove a b d ≠ d :=
      conway_move_no_fix_on_line a b d hab (hl_ab ▸ hld)
    have hm_inc_c : incident (conwayMove a b c) l :=
      conway_move_mem_of_mem l a b c hab hla hlb hlc
    have hm_inc_d : incident (conwayMove a b d) l :=
      conway_move_mem_of_mem l a b d hab hla hlb hld
    have hqr_ab := conway_qr_ne a b hab
    have hmem_mc := (conway_line_mem_iff a b (conwayMove a b c) hab hqr_ab.1 hqr_ab.2).mp (hl_ab ▸ hm_inc_c)
    have hs_sub : ({a, b, c, d} : Finset PG23Point) ⊆ Finset.univ.filter (fun y => incident y l) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hs_card : ({a, b, c, d} : Finset PG23Point).card = 4 := by
      have h1 : a ∉ ({b, c, d} : Finset PG23Point) := by simp [hab, hac, had]
      have h2 : b ∉ ({c, d} : Finset PG23Point) := by simp [hbc, hbd]
      have h3 : c ∉ ({d} : Finset PG23Point) := by simp [hcd]
      simp [Finset.card_insert_of_notMem, h1, h2, h3]
    have hs_eq : ({a, b, c, d} : Finset PG23Point) = Finset.univ.filter (fun y => incident y l) :=
      Finset.eq_of_subset_of_card_le hs_sub (by rw [hs_card, pg23_line_card])
    have hin_s : ∀ y : PG23Point, incident y l → y = a ∨ y = b ∨ y = c ∨ y = d := by
      intro y hy
      have : y ∈ ({a, b, c, d} : Finset PG23Point) := by rw [hs_eq]; simp [hy]
      simpa using this
    have hca : conwayMove a b c ≠ a := by
      intro heq
      have := congrArg (conwayMove a b) heq
      rw [← Function.comp_apply (f := conwayMove a b), ← Equiv.Perm.coe_mul, ← sq,
        conway_move_sq a b hab, Equiv.Perm.coe_one, id_eq, conway_move_apply_l a b hab] at this
      exact hbc.symm this
    have hcb : conwayMove a b c ≠ b := by
      intro heq
      have := congrArg (conwayMove a b) heq
      rw [← Function.comp_apply (f := conwayMove a b), ← Equiv.Perm.coe_mul, ← sq,
        conway_move_sq a b hab, Equiv.Perm.coe_one, id_eq, conway_move_apply_r a b hab] at this
      exact hac.symm this
    have hcd_eq : conwayMove a b c = d := by
      rcases hin_s _ hm_inc_c with h | h | h | h
      · exact False.elim (hca h)
      · exact False.elim (hcb h)
      · exact False.elim (hmc h)
      · exact h
    have hdc_eq : conwayMove a b d = c := by
      rw [← hcd_eq, ← Function.comp_apply (f := conwayMove a b), ← Equiv.Perm.coe_mul, ← sq,
        conway_move_sq a b hab, Equiv.Perm.coe_one, id_eq]
    refine ⟨conway_move_apply_l a b hab, conway_move_apply_r a b hab, hcd_eq, hdc_eq, ?_⟩
    intro x hx
    exact conway_move_fix_off_line a b x hab (hl_ab ▸ hx)
  have c01 := hchar p₀ p q r hp₀p hp₀q hr0.symm hpq hrp.symm hrq.symm hl0 hlp hlq hlr
  have c12 := hchar p q p₀ r hpq hp₀p.symm hrp.symm hp₀q.symm hrq.symm hr0.symm hlp hlq hl0 hlr
  have c02 := hchar p₀ q p r hp₀q hp₀p hr0.symm hpq.symm hrq.symm hrp.symm hl0 hlq hlp hlr
  ext x
  rw [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hx0 : x = p₀
  · rw [hx0, c01.1, c12.1, c02.1]
  · by_cases hxp : x = p
    · rw [hxp, c01.2.1, c12.2.2.1, c02.2.2.1]
    · by_cases hxq : x = q
      · rw [hxq, c01.2.2.1, c12.2.2.2.1, c02.2.1]
      · by_cases hxr : x = r
        · rw [hxr, c01.2.2.2.1, c12.2.1, c02.2.2.2.1]
        · have hnot : ¬ incident x l := by
            intro hinc
            have hs_sub : ({p₀, p, q, r} : Finset PG23Point) ⊆
                Finset.univ.filter (fun y => incident y l) := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hy with rfl | rfl | rfl | rfl
              · exact hl0
              · exact hlp
              · exact hlq
              · exact hlr
            have hs_card : ({p₀, p, q, r} : Finset PG23Point).card = 4 := by
              have h1 : p₀ ∉ ({p, q, r} : Finset PG23Point) := by simp [hp₀p, hp₀q, hr0.symm]
              have h2 : p ∉ ({q, r} : Finset PG23Point) := by simp [hpq, hrp.symm]
              have h3 : q ∉ ({r} : Finset PG23Point) := by simp [hrq.symm]
              simp [Finset.card_insert_of_notMem, h1, h2, h3]
            have hs_eq : ({p₀, p, q, r} : Finset PG23Point) =
                Finset.univ.filter (fun y => incident y l) :=
              Finset.eq_of_subset_of_card_le hs_sub (by rw [hs_card, pg23_line_card])
            have hx_in : x ∈ ({p₀, p, q, r} : Finset PG23Point) := by
              rw [hs_eq]; simp [hinc]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
            rcases hx_in with rfl | rfl | rfl | rfl
            · exact hx0 rfl
            · exact hxp rfl
            · exact hxq rfl
            · exact hxr rfl
          rw [c01.2.2.2.2 x hnot, c12.2.2.2.2 x hnot, c02.2.2.2.2 x hnot]

private lemma conway_move_sign_any (p₀ p : PG23Point) :
    Equiv.Perm.sign (conwayMove p₀ p) = 1 := by
  by_cases hp : p₀ = p
  · subst hp
    simp [conwayMove]
  · exact conway_move_sign p₀ p hp

private lemma conway_move_apply_any (p₀ p : PG23Point) :
    conwayMove p₀ p p₀ = p := by
  by_cases hp : p₀ = p
  · subst hp
    simp [conwayMove]
  · exact conway_move_apply_l p₀ p hp

private lemma walk_perm_general (w : List PG23Point) (p₀ p_end : PG23Point)
    (hw : w ≠ []) (hlast : w.getLast? = some p_end) :
    walkPerm p₀ w p₀ = p_end ∧ Equiv.Perm.sign (walkPerm p₀ w) = 1 := by
  induction w generalizing p₀ with
  | nil => exact False.elim (hw rfl)
  | cons p₁ rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?] at hlast
      have hp1 : p₁ = p_end := Option.some.inj hlast
      subst hp1
      simp only [walkPerm, one_mul]
      exact ⟨conway_move_apply_any p₀ p₁, conway_move_sign_any p₀ p₁⟩
    | cons p₂ tail =>
      have hne : p₂ :: tail ≠ [] := List.cons_ne_nil p₂ tail
      have hlast' : (p₂ :: tail).getLast? = some p_end := by
        simpa [List.getLast?] using hlast
      have ih_res := ih p₁ hne hlast'
      change (walkPerm p₁ (p₂ :: tail) * conwayMove p₀ p₁) p₀ = p_end ∧
        Equiv.Perm.sign (walkPerm p₁ (p₂ :: tail) * conwayMove p₀ p₁) = 1
      rw [Equiv.Perm.coe_mul, Function.comp_apply, map_mul, conway_move_apply_any p₀ p₁]
      exact ⟨ih_res.1, by rw [ih_res.2, conway_move_sign_any p₀ p₁, mul_one]⟩

private lemma vec_eq_smul_mkPoint (v : Fin 3 → ZMod 3) (hv : v ≠ 0) :
    ∃ c : ZMod 3, c ≠ 0 ∧ (mkPoint v hv).vec = c • v := by
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := by
        intro h2
        apply hv
        ext i
        fin_cases i <;> simp [h0, h1, h2]
      refine ⟨v 2, h2, ?_⟩
      ext i
      simp [mkPoint, normalizeVec, h0, h1, h2]
    · refine ⟨v 1, h1, ?_⟩
      ext i
      simp [mkPoint, normalizeVec, h0, h1]
  · refine ⟨v 0, h0, ?_⟩
    ext i
    simp [mkPoint, normalizeVec, h0]

private lemma projAct_mulVec_ne_zero (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (hM : IsUnit M.det)
    (p : PG23Point) : M.mulVec p.vec ≠ 0 := by
  intro hz
  have hinv : M⁻¹.mulVec (M.mulVec p.vec) = p.vec := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
  rw [hz, Matrix.mulVec_zero] at hinv
  exact pg23_vec_ne_zero p hinv.symm

private lemma projActFun_eq (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (p : PG23Point)
    (h : M.mulVec p.vec ≠ 0) : projActFun M p = mkPoint (M.mulVec p.vec) h := by
  dsimp only [projActFun]
  rw [dif_pos h]

private lemma projAct_inv_mul (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (hM : IsUnit M.det)
    (p : PG23Point) : projActFun M⁻¹ (projActFun M p) = p := by
  have hMp : M.mulVec p.vec ≠ 0 := projAct_mulVec_ne_zero M hM p
  have hact : projActFun M p = mkPoint (M.mulVec p.vec) hMp := projActFun_eq M p hMp
  rcases vec_eq_smul_mkPoint (M.mulVec p.vec) hMp with ⟨c, hc, hvec⟩
  have hMdet_inv : IsUnit (M⁻¹).det := by
    rw [Matrix.det_nonsing_inv]
    exact hM.ringInverse
  have hMinv : M⁻¹.mulVec (projActFun M p).vec ≠ 0 :=
    projAct_mulVec_ne_zero M⁻¹ hMdet_inv (projActFun M p)
  have hmul : M⁻¹.mulVec (projActFun M p).vec = c • p.vec := by
    rw [hact, hvec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
  have hcp : c • p.vec ≠ 0 := by
    rw [← hmul]
    exact hMinv
  rw [projActFun_eq M⁻¹ (projActFun M p) hMinv]
  exact (mkPoint_congr hMinv hcp hmul).trans
    ((mkPoint_smul c hc p.vec (pg23_vec_ne_zero p) hcp).trans (mkPoint_self p))

private lemma projAct_mul_inv (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (hM : IsUnit M.det)
    (p : PG23Point) : projActFun M (projActFun M⁻¹ p) = p := by
  have hMdet_inv : IsUnit (M⁻¹).det := by
    rw [Matrix.det_nonsing_inv]
    exact hM.ringInverse
  have hMinvp : M⁻¹.mulVec p.vec ≠ 0 := projAct_mulVec_ne_zero M⁻¹ hMdet_inv p
  have hact : projActFun M⁻¹ p = mkPoint (M⁻¹.mulVec p.vec) hMinvp := projActFun_eq M⁻¹ p hMinvp
  rcases vec_eq_smul_mkPoint (M⁻¹.mulVec p.vec) hMinvp with ⟨c, hc, hvec⟩
  have hMact : M.mulVec (projActFun M⁻¹ p).vec ≠ 0 :=
    projAct_mulVec_ne_zero M hM (projActFun M⁻¹ p)
  have hmul : M.mulVec (projActFun M⁻¹ p).vec = c • p.vec := by
    rw [hact, hvec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  have hcp : c • p.vec ≠ 0 := by
    rw [← hmul]
    exact hMact
  rw [projActFun_eq M (projActFun M⁻¹ p) hMact]
  exact (mkPoint_congr hMact hcp hmul).trans
    ((mkPoint_smul c hc p.vec (pg23_vec_ne_zero p) hcp).trans (mkPoint_self p))

private lemma projAct_bijective (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (hM : IsUnit M.det) :
    Function.Bijective (projActFun M) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨projActFun M⁻¹, ?_, ?_⟩
  · exact projAct_inv_mul M hM
  · exact projAct_mul_inv M hM

private lemma projAct_mkPoint (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (hM : IsUnit M.det)
    (v : Fin 3 → ZMod 3) (hv : v ≠ 0) (hMv : M.mulVec v ≠ 0) :
    projActFun M (mkPoint v hv) = mkPoint (M.mulVec v) hMv := by
  rcases vec_eq_smul_mkPoint v hv with ⟨c, hc, hvec⟩
  have hMp : M.mulVec (mkPoint v hv).vec ≠ 0 :=
    projAct_mulVec_ne_zero M hM (mkPoint v hv)
  have hmul : M.mulVec (mkPoint v hv).vec = c • M.mulVec v := by
    rw [hvec, Matrix.mulVec_smul]
  have hcMv : c • M.mulVec v ≠ 0 := by
    rw [← hmul]
    exact hMp
  have h1 : projActFun M (mkPoint v hv) =
      mkPoint (M.mulVec (mkPoint v hv).vec) hMp := by
    dsimp only [projActFun]; rw [dif_pos hMp]
  rw [h1]
  exact (mkPoint_congr hMp hcMv hmul).trans (mkPoint_smul c hc (M.mulVec v) hMv hcMv)

private lemma projAct_equivariant (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (hM : IsUnit M.det)
    (p₀ p x : PG23Point) :
    projActFun M (conwayMove p₀ p x) =
      conwayMove (projActFun M p₀) (projActFun M p) (projActFun M x) := by
  have hbij := projAct_bijective M hM
  by_cases hp : p₀ = p
  · subst hp
    simp [conwayMove]
  · have hMp : projActFun M p₀ ≠ projActFun M p := fun h => hp (hbij.1 h)
    have hqr0 := conway_qr_ne p₀ p hp
    have hqr1 := conway_qr_ne (projActFun M p₀) (projActFun M p) hMp
    have hMp0_ne : M.mulVec p₀.vec ≠ 0 := projAct_mulVec_ne_zero M hM p₀
    have hMp_ne : M.mulVec p.vec ≠ 0 := projAct_mulVec_ne_zero M hM p
    have hact0 : projActFun M p₀ = mkPoint (M.mulVec p₀.vec) hMp0_ne := by
      dsimp only [projActFun]; rw [dif_pos hMp0_ne]
    have hact1 : projActFun M p = mkPoint (M.mulVec p.vec) hMp_ne := by
      dsimp only [projActFun]; rw [dif_pos hMp_ne]
    rcases vec_eq_smul_mkPoint (M.mulVec p₀.vec) hMp0_ne with ⟨c₀, hc₀, hvec₀⟩
    rcases vec_eq_smul_mkPoint (M.mulVec p.vec) hMp_ne with ⟨c₁, hc₁, hvec₁⟩
    rw [← hact0] at hvec₀
    rw [← hact1] at hvec₁
    have hadd_ne : M.mulVec (p₀.vec + p.vec) ≠ 0 := by
      intro hz
      have hinv : M⁻¹.mulVec (M.mulVec (p₀.vec + p.vec)) = p₀.vec + p.vec := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
      rw [hz, Matrix.mulVec_zero] at hinv
      exact hqr0.1 hinv.symm
    have hsub_ne : M.mulVec (p₀.vec - p.vec) ≠ 0 := by
      intro hz
      have hinv : M⁻¹.mulVec (M.mulVec (p₀.vec - p.vec)) = p₀.vec - p.vec := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
      rw [hz, Matrix.mulVec_zero] at hinv
      exact hqr0.2 hinv.symm
    let q₀ := mkPoint (p₀.vec + p.vec) hqr0.1
    let r₀ := mkPoint (p₀.vec - p.vec) hqr0.2
    let q₁ := mkPoint ((projActFun M p₀).vec + (projActFun M p).vec) hqr1.1
    let r₁ := mkPoint ((projActFun M p₀).vec - (projActFun M p).vec) hqr1.2
    have hMq₀ : projActFun M q₀ = mkPoint (M.mulVec p₀.vec + M.mulVec p.vec) (by
        simpa [Matrix.mulVec_add] using hadd_ne) := by
      have h1 := projAct_mkPoint M hM (p₀.vec + p.vec) hqr0.1 hadd_ne
      simpa [Matrix.mulVec_add] using h1
    have hMr₀ : projActFun M r₀ = mkPoint (M.mulVec p₀.vec - M.mulVec p.vec) (by
        simpa [Matrix.mulVec_sub] using hsub_ne) := by
      have h1 := projAct_mkPoint M hM (p₀.vec - p.vec) hqr0.2 hsub_ne
      simpa [Matrix.mulVec_sub] using h1
    have hset : Equiv.swap q₁ r₁ = Equiv.swap (projActFun M q₀) (projActFun M r₀) := by
      have hc_cases : c₀ = c₁ ∨ c₀ = -c₁ := by
        clear hvec₀ hvec₁
        revert c₀ c₁ hc₀ hc₁
        decide
      rcases hc_cases with hc_eq | hc_neg
      · have hq_eq : q₁ = projActFun M q₀ := by
          have hv1 : (projActFun M p₀).vec + (projActFun M p).vec =
              c₀ • (M.mulVec p₀.vec + M.mulVec p.vec) := by
            rw [hvec₀, hvec₁, hc_eq]
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hne : c₀ • (M.mulVec p₀.vec + M.mulVec p.vec) ≠ 0 := by rw [← hv1]; exact hqr1.1
          rw [hMq₀]
          exact (mkPoint_congr hqr1.1 hne hv1).trans (mkPoint_smul c₀ hc₀ _ _ hne)
        have hr_eq : r₁ = projActFun M r₀ := by
          have hv2 : (projActFun M p₀).vec - (projActFun M p).vec =
              c₀ • (M.mulVec p₀.vec - M.mulVec p.vec) := by
            rw [hvec₀, hvec₁, hc_eq]
            ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hne : c₀ • (M.mulVec p₀.vec - M.mulVec p.vec) ≠ 0 := by rw [← hv2]; exact hqr1.2
          rw [hMr₀]
          exact (mkPoint_congr hqr1.2 hne hv2).trans (mkPoint_smul c₀ hc₀ _ _ hne)
        rw [hq_eq, hr_eq]
      · have hq_eq : q₁ = projActFun M r₀ := by
          have hv1 : (projActFun M p₀).vec + (projActFun M p).vec =
              c₀ • (M.mulVec p₀.vec - M.mulVec p.vec) := by
            rw [hvec₀, hvec₁, hc_neg]
            ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hne : c₀ • (M.mulVec p₀.vec - M.mulVec p.vec) ≠ 0 := by rw [← hv1]; exact hqr1.1
          rw [hMr₀]
          exact (mkPoint_congr hqr1.1 hne hv1).trans (mkPoint_smul c₀ hc₀ _ _ hne)
        have hr_eq : r₁ = projActFun M q₀ := by
          have hv2 : (projActFun M p₀).vec - (projActFun M p).vec =
              c₀ • (M.mulVec p₀.vec + M.mulVec p.vec) := by
            rw [hvec₀, hvec₁, hc_neg]
            ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hne : c₀ • (M.mulVec p₀.vec + M.mulVec p.vec) ≠ 0 := by rw [← hv2]; exact hqr1.2
          rw [hMq₀]
          exact (mkPoint_congr hqr1.2 hne hv2).trans (mkPoint_smul c₀ hc₀ _ _ hne)
        rw [hq_eq, hr_eq, Equiv.swap_comm]
    have hswap : ∀ (a b y : PG23Point),
        projActFun M (Equiv.swap a b y) = Equiv.swap (projActFun M a) (projActFun M b) (projActFun M y) := by
      intro a b y
      by_cases hya : y = a
      · subst hya; simp
      · by_cases hyb : y = b
        · subst hyb; simp
        · have h1 : projActFun M y ≠ projActFun M a := fun h => hya (hbij.1 h)
          have h2 : projActFun M y ≠ projActFun M b := fun h => hyb (hbij.1 h)
          rw [Equiv.swap_apply_of_ne_of_ne hya hyb, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hcm0 : conwayMove p₀ p = Equiv.swap p₀ p * Equiv.swap q₀ r₀ := by
      dsimp only [conwayMove]
      rw [dif_pos hp, dif_pos hqr0.1, dif_pos hqr0.2]
    have hcm1 : conwayMove (projActFun M p₀) (projActFun M p) =
        Equiv.swap (projActFun M p₀) (projActFun M p) * Equiv.swap q₁ r₁ := by
      dsimp only [conwayMove]
      rw [dif_pos hMp, dif_pos hqr1.1, dif_pos hqr1.2]
    rw [hcm0, hcm1, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply]
    rw [hswap p₀ p (Equiv.swap q₀ r₀ x), hswap q₀ r₀ x, ← hset]

end OMA.P_mo_176316

theorem OMA.solution : type_of% @OMA.S_mo_176316.main := by
  refine ⟨OMA.P_mo_176316.pg23_card, OMA.P_mo_176316.pg23_line_card,
    OMA.P_mo_176316.pg23_point_card, OMA.P_mo_176316.pg23_unique_join,
    OMA.P_mo_176316.pg23_unique_meet, ?_, OMA.P_mo_176316.conway_collinear_v4, ?_, ?_⟩
  · intro p₀ p hp
    exact ⟨OMA.P_mo_176316.conway_move_sq p₀ p hp,
      OMA.P_mo_176316.conway_move_symm p₀ p,
      OMA.P_mo_176316.conway_move_apply_l p₀ p hp,
      OMA.P_mo_176316.conway_move_apply_r p₀ p hp,
      OMA.P_mo_176316.conway_move_sign p₀ p hp,
      fun x hx => OMA.P_mo_176316.conway_move_no_fix_on_line p₀ p x hp hx,
      fun x hx => OMA.P_mo_176316.conway_move_fix_off_line p₀ p x hp hx⟩
  · intro p₀ w hw hlast
    exact OMA.P_mo_176316.walk_perm_general w p₀ p₀ hw hlast
  · intro M hM
    exact ⟨OMA.P_mo_176316.projAct_bijective M hM,
      fun p₀ p x => OMA.P_mo_176316.projAct_equivariant M hM p₀ p x⟩
