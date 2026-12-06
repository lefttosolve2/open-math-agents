import OMAStatements.S_mo_393568
import Mathlib

namespace OMA.P393568
open OMA.S_mo_393568

lemma frac_lt {a b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b < b') : b / (a + b) < b' / (a + b') := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma frac_le {a b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≤ b') : b / (a + b) ≤ b' / (a + b') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma frac_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < b / (a + b) ∧ b / (a + b) < 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

lemma angle_le {a b b' c c' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbb : b ≤ b')
    (hcc : c ≤ c') : angle a b c ≤ angle a b' c' := by
  unfold angle
  obtain ⟨u0, u1⟩ := frac_bounds ha hb
  obtain ⟨v0, v1⟩ := frac_bounds ha hc
  obtain ⟨u0', u1'⟩ := frac_bounds ha (lt_of_lt_of_le hb hbb)
  obtain ⟨v0', v1'⟩ := frac_bounds ha (lt_of_lt_of_le hc hcc)
  have hu := frac_le ha hb hbb
  have hv := frac_le ha hc hcc
  apply Real.arccos_le_arccos
  nlinarith [mul_le_mul hu hv v0.le u0'.le]

lemma angle_lt {a b b' c c' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbb : b < b')
    (hcc : c ≤ c') : angle a b c < angle a b' c' := by
  unfold angle
  obtain ⟨u0, u1⟩ := frac_bounds ha hb
  obtain ⟨v0, v1⟩ := frac_bounds ha hc
  obtain ⟨u0', u1'⟩ := frac_bounds ha (lt_trans hb hbb)
  obtain ⟨v0', v1'⟩ := frac_bounds ha (lt_of_lt_of_le hc hcc)
  have hu := frac_lt ha hb hbb
  have hv := frac_le ha hc hcc
  apply Real.arccos_lt_arccos
  · nlinarith [mul_lt_mul'' u1' v1' u0'.le v0'.le]
  · nlinarith [mul_lt_mul_of_pos_right hu v0, mul_le_mul_of_nonneg_left hv u0'.le]
  · nlinarith [mul_pos u0 v0]

lemma angle_comm (a b c : ℝ) : angle a b c = angle a c b := by
  unfold angle; ring_nf

lemma angle_scale {l a b c : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    angle (l * a) (l * b) (l * c) = angle a b c := by
  unfold angle
  congr 1
  have e1 : l * b / (l * a + l * b) = b / (a + b) := by
    rw [← mul_add, mul_div_mul_left _ _ hl.ne']
  have e2 : l * c / (l * a + l * c) = c / (a + c) := by
    rw [← mul_add, mul_div_mul_left _ _ hl.ne']
  rw [e1, e2]

end OMA.P393568

open Finset OMA.S_mo_393568 OMA.P393568 in
theorem OMA.solution : type_of% @OMA.S_mo_393568.main := by
  intro V _ _ corners B hpath P Q
  let ratio : V → ℝ := fun v => Q.radius v / P.radius v
  obtain ⟨vm, hvm⟩ := Finite.exists_max ratio
  set l := ratio vm with hl
  have hlpos : 0 < l := div_pos (Q.pos vm) (P.pos vm)
  have hQle : ∀ v, Q.radius v ≤ l * P.radius v := by
    intro v
    have := hvm v
    rw [div_le_iff₀ (P.pos v)] at this
    exact this
  -- key: an interior vertex of maximal ratio has all corner neighbours of maximal ratio
  have key : ∀ y, y ∉ B → ratio y = l → ∀ t ∈ corners y, ratio t.1 = l ∧ ratio t.2 = l := by
    intro y hyB hy t ht
    have hQy : Q.radius y = l * P.radius y := by
      have := hy; simp only [ratio] at this
      rw [div_eq_iff (P.pos y).ne'] at this; exact this
    have hterm : ∀ s ∈ corners y, angle (Q.radius y) (Q.radius s.1) (Q.radius s.2) ≤
        angle (P.radius y) (P.radius s.1) (P.radius s.2) := by
      intro s _
      rw [← angle_scale hlpos (P.pos y) (P.pos s.1) (P.pos s.2), hQy]
      exact angle_le (by have := P.pos y; positivity) (Q.pos _) (Q.pos _) (hQle _) (hQle _)
    have hsum : ∑ s ∈ corners y, (angle (P.radius y) (P.radius s.1) (P.radius s.2) -
        angle (Q.radius y) (Q.radius s.1) (Q.radius s.2)) = 0 := by
      rw [Finset.sum_sub_distrib, P.flat y hyB, Q.flat y hyB, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun s hs => sub_nonneg.2 (hterm s hs))).1
      hsum t ht
    have heq : angle (Q.radius y) (Q.radius t.1) (Q.radius t.2) =
        angle (l * P.radius y) (l * P.radius t.1) (l * P.radius t.2) := by
      rw [angle_scale hlpos (P.pos y) (P.pos t.1) (P.pos t.2)]; linarith
    rw [hQy] at heq
    have hly : 0 < l * P.radius y := by have := P.pos y; positivity
    have h1 : Q.radius t.1 = l * P.radius t.1 := by
      by_contra hne
      have hlt : Q.radius t.1 < l * P.radius t.1 := lt_of_le_of_ne (hQle _) hne
      have := angle_lt hly (Q.pos t.1) (Q.pos t.2) hlt (hQle t.2)
      linarith
    have h2 : Q.radius t.2 = l * P.radius t.2 := by
      by_contra hne
      have hlt : Q.radius t.2 < l * P.radius t.2 := lt_of_le_of_ne (hQle _) hne
      have := angle_lt hly (Q.pos t.2) (Q.pos t.1) hlt (hQle t.1)
      rw [angle_comm _ (Q.radius t.2), angle_comm _ (l * P.radius t.2)] at this
      linarith
    constructor
    · show Q.radius t.1 / P.radius t.1 = l
      rw [h1, mul_div_assoc, div_self (P.pos _).ne', mul_one]
    · show Q.radius t.2 / P.radius t.2 = l
      rw [h2, mul_div_assoc, div_self (P.pos _).ne', mul_one]
  obtain ⟨w0, hw0B, hreach⟩ := hpath vm
  have claim : ∀ y, Relation.ReflTransGen (fun x y => ∃ z, (y, z) ∈ corners x) vm y →
      (∃ w ∈ B, ratio w = l) ∨ ratio y = l := by
    intro y hy
    induction hy with
    | refl => exact Or.inr rfl
    | tail _ hstep ih =>
      rcases ih with h | h
      · exact Or.inl h
      · rename_i b c _
        by_cases hb : b ∈ B
        · exact Or.inl ⟨b, hb, h⟩
        · obtain ⟨z, hz⟩ := hstep
          exact Or.inr (key b hb h _ hz).1
  have hfin : ∃ w ∈ B, ratio w = l := by
    rcases claim w0 hreach with h | h
    · exact h
    · exact ⟨w0, hw0B, h⟩
  obtain ⟨w, hwB, hw⟩ := hfin
  refine ⟨w, hwB, fun v => ?_⟩
  show ratio v ≤ ratio w
  rw [hw]; exact hvm v
