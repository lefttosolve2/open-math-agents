import OMAStatements.S_mo_354243
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_354243

namespace X176w1A

theorem gr_ring (x y z : Gr25Chow) :
      Gr25Chow.add (Gr25Chow.add x y) z = Gr25Chow.add x (Gr25Chow.add y z) ∧
      Gr25Chow.add x y = Gr25Chow.add y x ∧
      Gr25Chow.add x Gr25Chow.zero = x ∧
      Gr25Chow.add x (Gr25Chow.neg x) = Gr25Chow.zero ∧
      Gr25Chow.mul (Gr25Chow.mul x y) z = Gr25Chow.mul x (Gr25Chow.mul y z) ∧
      Gr25Chow.mul x y = Gr25Chow.mul y x ∧
      Gr25Chow.mul x Gr25Chow.one = x ∧
      Gr25Chow.mul x (Gr25Chow.add y z) =
        Gr25Chow.add (Gr25Chow.mul x y) (Gr25Chow.mul x z) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := y
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := z
  simp only [Gr25Chow.add, Gr25Chow.mul, Gr25Chow.zero, Gr25Chow.one, Gr25Chow.neg,
    Gr25Chow.sub, Gr25Chow.smul, Gr25Chow.mulC1, Gr25Chow.mulC2, Gr25Chow.mk.injEq]
  and_intros <;> ring

theorem inc_ring (a b c : IncidenceChow) :
      IncidenceChow.add (IncidenceChow.add a b) c =
        IncidenceChow.add a (IncidenceChow.add b c) ∧
      IncidenceChow.add a b = IncidenceChow.add b a ∧
      IncidenceChow.add a IncidenceChow.zero = a ∧
      IncidenceChow.add a (IncidenceChow.neg a) = IncidenceChow.zero ∧
      IncidenceChow.mul (IncidenceChow.mul a b) c =
        IncidenceChow.mul a (IncidenceChow.mul b c) ∧
      IncidenceChow.mul a b = IncidenceChow.mul b a ∧
      IncidenceChow.mul a IncidenceChow.one = a ∧
      IncidenceChow.mul a (IncidenceChow.add b c) =
        IncidenceChow.add (IncidenceChow.mul a b) (IncidenceChow.mul a c) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := a
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := b
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7⟩ := c
  simp only [IncidenceChow.add, IncidenceChow.mul, IncidenceChow.zero, IncidenceChow.one,
    IncidenceChow.neg, IncidenceChow.smul, IncidenceChow.mulH, IncidenceChow.mulXi,
    IncidenceChow.mk.injEq]
  and_intros <;> ring

theorem pull_hom (a b : IncidenceChow) :
      pullbackC0 (IncidenceChow.add a b) = LineChow.add (pullbackC0 a) (pullbackC0 b) ∧
      pullbackC0 (IncidenceChow.mul a b) = LineChow.mul (pullbackC0 a) (pullbackC0 b) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := a
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := b
  simp only [IncidenceChow.add, IncidenceChow.mul, pullbackC0, LineChow.add, LineChow.mul,
    IncidenceChow.smul, IncidenceChow.mulH, IncidenceChow.mulXi, LineChow.mk.injEq]
  and_intros <;> first | trivial | ring

theorem scroll_val : scrollDegreeGr25 = 320 := by rfl

theorem fulton_val : fultonIncidentCount = 81 := by rfl

theorem k3_val (d : K3HyperplaneData) :
    d.scrollClassCoeff = 80 ∧ d.lineSelfInt = -2 ∧ d.residualDotL = 82 ∧
      d.incidentCount = 81 ∧ d.incidentCount = fultonIncidentCount := by
  have h1 := d.scrollClass_eq
  have h2 := d.adjunction_eq
  have h3 := d.scrollRestrict_eq
  have h4 := d.incidentCount_eq
  rw [scroll_val] at h1
  rw [fulton_val]
  omega

/-- extension by zero to ℕ -/
def ex {d : Nat} (p : HomogPoly d) (k : ℕ) : ℤ := if h : k < d + 1 then p ⟨k, h⟩ else 0

theorem ex_inj {d : Nat} {p q : HomogPoly d} : p = q ↔ ∀ k, ex p k = ex q k := by
  constructor
  · rintro rfl k; rfl
  · intro h
    funext i
    have := h i.val
    simpa [ex, i.isLt] using this

theorem ex_mulX0 {d : Nat} (p : HomogPoly d) (k : ℕ) : ex (HomogPoly.mulX0 p) k = ex p k := by
  unfold ex HomogPoly.mulX0
  by_cases h1 : k < d + 1
  · simp [h1, show k < d + 1 + 1 by omega]
  · simp [h1]

theorem ex_mulX1 {d : Nat} (p : HomogPoly d) (k : ℕ) :
    ex (HomogPoly.mulX1 p) k = if k = 0 then 0 else ex p (k - 1) := by
  unfold ex HomogPoly.mulX1
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · by_cases h1 : k < d + 1 + 1
    · simp [h1, show k ≠ 0 by omega, show k - 1 < d + 1 by omega, h]
    · simp [h1, show k ≠ 0 by omega, show ¬ k - 1 < d + 1 by omega]

theorem ex_add {d : Nat} (p q : HomogPoly d) (k : ℕ) :
    ex (HomogPoly.add p q) k = ex p k + ex q k := by
  unfold ex HomogPoly.add; split_ifs <;> simp

theorem ex_sub {d : Nat} (p q : HomogPoly d) (k : ℕ) :
    ex (HomogPoly.sub p q) k = ex p k - ex q k := by
  unfold ex HomogPoly.sub; split_ifs <;> simp

theorem ex_neg {d : Nat} (p : HomogPoly d) (k : ℕ) :
    ex (HomogPoly.neg p) k = - ex p k := by
  unfold ex HomogPoly.neg; split_ifs <;> simp

theorem ex_zero (d : Nat) (k : ℕ) : ex (HomogPoly.zero d) k = 0 := by
  unfold ex HomogPoly.zero; split_ifs <;> simp

theorem ex_big {d : Nat} (p : HomogPoly d) (k : ℕ) (hk : d + 1 ≤ k) : ex p k = 0 := by
  unfold ex; simp [show ¬ k < d + 1 by omega]

theorem ex_cubic {d : Nat} (p2 p3 p4 : HomogPoly d) (k : ℕ) :
    ex (cubicPartialMap p2 p3 p4) k = ex p2 k + (if k < 2 then 0 else ex p3 (k - 2)) +
      (if k < 3 then 0 else ex p4 (k - 3)) := by
  unfold cubicPartialMap
  simp only [ex_add, ex_mulX0, ex_mulX1]
  congr 1
  · congr 1
    by_cases h0 : k = 0
    · simp [h0]
    by_cases h1 : k = 1
    · simp [h1]
    simp [h0, h1, show ¬ k < 2 by omega, show k - 1 ≠ 0 by omega, show k - 1 - 1 = k - 2 by omega]
  · by_cases h0 : k = 0
    · simp [h0]
    by_cases h1 : k = 1
    · simp [h1]
    by_cases h2 : k = 2
    · simp [h2]
    simp [h0, h1, h2, show ¬ k < 3 by omega, show k - 1 ≠ 0 by omega, show k - 1 - 1 ≠ 0 by omega,
      show k - 1 - 1 - 1 = k - 3 by omega]

theorem syz_eq {d : Nat} {p2 p3 p4 : HomogPoly d} :
    cubicPartialMap p2 p3 p4 = HomogPoly.zero (d + 3) ↔
      ∀ k, ex p2 k + (if k < 2 then 0 else ex p3 (k - 2)) +
        (if k < 3 then 0 else ex p4 (k - 3)) = 0 := by
  rw [ex_inj]
  simp only [ex_cubic, ex_zero]

theorem part4a (p2 p3 p4 : HomogPoly 1) :
      cubicPartialMap p2 p3 p4 = HomogPoly.zero 4 ↔
      ∃ u : HomogPoly 0,
        (p2 = HomogPoly.zero 1 ∧ p3 = HomogPoly.mulX1 u ∧
          p4 = HomogPoly.neg (HomogPoly.mulX0 u)) ∧
        ∀ u' : HomogPoly 0,
          (p2 = HomogPoly.zero 1 ∧ p3 = HomogPoly.mulX1 u' ∧
            p4 = HomogPoly.neg (HomogPoly.mulX0 u')) → u' = u := by
  rw [syz_eq]
  constructor
  · intro H
    have h0 := H 0
    have h1 := H 1
    have h2 := H 2
    have h3 := H 3
    have h4 := H 4
    simp only [show ex p2 2 = 0 from ex_big _ _ (by omega), show ex p2 3 = 0 from ex_big _ _ (by omega),
      show ex p2 4 = 0 from ex_big _ _ (by omega), show ex p3 2 = 0 from ex_big _ _ (by omega)] at h2 h3 h4
    norm_num at h0 h1 h2 h3 h4
    have hu : ∀ j, ex (fun _ : Fin 1 => p3 1) j = ex p3 (j + 1) := by
      intro j
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; rfl
      · rw [ex_big _ _ (by omega), ex_big _ _ (by omega)]
    refine ⟨fun _ => p3 1, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [ex_inj]; intro k
      rw [ex_zero]
      rcases k with _ | _ | k
      · exact h0
      · exact h1
      · exact ex_big _ _ (by omega)
    · rw [ex_inj]; intro k
      rw [ex_mulX1]
      rcases k with _ | k
      · simpa using h2
      · simp [hu]
    · rw [ex_inj]; intro k
      rw [ex_neg, ex_mulX0, hu]
      rcases k with _ | _ | k
      · linarith
      · rw [h4, ex_big p3 2 (by omega)]; simp
      · rw [ex_big _ _ (by omega), ex_big _ _ (by omega)]; simp
    · rintro u' ⟨_, h3', _⟩
      funext i
      obtain ⟨i, hi⟩ := i
      obtain rfl : i = 0 := by omega
      have := (ex_inj.mp h3') 1
      rw [ex_mulX1] at this
      simpa [ex] using this.symm
  · rintro ⟨u, ⟨rfl, rfl, rfl⟩, _⟩ k
    simp only [ex_zero, ex_mulX1, ex_neg, ex_mulX0]
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp
    · have : ¬ (k + 3 < 2) := by omega
      have h' : ¬ (k + 3 < 3) := by omega
      simp only [this, h', if_false, show k + 3 - 2 ≠ 0 by omega, show k + 3 - 2 - 1 = k + 3 - 3 by omega]
      ring

theorem part4b (m : Nat) (p2 p3 p4 : HomogPoly (m + 2)) :
      cubicPartialMap p2 p3 p4 = HomogPoly.zero (m + 5) ↔
      ∃ uv : HomogPoly (m + 1) × HomogPoly m,
        (p2 = HomogPoly.mulX1 (HomogPoly.mulX1 uv.2) ∧
          p3 = HomogPoly.sub (HomogPoly.mulX1 uv.1)
            (HomogPoly.mulX0 (HomogPoly.mulX0 uv.2)) ∧
          p4 = HomogPoly.neg (HomogPoly.mulX0 uv.1)) ∧
        ∀ uv' : HomogPoly (m + 1) × HomogPoly m,
          (p2 = HomogPoly.mulX1 (HomogPoly.mulX1 uv'.2) ∧
            p3 = HomogPoly.sub (HomogPoly.mulX1 uv'.1)
              (HomogPoly.mulX0 (HomogPoly.mulX0 uv'.2)) ∧
            p4 = HomogPoly.neg (HomogPoly.mulX0 uv'.1)) → uv' = uv := by
  rw [syz_eq]
  constructor
  · intro H
    have h0 := H 0
    have h1 := H 1
    norm_num at h0 h1
    have hend := H (m + 5)
    simp only [show ¬ (m + 5 < 2) by omega, show ¬ (m + 5 < 3) by omega, if_false,
      ex_big p2 (m + 5) (by omega), ex_big p3 (m + 5 - 2) (by omega), show m + 5 - 3 = m + 2 by omega,
      zero_add] at hend
    let u : HomogPoly (m + 1) := fun j => - p4 ⟨j.val, by omega⟩
    let v : HomogPoly m := fun j => p2 ⟨j.val + 2, by omega⟩
    have hu : ∀ j, ex u j = - ex p4 j := by
      intro j
      by_cases hj : j < m + 2
      · simp [ex, u, hj, show j < m + 2 + 1 by omega]
      · by_cases hj' : j = m + 2
        · subst hj'; rw [hend, ex_big _ _ (by omega)]; simp
        · rw [ex_big _ _ (by omega), ex_big _ _ (by omega)]; simp
    have hv : ∀ j, ex v j = ex p2 (j + 2) := by
      intro j
      by_cases hj : j < m + 1
      · simp [ex, v, hj, show j + 2 < m + 2 + 1 by omega]
      · rw [ex_big _ _ (by omega), ex_big _ _ (by omega)]
    refine ⟨(u, v), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [ex_inj]; intro k
      simp only [ex_mulX1, hv]
      rcases k with _ | _ | k
      · exact h0
      · exact h1
      · simp
    · rw [ex_inj]; intro k
      simp only [ex_mulX1, ex_sub, ex_mulX0, hu, hv]
      have := H (k + 2)
      simp only [show ¬ (k + 2 < 2) by omega, if_false, show k + 2 - 2 = k by omega] at this
      rcases k with _ | k
      · simp at this ⊢; linarith
      · simp only [show ¬ (k + 1 + 2 < 3) by omega, if_false,
          show k + 1 + 2 - 3 = k by omega] at this
        simp; linarith
    · rw [ex_inj]; intro k
      rw [ex_neg, ex_mulX0, hu]; ring
    · rintro ⟨u', v'⟩ ⟨h2', _, h4'⟩
      simp only [Prod.mk.injEq]
      constructor
      · rw [ex_inj]; intro k
        have := (ex_inj.mp h4') k
        rw [ex_neg, ex_mulX0] at this
        rw [hu, this]; ring
      · rw [ex_inj]; intro k
        have := (ex_inj.mp h2') (k + 2)
        simp only [ex_mulX1] at this
        rw [hv, this]; simp
  · rintro ⟨⟨u, v⟩, ⟨rfl, rfl, rfl⟩, _⟩ k
    simp only [ex_mulX1, ex_neg, ex_mulX0, ex_sub]
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp
    · simp only [show ¬ (k + 3 < 2) by omega, show ¬ (k + 3 < 3) by omega, if_false,
        show k + 3 ≠ 0 by omega, show k + 3 - 1 ≠ 0 by omega, show k + 3 - 2 ≠ 0 by omega,
        show k + 3 - 1 - 1 = k + 1 by omega, show k + 3 - 2 - 1 = k by omega,
        show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega,
        show k + 1 - 1 = k by omega, show k + 1 ≠ 0 by omega]
      ring

end X176w1A

open X176w1A in
theorem OMA.solution : type_of% @OMA.S_mo_354243.main := by
  refine ⟨gr_ring, ?_, ?_, ?_, scroll_val, inc_ring, ?_, pull_hom, ?_, ?_, ?_, fulton_val,
    k3_val, ?_, ⟨⟨80, -2, 82, 81, by rw [scroll_val]; norm_num, by norm_num, by norm_num,
      by norm_num⟩, rfl⟩, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · intro a b; ring
  · rfl
  · exact ⟨rfl, rfl⟩
  · rfl
  · rfl
  · rfl
  · intro d1 d2; rw [(k3_val d1).2.2.2.1, (k3_val d2).2.2.2.1]
  · intro x0 x1 h0 _ h1
    refine ⟨?_, ?_⟩
    · have : x0 ^ 3 = 0 := by rw [← h0]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    · have : x1 ^ 3 = 0 := by rw [← h1]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this
  · exact part4a
  · exact part4b
