import OMAStatements.S_mo_336630
import Mathlib

-- Problem: mo-336630
-- Upstream: https://mathoverflow.net/questions/336630
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_336630
open OMA.S_mo_336630

variable {k : Type} [CommRing k]

noncomputable def toLP (f : RawLaurent k) : AddMonoidAlgebra k ℤ :=
  (f.map fun t => AddMonoidAlgebra.single t.1 t.2).sum

theorem toLP_cons (t : Int × k) (f : RawLaurent k) :
    toLP (t :: f) = AddMonoidAlgebra.single t.1 t.2 + toLP f := by
  simp [toLP]

theorem toLP_append (f g : RawLaurent k) : toLP (f ++ g) = toLP f + toLP g := by
  simp [toLP]

theorem coeff_toLP (f : RawLaurent k) (m : ℤ) : (toLP f).coeff m = lCoeff f m := by
  induction f with
  | nil => simp [toLP, lCoeff]
  | cons t f ih =>
    rw [toLP_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rfl

theorem toLP_map_mul (d : Int) (c : k) (g : RawLaurent k) :
    toLP (g.map fun t2 => (d + t2.1, c * t2.2)) = AddMonoidAlgebra.single d c * toLP g := by
  induction g with
  | nil => simp [toLP]
  | cons t g ih =>
    rw [List.map_cons, toLP_cons, toLP_cons, ih, mul_add, AddMonoidAlgebra.single_mul_single]

theorem toLP_mul (f g : RawLaurent k) : toLP (lMul f g) = toLP f * toLP g := by
  induction f with
  | nil => simp [lMul, toLP]
  | cons t f ih =>
    have e : lMul (t :: f) g = (g.map fun t2 => (t.1 + t2.1, t.2 * t2.2)) ++ lMul f g := by
      simp [lMul]
    rw [e, toLP_append, toLP_map_mul, ih, toLP_cons, add_mul]

theorem lCoeff_append (f g : RawLaurent k) (m : ℤ) :
    lCoeff (f ++ g) m = lCoeff f m + lCoeff g m := by
  rw [← coeff_toLP, toLP_append, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_toLP,
    coeff_toLP]

theorem lCoeff_neg (f : RawLaurent k) (m : ℤ) : lCoeff (lNeg f) m = -lCoeff f m := by
  induction f with
  | nil => simp [lNeg, lCoeff]
  | cons t f ih =>
    change (if t.1 = m then -t.2 else 0) + lCoeff (lNeg f) m =
      -((if t.1 = m then t.2 else 0) + lCoeff f m)
    rw [ih]
    split_ifs <;> ring

theorem lCoeff_filter (P : ℤ → Prop) [DecidablePred P] (f : RawLaurent k) (m : ℤ) :
    lCoeff (f.filter fun t => decide (P t.1)) m = if P m then lCoeff f m else 0 := by
  induction f with
  | nil => simp [lCoeff]
  | cons t f ih =>
    by_cases hP : P t.1
    · rw [List.filter_cons_of_pos (by simpa using hP)]
      change (if t.1 = m then t.2 else 0) + lCoeff (f.filter fun t => decide (P t.1)) m =
        if P m then (if t.1 = m then t.2 else 0) + lCoeff f m else 0
      rw [ih]
      by_cases hm : t.1 = m
      · subst hm
        simp [hP]
      · simp [hm]
    · rw [List.filter_cons_of_neg (by simpa using hP), ih]
      change (if P m then lCoeff f m else 0) =
        if P m then (if t.1 = m then t.2 else 0) + lCoeff f m else 0
      by_cases hm : t.1 = m
      · subst hm
        simp [hP]
      · simp [hm]

theorem prodreg (x y : AddMonoidAlgebra k ℤ)
    (hx : ∀ m : ℤ, m < 0 → x.coeff m = 0) (hx1 : x.coeff 1 = 0)
    (hy : ∀ m : ℤ, m < 0 → y.coeff m = 0) (hy1 : y.coeff 1 = 0) :
    (∀ m : ℤ, m < 0 → (x * y).coeff m = 0) ∧ (x * y).coeff 1 = 0 := by
  have key : ∀ m : ℤ, (m < 0 ∨ m = 1) → (x * y).coeff m = 0 := by
    intro m hm
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    beta_reduce
    split_ifs with h
    · by_cases ha : a < 0
      · rw [hx a ha, zero_mul]
      · by_cases hb : b < 0
        · rw [hy b hb, mul_zero]
        · have hab : a = 1 ∨ b = 1 := by omega
          rcases hab with h1 | h1
          · rw [h1, hx1, zero_mul]
          · rw [h1, hy1, mul_zero]
    · rfl
  exact ⟨fun m hm => key m (Or.inl hm), key 1 (Or.inr rfl)⟩

theorem toLP_eq_zero_iff (f : RawLaurent k) : toLP f = 0 ↔ LEq f [] := by
  constructor
  · intro h m
    rw [← coeff_toLP, h]
    simp [lCoeff]
  · intro h
    rw [← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [coeff_toLP, h m]
    simp [lCoeff]

end OMA.Aux_mo_336630

open OMA.S_mo_336630 OMA.Aux_mo_336630 in
theorem OMA.solution : type_of% @OMA.S_mo_336630.main := by
  refine ⟨?_, ⟨ℚ, Rat.commRing, one_ne_zero, fun x => ?_⟩⟩
  swap
  · by_cases hx : x = 0
    · left; exact hx
    · right; exact ⟨x⁻¹, mul_inv_cancel₀ hx⟩
  intro k _ h1 hfield
  have hu : ∀ x : k, x ≠ 0 → ∃ y : k, x * y = 1 := fun x hx => (hfield x).resolve_left hx
  have nzd : NoZeroDivisors k := ⟨fun {a b} hab => by
    rcases hfield a with ha | ⟨c, hc⟩
    · left; exact ha
    · right
      calc b = (a * c) * b := by rw [hc, one_mul]
        _ = c * (a * b) := by ring
        _ = 0 := by rw [hab, mul_zero]⟩
  have hA : ∀ q : Option k, OnCuspidalCubic (nuCusp q) := by
    intro q
    cases q with
    | none => exact ⟨Or.inr (Or.inl h1), by simp [nuCusp]⟩
    | some t => exact ⟨Or.inr (Or.inr h1), by simp only [nuCusp]; ring⟩
  have hB : ∀ p : k × k × k, OnCuspidalCubic p → ∃ q : Option k, Proj2Eq p (nuCusp q) := by
    rintro ⟨x, y, z⟩ ⟨hnz, heq⟩
    simp only [IsNonZeroP2] at hnz
    simp only at heq
    by_cases hz : z = 0
    · subst hz
      have hx3 : x * x * x = 0 := by rw [← heq]; ring
      have hx : x = 0 := by simpa using hx3
      subst hx
      have hy : y ≠ 0 := by
        rcases hnz with h | h | h
        · exact absurd rfl h
        · exact h
        · exact absurd rfl h
      obtain ⟨u, hu1⟩ := hu y hy
      refine ⟨none, u, y, ?_, ?_, ?_, ?_⟩
      · rw [mul_comm]; exact hu1
      · simp [nuCusp]
      · simp only [nuCusp]; rw [mul_comm]; exact hu1.symm
      · simp [nuCusp]
    · obtain ⟨w, hw⟩ := hu z hz
      by_cases hx : x = 0
      · subst hx
        have hy2 : y * y * z = 0 := by rw [heq]; ring
        have hy : y = 0 := by simpa [hz] using hy2
        subst hy
        refine ⟨some 0, w, z, ?_, ?_, ?_, ?_⟩
        · rw [mul_comm]; exact hw
        · simp [nuCusp]
        · simp [nuCusp]
        · simp only [nuCusp]; rw [mul_comm]; exact hw.symm
      · obtain ⟨xi, hxi⟩ := hu x hx
        have htt : (y * xi) * (y * xi) = w * x := by
          linear_combination (xi * xi * w) * heq - (xi * xi * y * y) * hw
            + (w * x * (x * xi + 1)) * hxi
        refine ⟨some (y * xi), w, z, ?_, ?_, ?_, ?_⟩
        · rw [mul_comm]; exact hw
        · simp only [nuCusp]; exact htt
        · simp only [nuCusp]
          linear_combination (y * xi) * htt + (w * y) * hxi
        · simp only [nuCusp]; rw [mul_comm]; exact hw.symm
  have hfilt0 : ∀ (h : RawLaurent k) (m : ℤ),
      lCoeff (h.filter fun t => decide (t.1 < 0)) m = if m < 0 then lCoeff h m else 0 :=
    fun h m => lCoeff_filter (fun d => d < 0) h m
  have hD4 : ∀ h : RawLaurent k, IsCuspCoboundary h ↔ lCoeff h 1 = 0 := by
    intro h
    constructor
    · rintro ⟨f0, f1, hf0, hf1, he⟩
      rw [he 1, lAdd, lCoeff_append, hf0.2, hf1 1 (by norm_num), add_zero]
    · intro h1c
      have hfilt1 : ∀ m : ℤ,
          lCoeff (h.filter fun t => decide (0 ≤ t.1 ∧ t.1 ≠ 1)) m =
            if (0 ≤ m ∧ m ≠ 1) then lCoeff h m else 0 :=
        fun m => lCoeff_filter (fun d => 0 ≤ d ∧ d ≠ 1) h m
      refine ⟨h.filter fun t => decide (0 ≤ t.1 ∧ t.1 ≠ 1),
        h.filter fun t => decide (t.1 < 0), ⟨?_, ?_⟩, ?_, ?_⟩
      · intro m hm
        rw [hfilt1, if_neg (by omega)]
      · rw [hfilt1, if_neg (by omega)]
      · intro m hm
        rw [hfilt0, if_neg (by omega)]
      · intro m
        rw [lAdd, lCoeff_append, hfilt1, hfilt0]
        by_cases hm : m < 0
        · rw [if_neg (by omega), if_pos hm, zero_add]
        · by_cases hm1 : m = 1
          · rw [if_neg (by omega), if_neg hm, hm1, h1c, add_zero]
          · rw [if_pos (by omega), if_neg hm, add_zero]
  have hD5 : ∀ c : k, lCoeff (lMonomial c 1) 1 = c := by
    intro c
    simp [lMonomial, lCoeff]
  have hmono : ∀ (f : RawLaurent k), (∀ m : ℤ, m < 0 → lCoeff f m = 0) →
      (∀ m : ℤ, 0 < m → lCoeff f m = 0) → LEq f (lMonomial (lCoeff f 0) 0) := by
    intro f h0 h1' m
    rcases lt_trichotomy m 0 with h | h | h
    · have hne : (0 : ℤ) ≠ m := by omega
      rw [h0 m h]
      simp [lMonomial, lCoeff, hne]
    · subst h
      simp [lMonomial, lCoeff]
    · have hne : (0 : ℤ) ≠ m := by omega
      rw [h1' m h]
      simp [lMonomial, lCoeff, hne]
  refine ⟨⟨hA, hB, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, hD4, hD5, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro q1 q2 ⟨u, v, huv, e1, e2, e3⟩
    cases q1 with
    | none =>
      cases q2 with
      | none => rfl
      | some t =>
        have e3' : (1 : k) = u * 0 := e3
        rw [mul_zero] at e3'
        exact absurd e3' h1
    | some t1 =>
      cases q2 with
      | none =>
        have e3' : (0 : k) = u * 1 := e3
        rw [mul_one] at e3'
        rw [← e3', zero_mul] at huv
        exact absurd huv.symm h1
      | some t2 =>
        have e3' : (1 : k) = u * 1 := e3
        rw [mul_one] at e3'
        subst e3'
        have e1' : t2 * t2 = t1 * t1 := by simpa [nuCusp] using e1
        have e2' : t2 * t2 * t2 = t1 * t1 * t1 := by simpa [nuCusp] using e2
        congr 1
        by_cases ht : t1 = 0
        · subst ht
          have : t2 = 0 := by simpa using e1'
          exact this.symm
        · obtain ⟨s, hs⟩ := hu t1 ht
          linear_combination ((t2 - t1) * (t1 * s + 1)) * hs + (s * s * t2) * e1' - (s * s) * e2'
  · constructor
    · intro m hm
      have hne : (0 : ℤ) ≠ m := by omega
      simp [lMonomial, lCoeff, hne]
    · simp [lMonomial, lCoeff]
  · intro f g hf hg
    refine ⟨⟨fun m hm => ?_, ?_⟩, ⟨fun m hm => ?_, ?_⟩, ?_⟩
    · rw [lAdd, lCoeff_append, hf.1 m hm, hg.1 m hm, add_zero]
    · rw [lAdd, lCoeff_append, hf.2, hg.2, add_zero]
    · rw [lCoeff_neg, hf.1 m hm, neg_zero]
    · rw [lCoeff_neg, hf.2, neg_zero]
    · have P := prodreg (toLP f) (toLP g) (fun m hm => by rw [coeff_toLP]; exact hf.1 m hm)
        (by rw [coeff_toLP]; exact hf.2) (fun m hm => by rw [coeff_toLP]; exact hg.1 m hm)
        (by rw [coeff_toLP]; exact hg.2)
      rw [← toLP_mul] at P
      simp only [coeff_toLP] at P
      exact P
  · intro f g _ _ h
    have h0 : toLP (lMul f g) = 0 := (toLP_eq_zero_iff _).mpr h
    rw [toLP_mul] at h0
    rcases mul_eq_zero.mp h0 with h2 | h2
    · left; exact (toLP_eq_zero_iff _).mp h2
    · right; exact (toLP_eq_zero_iff _).mp h2
  · intro f h0 h1'
    exact hmono f h0 h1'
  · intro h
    have hfiltp : ∀ m : ℤ,
        lCoeff (h.filter fun t => decide (0 ≤ t.1)) m = if 0 ≤ m then lCoeff h m else 0 :=
      fun m => lCoeff_filter (fun d => 0 ≤ d) h m
    refine ⟨h.filter fun t => decide (0 ≤ t.1), h.filter fun t => decide (t.1 < 0), ?_, ?_, ?_⟩
    · intro m hm
      rw [hfiltp, if_neg (by omega)]
    · intro m hm
      rw [hfilt0, if_neg (by omega)]
    · intro m
      rw [lAdd, lCoeff_append, hfiltp, hfilt0]
      by_cases hm : m < 0
      · rw [if_neg (by omega), if_pos hm, zero_add]
      · rw [if_pos (by omega), if_neg hm, add_zero]
  · intro f hf h1'
    exact hmono f hf.1 h1'
  · intro hc
    have h2 := (hD4 _).mp hc
    rw [hD5] at h2
    exact h1 h2
  · intro p
    constructor
    · rintro ⟨h0, h2⟩ m
      change lCoeff p m = 0
      by_cases hm : m < 0
      · exact h0 m hm
      · have h3 := h2 (-m - 2) (by omega)
        rwa [show -(-m - 2 + 2) = m by ring] at h3
    · intro h
      exact ⟨fun m _ => h m, fun m _ => h _⟩
  · intro a b
    simp [dualMul, gaEmbed, add_comm]
  · intro a b h
    exact congrArg Prod.snd h
  · intro A Φ hproj hnu p q hp hq
    obtain ⟨q1, h1'⟩ := hB p hp
    obtain ⟨q2, h2'⟩ := hB q hq
    rw [hproj _ _ h1', hproj _ _ h2']
    exact hnu q1 q2
