import OMAStatements.S_mo_90923
import Mathlib

namespace OMA.P90923
open OMA.S_mo_90923

variable {G : Type*} [Group G]

theorem walk_trans {S : Set G} {a b : ℕ} {p q r : G}
    (h1 : Walk S a p q) (h2 : Walk S b q r) : Walk S (a + b) p r := by
  induction h2 with
  | nil x => exact h1
  | step p' hs ih => exact Walk.step (ih h1) hs

theorem decomp (S : Set G) (m : ℕ) {n : ℕ} {p q : G × Multiplicative (ZMod m)}
    (h : Walk (axes S m) n p q) :
    ∃ (a b : ℕ) (t : ℤ), a + b = n ∧ Walk S a p.1 q.1 ∧ t.natAbs ≤ b ∧
      q.2 = p.2 * Multiplicative.ofAdd ((t : ZMod m)) := by
  induction h with
  | nil x => exact ⟨0, 0, 0, rfl, Walk.nil _, le_refl _, by simp⟩
  | @step n x y p' s hs ih =>
    obtain ⟨a, b, t, hab, hw, ht, hq⟩ := ih
    rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2 | hs2⟩
    · refine ⟨a + 1, b, t, by omega, ?_, ht, ?_⟩
      · exact Walk.step hw hs1
      · show y.2 * s.2 = _
        rw [hs2, mul_one, hq]
    · refine ⟨a, b + 1, t + 1, by omega, ?_, by omega, ?_⟩
      · show Walk S a x.1 (y.1 * s.1)
        rw [hs1, mul_one]; exact hw
      · show y.2 * s.2 = _
        rw [hs2, hq, mul_assoc, ← ofAdd_add, Int.cast_add, Int.cast_one]
    · refine ⟨a, b + 1, t - 1, by omega, ?_, by omega, ?_⟩
      · show Walk S a x.1 (y.1 * s.1)
        rw [hs1, mul_one]; exact hw
      · show y.2 * s.2 = _
        rw [hs2, hq, mul_assoc, ← ofAdd_add, Int.cast_sub, Int.cast_one, sub_eq_add_neg]

theorem lift_walk (S : Set G) (m : ℕ) {a : ℕ} {x g : G} (h : Walk S a x g)
    (z : Multiplicative (ZMod m)) : Walk (axes S m) a (x, z) (g, z) := by
  induction h with
  | nil x => exact Walk.nil _
  | @step n x y p' s hs ih =>
    have h1 : ((s, 1) : G × Multiplicative (ZMod m)) ∈ axes S m := Or.inl ⟨hs, rfl⟩
    have h2 := Walk.step ih h1
    have h3 : ((y, z) : G × Multiplicative (ZMod m)) * (s, 1) = (y * s, z) := by
      rw [Prod.mk_mul_mk, mul_one]
    rw [h3] at h2
    exact h2

theorem vert_pos (S : Set G) (m : ℕ) (g : G) (z : Multiplicative (ZMod m)) (j : ℕ) :
    Walk (axes S m) j (g, z) (g, z * Multiplicative.ofAdd (((j : ℤ)) : ZMod m)) := by
  induction j with
  | zero =>
    have h0 : z * Multiplicative.ofAdd ((((0 : ℕ) : ℤ)) : ZMod m) = z := by simp
    rw [h0]
    exact Walk.nil _
  | succ j ih =>
    have h1 : ((1, Multiplicative.ofAdd 1) : G × Multiplicative (ZMod m)) ∈ axes S m :=
      Or.inr ⟨rfl, Or.inl rfl⟩
    have h2 := Walk.step ih h1
    have h3 : ((g, z * Multiplicative.ofAdd (((j : ℤ)) : ZMod m)) :
        G × Multiplicative (ZMod m)) * (1, Multiplicative.ofAdd 1)
        = (g, z * Multiplicative.ofAdd ((((j + 1 : ℕ) : ℤ)) : ZMod m)) := by
      rw [Prod.mk_mul_mk, mul_one, mul_assoc, ← ofAdd_add]
      push_cast
      rfl
    rw [h3] at h2
    exact h2

theorem vert_neg (S : Set G) (m : ℕ) (g : G) (z : Multiplicative (ZMod m)) (j : ℕ) :
    Walk (axes S m) j (g, z) (g, z * Multiplicative.ofAdd (((-(j : ℤ) : ℤ)) : ZMod m)) := by
  induction j with
  | zero =>
    have h0 : z * Multiplicative.ofAdd (((-((0 : ℕ) : ℤ) : ℤ)) : ZMod m) = z := by simp
    rw [h0]
    exact Walk.nil _
  | succ j ih =>
    have h1 : ((1, Multiplicative.ofAdd (-1)) : G × Multiplicative (ZMod m)) ∈ axes S m :=
      Or.inr ⟨rfl, Or.inr rfl⟩
    have h2 := Walk.step ih h1
    have h3 : ((g, z * Multiplicative.ofAdd (((-(j : ℤ) : ℤ)) : ZMod m)) :
        G × Multiplicative (ZMod m)) * (1, Multiplicative.ofAdd (-1))
        = (g, z * Multiplicative.ofAdd (((-((j + 1 : ℕ) : ℤ) : ℤ)) : ZMod m)) := by
      rw [Prod.mk_mul_mk, mul_one, mul_assoc, ← ofAdd_add]
      push_cast
      congr 3
      ring
    rw [h3] at h2
    exact h2

theorem build (S : Set G) (m : ℕ) {a : ℕ} {x g : G} (h : Walk S a x g)
    (z : Multiplicative (ZMod m)) (t : ℤ) :
    Walk (axes S m) (a + t.natAbs) (x, z)
      (g, z * Multiplicative.ofAdd ((t : ZMod m))) := by
  have h1 := lift_walk S m h z
  rcases Int.natAbs_eq t with ht | ht
  · have h2 := vert_pos S m g z t.natAbs
    rw [← ht] at h2
    exact walk_trans h1 h2
  · have h2 := vert_neg S m g z t.natAbs
    rw [← ht] at h2
    exact walk_trans h1 h2

theorem sphere_data (S : Set G) (m : ℕ) (x : G × Multiplicative (ZMod m)) (r : ℕ)
    (y : G × Multiplicative (ZMod m))
    (hy : Walk (axes S m) r x y ∧ ∀ k < r, ¬ Walk (axes S m) k x y) :
    ∃ (a : ℕ) (t : ℤ), a + t.natAbs = r ∧ Walk S a x.1 y.1 ∧
      y.2 = x.2 * Multiplicative.ofAdd ((t : ZMod m)) := by
  obtain ⟨a, b, t, hab, hw, ht, hq⟩ := decomp S m hy.1
  refine ⟨a, t, ?_, hw, hq⟩
  by_contra hne
  have hlt : a + t.natAbs < r := by omega
  have hb := build S m hw x.2 t
  rw [← hq] at hb
  exact hy.2 _ hlt hb

theorem sphere_a_le (S : Set G) (m : ℕ) (x : G × Multiplicative (ZMod m)) (r : ℕ)
    (y : G × Multiplicative (ZMod m))
    (hy : Walk (axes S m) r x y ∧ ∀ k < r, ¬ Walk (axes S m) k x y)
    {a : ℕ} {t : ℤ} (hr : a + t.natAbs = r)
    (hq : y.2 = x.2 * Multiplicative.ofAdd ((t : ZMod m)))
    {a' : ℕ} (hw : Walk S a' x.1 y.1) : a ≤ a' := by
  by_contra hlt
  have hb := build S m hw x.2 t
  rw [← hq] at hb
  exact hy.2 (a' + t.natAbs) (by omega) hb

theorem exists_beta (S : Set G) (m : ℕ) (x : G × Multiplicative (ZMod m)) (r : ℕ) (g : G) :
    ∃ b : ℕ, ∀ y : G × Multiplicative (ZMod m),
      (Walk (axes S m) r x y ∧ ∀ k < r, ¬ Walk (axes S m) k x y) → y.1 = g →
      (y.2 = x.2 * Multiplicative.ofAdd (((b : ℤ)) : ZMod m) ∨
        y.2 = x.2 * Multiplicative.ofAdd (((-(b : ℤ) : ℤ)) : ZMod m)) := by
  by_cases h : ∃ y : G × Multiplicative (ZMod m),
      (Walk (axes S m) r x y ∧ ∀ k < r, ¬ Walk (axes S m) k x y) ∧ y.1 = g
  · obtain ⟨y0, hy0, hg0⟩ := h
    obtain ⟨a0, t0, hr0, hw0, hq0⟩ := sphere_data S m x r y0 hy0
    refine ⟨t0.natAbs, ?_⟩
    intro y hy hg
    obtain ⟨a, t, hr, hw, hq⟩ := sphere_data S m x r y hy
    have e : y.1 = y0.1 := by rw [hg, hg0]
    have h1 : a ≤ a0 := sphere_a_le S m x r y hy hr hq (by rw [e]; exact hw0)
    have h2 : a0 ≤ a := sphere_a_le S m x r y0 hy0 hr0 hq0 (by rw [← e]; exact hw)
    have h3 : t.natAbs = t0.natAbs := by omega
    rcases Int.natAbs_eq t with ht | ht
    · left
      rw [hq, ← h3, ← ht]
    · right
      rw [hq, ← h3, ← ht]
  · refine ⟨0, ?_⟩
    intro y hy hg
    exact absurd ⟨y, hy, hg⟩ h

end OMA.P90923

theorem OMA.solution : type_of% @OMA.S_mo_90923.main := by
  intro G _ _ S _symm _gen m _ x r
  classical
  choose β hβ using OMA.P90923.exists_beta S m x r
  have hφ : Function.Injective
      (fun y : OMA.S_mo_90923.Sphere (OMA.S_mo_90923.axes S m) x r =>
        ((y.1.1, decide (y.1.2 = x.2 * Multiplicative.ofAdd (((β y.1.1 : ℤ)) : ZMod m))) :
          G × Bool)) := by
    intro y y' h
    have h' := Prod.ext_iff.mp h
    have h1 : y.1.1 = y'.1.1 := h'.1
    have h2 : decide (y.1.2 = x.2 * Multiplicative.ofAdd (((β y.1.1 : ℤ)) : ZMod m))
        = decide (y'.1.2 = x.2 * Multiplicative.ofAdd (((β y'.1.1 : ℤ)) : ZMod m)) := h'.2
    apply Subtype.ext
    apply Prod.ext h1
    have hy := hβ y.1.1 y.1 y.2 rfl
    have hy' := hβ y'.1.1 y'.1 y'.2 rfl
    rw [← h1] at hy' h2
    by_cases hc : y.1.2 = x.2 * Multiplicative.ofAdd (((β y.1.1 : ℤ)) : ZMod m)
    · have hc' : y'.1.2 = x.2 * Multiplicative.ofAdd (((β y.1.1 : ℤ)) : ZMod m) :=
        (decide_eq_decide.mp h2).mp hc
      rw [hc, hc']
    · have hc' : ¬ y'.1.2 = x.2 * Multiplicative.ofAdd (((β y.1.1 : ℤ)) : ZMod m) :=
        fun hcc => hc ((decide_eq_decide.mp h2).mpr hcc)
      rcases hy with hy | hy
      · exact absurd hy hc
      · rcases hy' with hy' | hy'
        · exact absurd hy' hc'
        · rw [hy, hy']
  have hfin : Finite (G × Bool) := inferInstance
  calc Nat.card (OMA.S_mo_90923.Sphere (OMA.S_mo_90923.axes S m) x r)
      ≤ Nat.card (G × Bool) := Nat.card_le_card_of_injective _ hφ
    _ = 2 * Fintype.card G := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_bool, mul_comm]
