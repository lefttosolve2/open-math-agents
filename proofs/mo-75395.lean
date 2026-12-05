import OMAStatements.S_mo_75395
import Mathlib

/-!
Reduce coordinates in the basis modulo 2. A shortest vector is never twice a lattice vector, so its
class is nonzero; two shortest vectors with the same class are equal or opposite, by the
parallelogram law applied to their half-sum and half-difference. So each nonzero class carries at
most two shortest vectors, which gives an injection into (nonzero classes) times Bool.
-/

theorem OMA.solution : type_of% @OMA.S_mo_75395.main := by
  intro n E _ _ L b S
  obtain ⟨φ, hφ⟩ : ∃ φ : L → (Fin n → ZMod 2), ∀ x i, φ x i = ((b.repr x i : ℤ) : ZMod 2) :=
    ⟨fun x i => ((b.repr x i : ℤ) : ZMod 2), fun _ _ => rfl⟩
  have half : ∀ z : L, (∀ i, (2 : ℤ) ∣ b.repr z i) → ∃ w : L, z = w + w := by
    intro z hz
    refine ⟨∑ i, (b.repr z i / 2) • b i, ?_⟩
    rw [← Finset.sum_add_distrib]
    conv_lhs => rw [← b.sum_repr z]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    have := hz i
    omega
  have nn : ∀ w : L, ‖((w + w : L) : E)‖ = 2 * ‖(w : E)‖ := by
    intro w
    rw [Submodule.coe_add, ← two_smul ℝ (w : E), norm_smul, Real.norm_two]
  have pos : ∀ w : L, w ≠ 0 → 0 < ‖(w : E)‖ := fun w hw =>
    norm_pos_iff.mpr fun h => hw (Subtype.ext h)
  have ev : ∀ x y : L, φ x = φ y → ∀ i, (2 : ℤ) ∣ b.repr x i - b.repr y i := by
    intro x y h i
    have h1 := congrFun h i
    rw [hφ, hφ] at h1
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp h1
    have h3 : (2 : ℤ) ∣ b.repr y i - b.repr x i := by exact_mod_cast h2
    omega
  have F1 : ∀ x : L, (x ≠ 0 ∧ ∀ y : L, y ≠ 0 → ‖(x : E)‖ ≤ ‖(y : E)‖) → φ x ≠ 0 := by
    intro x hx h0
    have hd : ∀ i, (2 : ℤ) ∣ b.repr x i := by
      intro i
      have h1 := congrFun h0 i
      rw [hφ] at h1
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h1
    obtain ⟨w, hw⟩ := half x hd
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hx.1 (by rw [hw, add_zero])
    have h1 := hx.2 w hw0
    have h2 := pos w hw0
    rw [hw, nn] at h1
    linarith
  have F2 : ∀ x y : L, (x ≠ 0 ∧ ∀ z : L, z ≠ 0 → ‖(x : E)‖ ≤ ‖(z : E)‖) →
      (y ≠ 0 ∧ ∀ z : L, z ≠ 0 → ‖(y : E)‖ ≤ ‖(z : E)‖) → φ x = φ y → x = y ∨ x = -y := by
    intro x y hx hy hxy
    by_cases h1 : x = y
    · exact Or.inl h1
    by_cases h2 : x = -y
    · exact Or.inr h2
    exfalso
    have e := ev x y hxy
    obtain ⟨w, hw⟩ := half (x - y) (fun i => by rw [map_sub, Finsupp.sub_apply]; exact e i)
    obtain ⟨w', hw'⟩ := half (x + y) (fun i => by
      rw [map_add, Finsupp.add_apply]
      have := e i
      omega)
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [add_zero] at hw
      exact h1 (sub_eq_zero.mp hw)
    have hw0' : w' ≠ 0 := by
      rintro rfl
      rw [add_zero] at hw'
      exact h2 (eq_neg_of_add_eq_zero_left hw')
    have a1 := hx.2 w hw0
    have a2 := hx.2 w' hw0'
    have a3 := hx.2 y hy.1
    have a4 := hy.2 x hx.1
    have a5 := pos x hx.1
    have par := parallelogram_law_with_norm ℝ (x : E) (y : E)
    have e1 : (x : E) + y = ((w' + w' : L) : E) := by rw [← hw', Submodule.coe_add]
    have e2 : (x : E) - y = ((w + w : L) : E) := by rw [← hw, Submodule.coe_sub]
    rw [e1, e2, nn, nn] at par
    nlinarith [mul_le_mul a1 a1 a5.le (a5.le.trans a1), mul_le_mul a2 a2 a5.le (a5.le.trans a2)]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : S → {c : Fin n → ZMod 2 // c ≠ 0} × Bool, Function.Injective ψ := by
    classical
    refine ⟨fun x => (⟨φ x.1, F1 x.1 x.2⟩,
      decide (x = (⟨x, rfl⟩ : ∃ z : S, φ z.1 = φ x.1).choose)), ?_⟩
    intro x y hxy
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
    obtain ⟨hc, hb⟩ := hxy
    have key : ∀ c c' (h : ∃ z : S, φ z.1 = c) (h' : ∃ z : S, φ z.1 = c'), c = c' →
        h.choose = h'.choose := by
      rintro c c' h h' rfl
      rfl
    rw [key _ _ (⟨y, rfl⟩ : ∃ z : S, φ z.1 = φ y.1) (⟨x, rfl⟩ : ∃ z : S, φ z.1 = φ x.1)
      hc.symm] at hb
    have hrφ := (⟨x, rfl⟩ : ∃ z : S, φ z.1 = φ x.1).choose_spec
    generalize (⟨x, rfl⟩ : ∃ z : S, φ z.1 = φ x.1).choose = r at hb hrφ
    have hb' := decide_eq_decide.mp hb
    by_cases hxr : x = r
    · exact hxr.trans (hb'.mp hxr).symm
    have hyr : y ≠ r := fun h => hxr (hb'.mpr h)
    have hx1 : x.1 = -r.1 := by
      rcases F2 x.1 r.1 x.2 r.2 hrφ.symm with h | h
      · exact absurd (Subtype.ext h) hxr
      · exact h
    have hy1 : y.1 = -r.1 := by
      rcases F2 y.1 r.1 y.2 r.2 (hc.symm.trans hrφ.symm) with h | h
      · exact absurd (Subtype.ext h) hyr
      · exact h
    exact Subtype.ext (hx1.trans hy1.symm)
  have hcard : Nat.card ({c : Fin n → ZMod 2 // c ≠ 0} × Bool) = (2 ^ n - 1) * 2 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_eq_fintype_card,
      show Fintype.card {c : Fin n → ZMod 2 // c ≠ 0} = Fintype.card (Fin n → ZMod 2) - 1 from
        Set.card_ne_eq 0,
      Fintype.card_pi_const, ZMod.card]
  refine ⟨Finite.of_injective ψ hψ, ?_⟩
  have := Nat.card_le_card_of_injective ψ hψ
  rw [hcard] at this
  linarith
