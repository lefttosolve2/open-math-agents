import OMAStatements.S_mo_75395
import Mathlib

namespace OMA.P75395

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- the parity class of a lattice vector -/
noncomputable def par {L : Submodule ℤ E} (b : Module.Basis (Fin n) ℤ L) (x : L) : Fin n → ZMod 2 :=
  fun i => ((b.repr x i : ℤ) : ZMod 2)

theorem par_sub {L : Submodule ℤ E} (b : Module.Basis (Fin n) ℤ L) (x y : L) :
    par b (x - y) = par b x - par b y := by
  funext i; simp [par]

theorem par_add {L : Submodule ℤ E} (b : Module.Basis (Fin n) ℤ L) (x y : L) :
    par b (x + y) = par b x + par b y := by
  funext i; simp [par]

theorem even_of_par {L : Submodule ℤ E} (b : Module.Basis (Fin n) ℤ L) (v : L)
    (h : par b v = 0) : ∃ w : L, v = (2 : ℤ) • w := by
  have hd : ∀ i, (2 : ℤ) ∣ b.repr v i := by
    intro i
    have := congrFun h i
    simp only [par, Pi.zero_apply] at this
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
  refine ⟨∑ i, (b.repr v i / 2) • b i, ?_⟩
  rw [Finset.smul_sum]
  conv_lhs => rw [← b.sum_repr v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Int.mul_ediv_cancel' (hd i)]

theorem norm_two_smul {L : Submodule ℤ E} (w : L) : ‖(((2 : ℤ) • w : L) : E)‖ = 2 * ‖(w : E)‖ := by
  rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ, norm_smul]
  norm_num

end OMA.P75395

open OMA.P75395 in
theorem OMA.solution : type_of% @OMA.S_mo_75395.main := by
  intro n E _ _ L b
  classical
  set S := {x : L // x ≠ 0 ∧ ∀ y : L, y ≠ 0 → ‖(x : E)‖ ≤ ‖(y : E)‖} with hS
  -- shortest vectors are not even
  have hnot : ∀ x : S, par b x.1 ≠ 0 := by
    intro x h
    obtain ⟨w, hw⟩ := even_of_par b x.1 h
    have hw0 : w ≠ 0 := by rintro rfl; exact x.2.1 (by rw [hw, smul_zero])
    have h1 := x.2.2 w hw0
    have hx : (x.1 : E) ≠ 0 := by
      intro h0; exact x.2.1 (Subtype.ext (by simpa using h0))
    have hpos : 0 < ‖(x.1 : E)‖ := norm_pos_iff.mpr hx
    rw [hw, norm_two_smul] at h1 hpos
    linarith
  -- same parity implies equal up to sign
  have hpm : ∀ x y : S, par b x.1 = par b y.1 → y.1 = x.1 ∨ y.1 = -x.1 := by
    intro x y hxy
    by_contra hc
    push Not at hc
    have hxn : ‖(x.1 : E)‖ = ‖(y.1 : E)‖ :=
      le_antisymm (x.2.2 y.1 y.2.1) (y.2.2 x.1 x.2.1)
    obtain ⟨u, hu⟩ := even_of_par b (x.1 - y.1) (by rw [par_sub, hxy, sub_self])
    have hyx : par b (x.1 + y.1) = 0 := by
      rw [par_add, hxy]
      funext i
      simp only [Pi.add_apply, Pi.zero_apply]
      exact CharTwo.add_self_eq_zero _
    obtain ⟨w, hw⟩ := even_of_par b (x.1 + y.1) hyx
    have hu0 : u ≠ 0 := by
      rintro rfl; rw [smul_zero, sub_eq_zero] at hu; exact hc.1 hu.symm
    have hw0 : w ≠ 0 := by
      rintro rfl; rw [smul_zero, add_eq_zero_iff_eq_neg] at hw
      exact hc.2 (by rw [hw, neg_neg])
    have h1 := x.2.2 u hu0
    have h2 := x.2.2 w hw0
    have hx : (x.1 : E) ≠ 0 := by
      intro h0; exact x.2.1 (Subtype.ext (by simpa using h0))
    have hpos : 0 < ‖(x.1 : E)‖ := norm_pos_iff.mpr hx
    have hpar := parallelogram_law_with_norm ℝ (x.1 : E) (y.1 : E)
    have e1 : ‖(x.1 : E) + (y.1 : E)‖ = 2 * ‖(w : E)‖ := by
      rw [← norm_two_smul, ← hw, Submodule.coe_add]
    have e2 : ‖(x.1 : E) - (y.1 : E)‖ = 2 * ‖(u : E)‖ := by
      rw [← norm_two_smul, ← hu, Submodule.coe_sub]
    rw [e1, e2, ← hxn] at hpar
    nlinarith
  -- encode
  let rep : (Fin n → ZMod 2) → L := fun c =>
    if h : ∃ x : S, par b x.1 = c then (Classical.choose h).1 else 0
  have hrep : ∀ x : S, ∃ z : S, rep (par b x.1) = z.1 ∧ par b z.1 = par b x.1 := by
    intro x
    have h : ∃ z : S, par b z.1 = par b x.1 := ⟨x, rfl⟩
    exact ⟨Classical.choose h, by simp only [rep, dif_pos h], Classical.choose_spec h⟩
  let g : S → {c : Fin n → ZMod 2 // c ≠ 0} × Bool := fun x =>
    (⟨par b x.1, hnot x⟩, decide (x.1 = rep (par b x.1)))
  have hg : Function.Injective g := by
    intro x y hxy
    simp only [g, Prod.mk.injEq, Subtype.mk.injEq] at hxy
    obtain ⟨hp, hd⟩ := hxy
    apply Subtype.ext
    obtain ⟨z, hz, hzp⟩ := hrep x
    rw [← hp, decide_eq_decide] at hd
    by_cases hx : x.1 = rep (par b x.1)
    · have hy : y.1 = rep (par b x.1) := hd.mp hx
      rw [hx, hy]
    · have hy : y.1 ≠ rep (par b x.1) := fun hy => hx (hd.mpr hy)
      rw [hz] at hx hy
      have hx' := (hpm z x hzp).resolve_left hx
      have hy' := (hpm z y (hzp.trans hp)).resolve_left hy
      rw [hx', hy']
  have hfin : Finite S := Finite.of_injective g hg
  refine ⟨hfin, ?_⟩
  calc Nat.card S ≤ Nat.card ({c : Fin n → ZMod 2 // c ≠ 0} × Bool) :=
        Nat.card_le_card_of_injective g hg
    _ = 2 * (2 ^ n - 1) := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_bool]
        have := Set.card_ne_eq (0 : Fin n → ZMod 2)
        rw [show Fintype.card {c : Fin n → ZMod 2 // c ≠ 0} =
          Fintype.card {c : Fin n → ZMod 2 | c ≠ 0} from rfl, this]
        simp [mul_comm]
