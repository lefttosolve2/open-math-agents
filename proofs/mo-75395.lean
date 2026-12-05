import OMAStatements.S_mo_75395
import Mathlib

namespace OMA75395

open Classical

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Submodule ℤ E}

-- coordinates mod 2
noncomputable def phi (b : Module.Basis (Fin n) ℤ L) (x : L) : Fin n → ZMod 2 :=
  fun i => ((b.repr x i : ℤ) : ZMod 2)

lemma exists_half_sub (b : Module.Basis (Fin n) ℤ L) (x y : L) (h : phi b x = phi b y) :
    ∃ u : L, x - y = u + u := by
  refine ⟨∑ i, ((b.repr (x - y) i) / 2) • b i, ?_⟩
  have h2 : ∀ i, (2 : ℤ) ∣ b.repr (x - y) i := by
    intro i
    have h3 := congrFun h i
    simp only [phi] at h3
    rw [map_sub, Finsupp.sub_apply]
    have h4 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h3.symm
    exact_mod_cast h4
  conv_lhs => rw [← b.sum_repr (x - y)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_smul]
  congr 1
  have h5 := h2 i
  omega

lemma norm_add_self (u : L) : ‖((u + u : L) : E)‖ = 2 * ‖(u : E)‖ := by
  rw [Submodule.coe_add, ← two_smul ℝ (u : E), norm_smul]
  simp

lemma phi_ne_zero (b : Module.Basis (Fin n) ℤ L) (x : L) (hx0 : x ≠ 0)
    (hmin : ∀ y : L, y ≠ 0 → ‖(x : E)‖ ≤ ‖(y : E)‖) : phi b x ≠ 0 := by
  intro h
  have h0 : phi b x = phi b 0 := by
    rw [h]; ext i; simp [phi]
  obtain ⟨u, hu⟩ := exists_half_sub b x 0 h0
  rw [sub_zero] at hu
  have hxpos : 0 < ‖(x : E)‖ := by
    rw [norm_pos_iff]
    intro h1
    exact hx0 (Subtype.ext h1)
  have hu0 : u ≠ 0 := by
    intro hu1
    rw [hu1, add_zero] at hu
    exact hx0 hu
  have h1 := hmin u hu0
  have h2 : ‖(x : E)‖ = 2 * ‖(u : E)‖ := by rw [hu]; exact norm_add_self u
  linarith

lemma eq_or_eq_neg (b : Module.Basis (Fin n) ℤ L) (x y : L) (hx0 : x ≠ 0)
    (hxmin : ∀ z : L, z ≠ 0 → ‖(x : E)‖ ≤ ‖(z : E)‖) (hy0 : y ≠ 0)
    (hymin : ∀ z : L, z ≠ 0 → ‖(y : E)‖ ≤ ‖(z : E)‖) (h : phi b x = phi b y) :
    y = x ∨ y = -x := by
  obtain ⟨u, hu⟩ := exists_half_sub b x y h
  have hv : x + y = (u + y) + (u + y) := by
    have h0 : x = u + u + y := by rw [← hu]; abel
    rw [h0]; abel
  by_cases hu0 : u = 0
  · left
    rw [hu0, add_zero] at hu
    exact (sub_eq_zero.1 hu).symm
  by_cases hv0 : u + y = 0
  · right
    rw [hv0, add_zero] at hv
    exact eq_neg_of_add_eq_zero_right hv
  exfalso
  have hxpos : 0 < ‖(x : E)‖ := by
    rw [norm_pos_iff]
    intro h1
    exact hx0 (Subtype.ext h1)
  have hxy : ‖(x : E)‖ = ‖(y : E)‖ := le_antisymm (hxmin y hy0) (hymin x hx0)
  have h1 := hxmin u hu0
  have h2 := hxmin (u + y) hv0
  have h3 : ‖(x : E) - (y : E)‖ = 2 * ‖(u : E)‖ := by
    rw [← Submodule.coe_sub, hu]; exact norm_add_self u
  have h4 : ‖(x : E) + (y : E)‖ = 2 * ‖((u + y : L) : E)‖ := by
    rw [← Submodule.coe_add, hv]; exact norm_add_self (u + y)
  have h5 := parallelogram_law_with_norm ℝ (x : E) (y : E)
  rw [h3, h4, ← hxy] at h5
  nlinarith [mul_self_le_mul_self hxpos.le h1, mul_self_le_mul_self hxpos.le h2,
    mul_pos hxpos hxpos]

lemma ne_neg_self (x : L) (hx0 : x ≠ 0) : x ≠ -x := by
  intro h
  have h1 : x + x = 0 := by
    rw [eq_neg_iff_add_eq_zero] at h; exact h
  have h2 := norm_add_self x
  rw [h1] at h2
  have h3 : ‖(x : E)‖ = 0 := by
    have h4 : ‖((0 : L) : E)‖ = 0 := by simp
    linarith
  exact hx0 (Subtype.ext (norm_eq_zero.1 h3))

abbrev Short (L : Submodule ℤ E) : Type _ :=
  {x : L // x ≠ 0 ∧ ∀ y : L, y ≠ 0 → ‖(x : E)‖ ≤ ‖(y : E)‖}

noncomputable def rep (b : Module.Basis (Fin n) ℤ L) (f : Fin n → ZMod 2) : L :=
  if h : ∃ z : Short L, phi b z.1 = f then (Classical.choose h).1 else 0

noncomputable def psi (b : Module.Basis (Fin n) ℤ L) (s : Short L) :
    {f : Fin n → ZMod 2 // f ≠ 0} × Bool :=
  (⟨phi b s.1, phi_ne_zero b s.1 s.2.1 s.2.2⟩, decide (s.1 = rep b (phi b s.1)))

lemma psi_injective (b : Module.Basis (Fin n) ℤ L) : Function.Injective (psi b) := by
  intro s s' h
  have h1 : phi b s.1 = phi b s'.1 := congrArg (fun p => p.1.1) h
  have h2 : decide (s.1 = rep b (phi b s.1)) = decide (s'.1 = rep b (phi b s'.1)) :=
    congrArg Prod.snd h
  rw [decide_eq_decide] at h2
  rcases eq_or_eq_neg b s.1 s'.1 s.2.1 s.2.2 s'.2.1 s'.2.2 h1 with h3 | h3
  · exact Subtype.ext h3.symm
  · exfalso
    have hex : ∃ z : Short L, phi b z.1 = phi b s.1 := ⟨s, rfl⟩
    have hrep : rep b (phi b s.1) = (Classical.choose hex).1 := dif_pos hex
    have hz := Classical.choose_spec hex
    rw [← h1, hrep, h3] at h2
    have hne := ne_neg_self s.1 s.2.1
    rcases eq_or_eq_neg b s.1 (Classical.choose hex).1 s.2.1 s.2.2
      (Classical.choose hex).2.1 (Classical.choose hex).2.2 hz.symm with h4 | h4
    · rw [h4] at h2
      exact hne (h2.1 rfl).symm
    · rw [h4] at h2
      exact hne (h2.2 rfl)

lemma card_T (n : ℕ) : Nat.card {f : Fin n → ZMod 2 // f ≠ 0} = 2 ^ n - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp [ZMod.card]

theorem main_aux (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (b : Module.Basis (Fin n) ℤ L) :
    Finite (Short L) ∧ Nat.card (Short L) ≤ 2 * (2 ^ n - 1) := by
  have hfin : Finite (Short L) := Finite.of_injective (psi b) (psi_injective b)
  refine ⟨hfin, ?_⟩
  have hcard := Nat.card_le_card_of_injective (psi b) (psi_injective b)
  have hb : Nat.card Bool = 2 := by simp
  rw [Nat.card_prod, card_T, hb, Nat.mul_comm] at hcard
  exact hcard

end OMA75395

theorem OMA.solution : type_of% @OMA.S_mo_75395.main := by
  intro n E _ _ L b
  exact OMA75395.main_aux n E L b
