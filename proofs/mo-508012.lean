import OMAStatements.S_mo_508012
import Mathlib

open OMA.S_mo_508012
open scoped Classical

namespace OMA.P_mo_508012

section general

variable {k : Type*} [Field k] {n : ℕ}

theorem symp_add_left (x x' y : Fin n ⊕ Fin n → k) :
    symp k n (x + x') y = symp k n x y + symp k n x' y := by
  simp only [symp, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symp_sub_left (x x' y : Fin n ⊕ Fin n → k) :
    symp k n (x - x') y = symp k n x y - symp k n x' y := by
  simp only [symp, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symp_smul_left (c : k) (x y : Fin n ⊕ Fin n → k) :
    symp k n (c • x) y = c * symp k n x y := by
  simp only [symp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symp_add_right (x y y' : Fin n ⊕ Fin n → k) :
    symp k n x (y + y') = symp k n x y + symp k n x y' := by
  simp only [symp, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symp_sub_right (x y y' : Fin n ⊕ Fin n → k) :
    symp k n x (y - y') = symp k n x y - symp k n x y' := by
  simp only [symp, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symp_smul_right (c : k) (x y : Fin n ⊕ Fin n → k) :
    symp k n x (c • y) = c * symp k n x y := by
  simp only [symp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symp_swap (x y : Fin n ⊕ Fin n → k) : symp k n y x = - symp k n x y := by
  simp only [symp, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symp_self (x : Fin n ⊕ Fin n → k) : symp k n x x = 0 := by
  simp only [symp]
  exact Finset.sum_eq_zero fun j _ => by ring

/-- Nondegeneracy of the restricted form. -/
def Nondeg (W : Submodule k (Fin n ⊕ Fin n → k)) : Prop :=
  ∀ x ∈ W, (∀ y ∈ W, symp k n x y = 0) → x = 0

theorem nondeg_of (W : SympSub k n) : Nondeg W.1 := by
  obtain ⟨-, h⟩ := W.2
  exact h

theorem proj_eq {W : Submodule k (Fin n ⊕ Fin n → k)} (hW : Nondeg W)
    {x w : Fin n ⊕ Fin n → k} (hw : w ∈ W) (hxw : ∀ y ∈ W, symp k n (x - w) y = 0) :
    proj k n W x = w := by
  have h : ∃ w ∈ W, ∀ y ∈ W, symp k n (x - w) y = 0 := ⟨w, hw, hxw⟩
  simp only [proj]
  rw [dif_pos h]
  obtain ⟨hm, hs⟩ := Exists.choose_spec h
  have e : h.choose - w = 0 := by
    apply hW _ (W.sub_mem hm hw)
    intro y hy
    rw [show h.choose - w = (x - w) - (x - h.choose) by abel, symp_sub_left, hxw y hy, hs y hy,
      sub_zero]
  exact sub_eq_zero.mp e

theorem proj_exists {W : Submodule k (Fin n ⊕ Fin n → k)} (hW : Nondeg W)
    (x : Fin n ⊕ Fin n → k) : ∃ w ∈ W, ∀ y ∈ W, symp k n (x - w) y = 0 := by
  let T : W →ₗ[k] Module.Dual k W :=
    LinearMap.mk₂ k (fun (w y : W) => symp k n (w : Fin n ⊕ Fin n → k) (y : Fin n ⊕ Fin n → k))
      (fun a b c => by simp [symp_add_left]) (fun c a b => by simp [symp_smul_left])
      (fun a b c => by simp [symp_add_right]) (fun c a b => by simp [symp_smul_right])
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h0 : (w : Fin n ⊕ Fin n → k) = 0 := by
      apply hW _ w.2
      intro y hy
      have := LinearMap.congr_fun hw ⟨y, hy⟩
      simpa [T] using this
    exact Subtype.ext h0
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hinj
  let ℓ : Module.Dual k W :=
    { toFun := fun y => symp k n x (y : Fin n ⊕ Fin n → k)
      map_add' := fun a b => by simp [symp_add_right]
      map_smul' := fun c a => by simp [symp_smul_right] }
  obtain ⟨w, hw⟩ := hsurj ℓ
  refine ⟨w, w.2, fun y hy => ?_⟩
  have := LinearMap.congr_fun hw ⟨y, hy⟩
  simp only [T, ℓ, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [symp_sub_left, this, sub_self]

theorem proj_spec {W : Submodule k (Fin n ⊕ Fin n → k)} (hW : Nondeg W) (x : Fin n ⊕ Fin n → k) :
    proj k n W x ∈ W ∧ ∀ y ∈ W, symp k n (x - proj k n W x) y = 0 := by
  obtain ⟨w, hw, hs⟩ := proj_exists hW x
  rw [proj_eq hW hw hs]
  exact ⟨hw, hs⟩

theorem iForm_sup {W W' U : Submodule k (Fin n ⊕ Fin n → k)} (hW : Nondeg W) (hW' : Nondeg W')
    (hU : Nondeg U) (horth : ∀ x ∈ W, ∀ y ∈ W', symp k n x y = 0) (hsup : U = W ⊔ W') :
    iForm k n U = fun x y => iForm k n W x y + iForm k n W' x y := by
  have hp : ∀ x, proj k n U x = proj k n W x + proj k n W' x := by
    intro x
    obtain ⟨hwm, hws⟩ := proj_spec hW x
    obtain ⟨hwm', hws'⟩ := proj_spec hW' x
    apply proj_eq hU
    · rw [hsup]
      exact Submodule.add_mem_sup hwm hwm'
    · intro y hy
      rw [hsup] at hy
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hy
      have e1 : symp k n (proj k n W' x) y1 = 0 := by
        rw [symp_swap, horth y1 hy1 _ hwm', neg_zero]
      have e2 : symp k n (proj k n W x) y2 = 0 := horth _ hwm y2 hy2
      have a1 : symp k n (x - (proj k n W x + proj k n W' x)) y1 = 0 := by
        rw [show x - (proj k n W x + proj k n W' x) = (x - proj k n W x) - proj k n W' x by abel,
          symp_sub_left, hws y1 hy1, e1, sub_zero]
      have a2 : symp k n (x - (proj k n W x + proj k n W' x)) y2 = 0 := by
        rw [show x - (proj k n W x + proj k n W' x) = (x - proj k n W' x) - proj k n W x by abel,
          symp_sub_left, hws' y2 hy2, e2, sub_zero]
      rw [symp_add_right, a1, a2, add_zero]
  funext x y
  simp only [iForm, hp, symp_add_left, symp_add_right]
  rw [horth _ (proj_spec hW x).1 _ (proj_spec hW' y).1, symp_swap (proj k n W y) (proj k n W' x),
    horth _ (proj_spec hW y).1 _ (proj_spec hW' x).1]
  ring

/-- Part 1: `φ` is well defined on `S_g`. -/
theorem rel_le_ker : rel k n ≤ LinearMap.ker (phiFree k n) := by
  rw [rel, Submodule.span_le]
  rintro c ⟨W, W', U, horth, hU, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub, phiFree,
    Finsupp.linearCombination_single, one_smul]
  rw [iForm_sup (nondeg_of W) (nondeg_of W') (nondeg_of U) horth hU]
  funext x y
  simp

end general

section planes

variable {k : Type*} [Field k] {n : ℕ}

theorem plane_nondeg {a b : Fin n ⊕ Fin n → k} (hab : symp k n a b = 1) :
    Nondeg (Submodule.span k {a, b}) := by
  intro x hx h
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hx
  have hba : symp k n b a = -1 := by rw [symp_swap, hab]
  have ha := h a (Submodule.subset_span (by simp))
  have hb := h b (Submodule.subset_span (by simp))
  simp only [symp_add_left, symp_smul_left, symp_self, hab, hba] at ha hb
  have hs : s = 0 := by linear_combination hb
  have ht : t = 0 := by linear_combination -ha
  rw [hs, ht, zero_smul, zero_smul, add_zero]

theorem plane_symplectic {a b : Fin n ⊕ Fin n → k} (hab : symp k n a b = 1) :
    IsSymplecticSubspace k n (Submodule.span k {a, b}) := by
  refine ⟨?_, plane_nondeg hab⟩
  intro hbot
  have ha : a ∈ Submodule.span k {a, b} := Submodule.subset_span (by simp)
  rw [hbot, Submodule.mem_bot] at ha
  rw [ha] at hab
  have : symp k n 0 b = 0 := by
    rw [show (0 : Fin n ⊕ Fin n → k) = (0 : k) • (0 : Fin n ⊕ Fin n → k) by simp,
      symp_smul_left, zero_mul]
  rw [this] at hab
  exact zero_ne_one hab

theorem plane_proj {a b : Fin n ⊕ Fin n → k} (hab : symp k n a b = 1) (x : Fin n ⊕ Fin n → k) :
    proj k n (Submodule.span k {a, b}) x = symp k n x b • a - symp k n x a • b := by
  have hba : symp k n b a = -1 := by rw [symp_swap, hab]
  apply proj_eq (plane_nondeg hab)
  · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro y hy
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hy
    simp only [symp_add_right, symp_smul_right, symp_sub_left, symp_smul_left, symp_self, hab,
      hba]
    ring

theorem plane_iForm {a b : Fin n ⊕ Fin n → k} (hab : symp k n a b = 1)
    (x y : Fin n ⊕ Fin n → k) :
    iForm k n (Submodule.span k {a, b}) x y =
      symp k n x a * symp k n y b - symp k n x b * symp k n y a := by
  have hba : symp k n b a = -1 := by rw [symp_swap, hab]
  simp only [iForm, plane_proj hab, symp_sub_left, symp_sub_right, symp_smul_left,
    symp_smul_right, symp_self, hab, hba]
  ring

end planes

section arf

variable {n : ℕ}

/-- The quadratic refinement `q(x) = ∑ x(inl j) x(inr j)` of the form over `F_2`. -/
def qf (x : Fin n ⊕ Fin n → ZMod 2) : ZMod 2 := ∑ j, x (Sum.inl j) * x (Sum.inr j)

theorem two_eq_zero : (2 : ZMod 2) = 0 := by decide

theorem qf_add (x y : Fin n ⊕ Fin n → ZMod 2) :
    qf (x + y) = qf x + qf y + symp (ZMod 2) n x y := by
  simp only [qf, symp, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (x (Sum.inr j) * y (Sum.inl j)) * two_eq_zero

theorem sq_self (c : ZMod 2) : c * c = c := by
  fin_cases c <;> rfl

theorem qf_smul (c : ZMod 2) (x : Fin n ⊕ Fin n → ZMod 2) : qf (c • x) = c * qf x := by
  simp only [qf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (x (Sum.inl j) * x (Sum.inr j)) * sq_self c

/-- The sign character of `F_2`. -/
def chi (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> decide

theorem chi_zero : chi 0 = 1 := by decide

theorem chi_one : chi 1 = -1 := by decide

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left
    rfl
  · right
    rfl

/-- The character sum `σ(W) = ∑_{x ∈ W} (-1)^{q(x)}`. -/
noncomputable def sig (W : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)) : ℤ :=
  ∑ x : W, chi (qf (x : Fin n ⊕ Fin n → ZMod 2))

theorem inner_sum_zero {W : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)} (hW : Nondeg W)
    (z : W) (hz : z ≠ 0) :
    ∑ x : W, chi (symp (ZMod 2) n (x : Fin n ⊕ Fin n → ZMod 2) z) = 0 := by
  have hex : ∃ y ∈ W, symp (ZMod 2) n (z : Fin n ⊕ Fin n → ZMod 2) y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz (Subtype.ext (hW _ z.2 hcon))
  obtain ⟨y0, hy0, hzy⟩ := hex
  have hy0z : symp (ZMod 2) n y0 z = 1 := by
    rcases zmod2_cases (symp (ZMod 2) n y0 z) with h | h
    · exfalso
      apply hzy
      rw [symp_swap, h, neg_zero]
    · exact h
  have key : ∑ x : W, chi (symp (ZMod 2) n (x : Fin n ⊕ Fin n → ZMod 2) z) =
      -∑ x : W, chi (symp (ZMod 2) n (x : Fin n ⊕ Fin n → ZMod 2) z) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft (⟨y0, hy0⟩ : W))]
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_congr _ _ fun x => ?_
    simp only [Equiv.coe_addLeft, Submodule.coe_add, symp_add_left, hy0z, chi_add, chi_one]
    ring
  linarith

theorem sig_sq {W : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)} (hW : Nondeg W) :
    sig W * sig W = Fintype.card W := by
  unfold sig
  rw [Fintype.sum_mul_sum]
  have h1 : ∀ x : W, ∑ y : W, chi (qf (x : Fin n ⊕ Fin n → ZMod 2)) *
      chi (qf (y : Fin n ⊕ Fin n → ZMod 2)) =
      ∑ z : W, chi (qf (z : Fin n ⊕ Fin n → ZMod 2)) *
        chi (symp (ZMod 2) n (x : Fin n ⊕ Fin n → ZMod 2) z) := by
    intro x
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    refine Fintype.sum_congr _ _ fun z => ?_
    simp only [Equiv.coe_addLeft, Submodule.coe_add]
    rw [qf_add, ← chi_add, ← chi_add]
    congr 1
    linear_combination (qf (x : Fin n ⊕ Fin n → ZMod 2)) * two_eq_zero
  rw [Fintype.sum_congr _ _ h1, Finset.sum_comm]
  have h2 : ∀ z : W, ∑ x : W, chi (qf (z : Fin n ⊕ Fin n → ZMod 2)) *
      chi (symp (ZMod 2) n (x : Fin n ⊕ Fin n → ZMod 2) z) =
      if z = 0 then (Fintype.card W : ℤ) else 0 := by
    intro z
    rw [← Finset.mul_sum]
    split_ifs with hz
    · subst hz
      simp [symp, qf, chi_zero]
    · rw [inner_sum_zero hW z hz, mul_zero]
  rw [Fintype.sum_congr _ _ h2]
  simp

theorem sig_ne_zero {W : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)} (hW : Nondeg W) :
    sig W ≠ 0 := by
  intro h
  have := sig_sq hW
  rw [h, mul_zero] at this
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  omega

theorem mem_inf_zero {W W' : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)} (hW : Nondeg W)
    (horth : ∀ x ∈ W, ∀ y ∈ W', symp (ZMod 2) n x y = 0) {v : Fin n ⊕ Fin n → ZMod 2}
    (hv : v ∈ W) (hv' : v ∈ W') : v = 0 := by
  apply hW v hv
  intro y hy
  rw [symp_swap, horth y hy v hv', neg_zero]

theorem sig_sup {W W' : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)} (hW : Nondeg W)
    (horth : ∀ x ∈ W, ∀ y ∈ W', symp (ZMod 2) n x y = 0) :
    sig (W ⊔ W') = sig W * sig W' := by
  unfold sig
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_bijective
    (fun p : W × W' => (⟨(p.1 : Fin n ⊕ Fin n → ZMod 2) + p.2,
      Submodule.add_mem_sup p.1.2 p.2.2⟩ : ↥(W ⊔ W')))
  · constructor
    · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
      simp only [Subtype.mk.injEq] at hpq
      have h1 : (p1 : Fin n ⊕ Fin n → ZMod 2) - q1 = 0 := by
        apply mem_inf_zero hW horth (W.sub_mem p1.2 q1.2)
        rw [show (p1 : Fin n ⊕ Fin n → ZMod 2) - q1 = (q2 : Fin n ⊕ Fin n → ZMod 2) - p2 by
          linear_combination hpq]
        exact W'.sub_mem q2.2 p2.2
      have e1 : p1 = q1 := Subtype.ext (sub_eq_zero.mp h1)
      have e2 : p2 = q2 := by
        apply Subtype.ext
        have := hpq
        rw [e1] at this
        exact add_left_cancel this
      rw [e1, e2]
    · rintro ⟨u, hu⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hu
      exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
  · rintro ⟨p1, p2⟩
    simp only
    rw [qf_add, horth _ p1.2 _ p2.2, add_zero, chi_add]

/-- The Arf invariant, read off from the sign of `σ(W)`. -/
noncomputable def arf (W : Submodule (ZMod 2) (Fin n ⊕ Fin n → ZMod 2)) : ZMod 2 :=
  if sig W < 0 then 1 else 0

theorem arf_add {s1 s2 s3 : ℤ} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (h3 : s3 = s1 * s2) :
    (if s3 < 0 then (1 : ZMod 2) else 0) =
      (if s1 < 0 then (1 : ZMod 2) else 0) + (if s2 < 0 then (1 : ZMod 2) else 0) := by
  subst h3
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2
  · have : 0 < s1 * s2 := mul_pos_of_neg_of_neg h1 h2
    rw [if_neg (not_lt.mpr this.le), if_pos h1, if_pos h2]
    decide
  · have : s1 * s2 < 0 := mul_neg_of_neg_of_pos h1 h2
    rw [if_pos this, if_pos h1, if_neg (not_lt.mpr h2.le)]
    simp
  · have : s1 * s2 < 0 := mul_neg_of_pos_of_neg h1 h2
    rw [if_pos this, if_neg (not_lt.mpr h1.le), if_pos h2]
    simp
  · have : 0 < s1 * s2 := mul_pos h1 h2
    rw [if_neg (not_lt.mpr this.le), if_neg (not_lt.mpr h1.le), if_neg (not_lt.mpr h2.le)]
    simp

/-- The Arf functional on formal combinations. -/
noncomputable def arfL : (SympSub (ZMod 2) n →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (fun W : SympSub (ZMod 2) n => arf W.1)

theorem rel_le_ker_arf : rel (ZMod 2) n ≤ LinearMap.ker (arfL (n := n)) := by
  rw [rel, Submodule.span_le]
  rintro c ⟨W, W', U, horth, hU, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub, arfL,
    Finsupp.linearCombination_single, smul_eq_mul, one_mul]
  have hs : sig U.1 = sig W.1 * sig W'.1 := by
    rw [hU]
    exact sig_sup (nondeg_of W) horth
  have := arf_add (sig_ne_zero (nondeg_of W)) (sig_ne_zero (nondeg_of W')) hs
  simp only [arf]
  rw [this]
  ring

theorem plane_sig {a b : Fin n ⊕ Fin n → ZMod 2} (hab : symp (ZMod 2) n a b = 1) :
    sig (Submodule.span (ZMod 2) {a, b}) =
      ∑ p : ZMod 2 × ZMod 2, chi (p.1 * qf a + p.2 * qf b + p.1 * p.2) := by
  unfold sig
  symm
  apply Fintype.sum_bijective
    (fun p : ZMod 2 × ZMod 2 => (⟨p.1 • a + p.2 • b,
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩ :
        ↥(Submodule.span (ZMod 2) {a, b})))
  · have hba : symp (ZMod 2) n b a = -1 := by rw [symp_swap, hab]
    constructor
    · rintro ⟨s, t⟩ ⟨s', t'⟩ hst
      simp only [Subtype.mk.injEq] at hst
      have h1 := congrArg (fun v => symp (ZMod 2) n v a) hst
      have h2 := congrArg (fun v => symp (ZMod 2) n v b) hst
      simp only [symp_add_left, symp_smul_left, symp_self, hab, hba] at h1 h2
      have es : s = s' := by linear_combination h2
      have et : t = t' := by linear_combination -h1
      rw [es, et]
    · rintro ⟨u, hu⟩
      obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hu
      exact ⟨(s, t), rfl⟩
  · rintro ⟨s, t⟩
    simp only
    rw [qf_add, qf_smul, qf_smul, symp_smul_left, symp_smul_right, hab, mul_one]

theorem sum_zmod2_prod (F : ZMod 2 × ZMod 2 → ℤ) :
    ∑ p : ZMod 2 × ZMod 2, F p = F (0, 0) + F (0, 1) + F (1, 0) + F (1, 1) := by
  rw [Fintype.sum_prod_type]
  have h : ∀ G : ZMod 2 → ℤ, ∑ s : ZMod 2, G s = G 0 + G 1 := fun G => Fin.sum_univ_two G
  rw [h, h, h]
  ring

theorem plane_arf {a b : Fin n ⊕ Fin n → ZMod 2} (hab : symp (ZMod 2) n a b = 1)
    (hqa : qf a = 1) : arf (Submodule.span (ZMod 2) {a, b}) = qf b := by
  unfold arf
  rw [plane_sig hab, sum_zmod2_prod, hqa]
  rcases zmod2_cases (qf b) with h | h <;> rw [h] <;> decide

end arf

section kernel

variable {n : ℕ}

/-- The basis vector `e_j`. -/
noncomputable def ev (j : Fin n) : Fin n ⊕ Fin n → ZMod 2 := Pi.single (Sum.inl j) 1

/-- The basis vector `f_j`. -/
noncomputable def fv (j : Fin n) : Fin n ⊕ Fin n → ZMod 2 := Pi.single (Sum.inr j) 1

theorem ev_inl (j j' : Fin n) : ev j (Sum.inl j') = if j' = j then 1 else 0 := by
  simp [ev, Pi.single_apply]

theorem ev_inr (j j' : Fin n) : ev j (Sum.inr j') = 0 := by
  simp [ev]

theorem fv_inl (j j' : Fin n) : fv j (Sum.inl j') = 0 := by
  simp [fv]

theorem fv_inr (j j' : Fin n) : fv j (Sum.inr j') = if j' = j then 1 else 0 := by
  simp [fv, Pi.single_apply]

theorem symp_ev (x : Fin n ⊕ Fin n → ZMod 2) (j : Fin n) :
    symp (ZMod 2) n x (ev j) = - x (Sum.inr j) := by
  simp [symp, ev_inl, ev_inr]

theorem symp_fv (x : Fin n ⊕ Fin n → ZMod 2) (j : Fin n) :
    symp (ZMod 2) n x (fv j) = x (Sum.inl j) := by
  simp [symp, fv_inl, fv_inr]

theorem qf_ev (j : Fin n) : qf (ev j) = 0 := by
  simp [qf, ev_inr]

theorem qf_fv (j : Fin n) : qf (fv j) = 0 := by
  simp [qf, fv_inl]

/-- The plane spanned by `a` and `b`, as a generator of `S_g`. -/
def plane {a b : Fin n ⊕ Fin n → ZMod 2} (hab : symp (ZMod 2) n a b = 1) : SympSub (ZMod 2) n :=
  Subtype.mk (Submodule.span (ZMod 2) {a, b}) (plane_symplectic hab)

theorem plane_val {a b : Fin n ⊕ Fin n → ZMod 2} (hab : symp (ZMod 2) n a b = 1) :
    (plane hab).1 = Submodule.span (ZMod 2) {a, b} := rfl

theorem neg_one_eq : (-1 : ZMod 2) = 1 := by decide

theorem sa_e0 (i0 : Fin n) : symp (ZMod 2) n (ev i0 + fv i0) (ev i0) = 1 := by
  rw [symp_ev, Pi.add_apply, ev_inr, fv_inr, if_pos rfl, zero_add, neg_one_eq]

theorem sa_e1 (i0 i1 : Fin n) (h10 : i1 ≠ i0) : symp (ZMod 2) n (ev i0 + fv i0) (ev i1) = 0 := by
  rw [symp_ev, Pi.add_apply, ev_inr, fv_inr, if_neg h10, zero_add, neg_zero]

theorem sa_f1 (i0 i1 : Fin n) (h10 : i1 ≠ i0) : symp (ZMod 2) n (ev i0 + fv i0) (fv i1) = 0 := by
  rw [symp_fv, Pi.add_apply, ev_inl, fv_inl, if_neg h10, zero_add]

theorem sa_b0 (i0 : Fin n) : symp (ZMod 2) n (ev i0 + fv i0) (ev i0) = 1 := sa_e0 i0

theorem sa_b1 (i0 i1 : Fin n) (h10 : i1 ≠ i0) :
    symp (ZMod 2) n (ev i0 + fv i0) (ev i0 + ev i1) = 1 := by
  rw [symp_add_right, sa_e0, sa_e1 i0 i1 h10, add_zero]

theorem sa_b2 (i0 i1 : Fin n) (h10 : i1 ≠ i0) :
    symp (ZMod 2) n (ev i0 + fv i0) (ev i0 + fv i1) = 1 := by
  rw [symp_add_right, sa_e0, sa_f1 i0 i1 h10, add_zero]

theorem sa_b3 (i0 i1 : Fin n) (h10 : i1 ≠ i0) :
    symp (ZMod 2) n (ev i0 + fv i0) (ev i0 + ev i1 + fv i1) = 1 := by
  rw [symp_add_right, symp_add_right, sa_e0, sa_e1 i0 i1 h10, sa_f1 i0 i1 h10, add_zero, add_zero]

theorem qa_val (i0 : Fin n) : qf (ev i0 + fv i0) = 1 := by
  rw [qf_add, qf_ev, qf_fv, symp_fv, ev_inl, if_pos rfl, zero_add, zero_add]

theorem qb0_val (i0 : Fin n) : qf (ev i0) = 0 := qf_ev i0

theorem qb1_val (i0 i1 : Fin n) : qf (ev i0 + ev i1) = 0 := by
  rw [qf_add, qf_ev, qf_ev, symp_ev, ev_inr, neg_zero, add_zero, add_zero]

theorem qb2_val (i0 i1 : Fin n) (h10 : i1 ≠ i0) : qf (ev i0 + fv i1) = 0 := by
  rw [qf_add, qf_ev, qf_fv, symp_fv, ev_inl, if_neg h10, add_zero, add_zero]

theorem qb3_val (i0 i1 : Fin n) (h10 : i1 ≠ i0) : qf (ev i0 + ev i1 + fv i1) = 1 := by
  rw [qf_add, qb1_val, qf_fv, symp_fv, Pi.add_apply, ev_inl, ev_inl, if_neg h10, if_pos rfl,
    zero_add, zero_add, zero_add]

/-- The kernel element `[P_0] + [P_{e_2}] + [P_{f_2}] + [P_{e_2+f_2}]`. -/
noncomputable def cElt (i0 i1 : Fin n) (h10 : i1 ≠ i0) : SympSub (ZMod 2) n →₀ ZMod 2 :=
  Finsupp.single (plane (sa_b0 i0)) 1 + Finsupp.single (plane (sa_b1 i0 i1 h10)) 1 +
    Finsupp.single (plane (sa_b2 i0 i1 h10)) 1 + Finsupp.single (plane (sa_b3 i0 i1 h10)) 1

theorem phi_c (i0 i1 : Fin n) (h10 : i1 ≠ i0) : phiFree (ZMod 2) n (cElt i0 i1 h10) = 0 := by
  simp only [cElt, map_add, phiFree, Finsupp.linearCombination_single, one_smul]
  funext x y
  simp only [Pi.add_apply, Pi.zero_apply, plane]
  rw [plane_iForm (sa_b0 i0), plane_iForm (sa_b1 i0 i1 h10), plane_iForm (sa_b2 i0 i1 h10),
    plane_iForm (sa_b3 i0 i1 h10)]
  simp only [symp_add_right]
  linear_combination
    ((symp (ZMod 2) n x (ev i0) + symp (ZMod 2) n x (fv i0)) * (2 * symp (ZMod 2) n y (ev i0) +
      symp (ZMod 2) n y (ev i1) + symp (ZMod 2) n y (fv i1)) -
    (2 * symp (ZMod 2) n x (ev i0) + symp (ZMod 2) n x (ev i1) + symp (ZMod 2) n x (fv i1)) *
      (symp (ZMod 2) n y (ev i0) + symp (ZMod 2) n y (fv i0))) * two_eq_zero

theorem arf_c (i0 i1 : Fin n) (h10 : i1 ≠ i0) : arfL (cElt i0 i1 h10) = 1 := by
  simp only [cElt, map_add, arfL, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
  rw [plane_val, plane_val, plane_val, plane_val,plane_arf (sa_b0 i0) (qa_val i0), plane_arf (sa_b1 i0 i1 h10) (qa_val i0),
    plane_arf (sa_b2 i0 i1 h10) (qa_val i0), plane_arf (sa_b3 i0 i1 h10) (qa_val i0),
    qb0_val, qb1_val, qb2_val i0 i1 h10, qb3_val i0 i1 h10]
  decide

theorem kernel_element (hn : 2 ≤ n) :
    ∃ c : SympSub (ZMod 2) n →₀ ZMod 2,
      phiFree (ZMod 2) n c = 0 ∧ (Submodule.Quotient.mk c : S (ZMod 2) n) ≠ 0 := by
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    simp at h
  refine ⟨cElt _ _ h10, phi_c _ _ h10, ?_⟩
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have h' := rel_le_ker_arf h
  rw [LinearMap.mem_ker, arf_c] at h'
  exact one_ne_zero h'

end kernel

end OMA.P_mo_508012

theorem OMA.solution : type_of% @OMA.S_mo_508012.main := by
  intro n hn
  exact ⟨OMA.P_mo_508012.rel_le_ker, OMA.P_mo_508012.kernel_element hn⟩
