import OMAStatements.S_mo_507128
import Mathlib

/-!
Construction (following the answer on the post): `R` is the subring of
`B = ({a : ℂ // a ≠ 1} → ℂ[ε])` of functions `a ↦ p(a) + m(a) ε` with `p ∈ ℂ[t²,t³]`
(linear coefficient zero) and `m` finitely supported; this is the idealization of the cusp ring
by a sum of residue fields. Nonunits are zero divisors since any nonconstant `p` with zero linear
coefficient has a root `≠ 1`. The ideal `I = (t² - 1, t³ - 1)` becomes an invertible
`R`-submodule of `B` with inverse `span {1, t²/(t-1)}`, hence an invertible module; it is
proper by evaluation at `t = 1`, and of infinite order since a power `I^n` principal would make
some element of `I` a nonzerodivisor, hence a unit.
-/

namespace OMA.MO507128

noncomputable section

open Polynomial

abbrev SS := {a : ℂ // a ≠ 1}

def BB := SS → DualNumber ℂ

instance : CommRing BB := inferInstanceAs (CommRing (SS → DualNumber ℂ))

lemma BB.ext {f g : BB} (h : ∀ a, f a = g a) : f = g := funext h

@[simp] lemma BB.mul_apply (f g : BB) (a : SS) : (f * g) a = f a * g a := rfl
@[simp] lemma BB.add_apply (f g : BB) (a : SS) : (f + g) a = f a + g a := rfl
@[simp] lemma BB.sub_apply (f g : BB) (a : SS) : (f - g) a = f a - g a := rfl
@[simp] lemma BB.neg_apply (f : BB) (a : SS) : (-f) a = - f a := rfl
@[simp] lemma BB.one_apply (a : SS) : (1 : BB) a = 1 := rfl
@[simp] lemma BB.zero_apply (a : SS) : (0 : BB) a = 0 := rfl

/-- The predicate defining the subring. -/
def good (f : BB) : Prop :=
  ∃ p : ℂ[X], p.coeff 1 = 0 ∧ (∀ a : SS, (f a).fst = p.eval a.1) ∧
    {a : SS | (f a).snd ≠ 0}.Finite

lemma snd_mul (x y : DualNumber ℂ) : (x * y).snd = x.fst * y.snd + y.fst * x.snd := by
  simp [TrivSqZeroExt.snd_mul, mul_comm]

def RR : Subring BB where
  carrier := {f | good f}
  mul_mem' := by
    rintro f g ⟨p, hp1, hp2, hp3⟩ ⟨q, hq1, hq2, hq3⟩
    refine ⟨p * q, ?_, ?_, ?_⟩
    · rw [coeff_mul]
      rw [Finset.Nat.antidiagonal_succ]
      simp [hp1, hq1]
    · intro a; simp [TrivSqZeroExt.fst_mul, hp2, hq2]
    · refine (hp3.union hq3).subset ?_
      intro a ha
      simp only [Set.mem_ofPred_eq, BB.mul_apply, snd_mul] at ha
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      apply ha; rw [h.1, h.2]; ring
  one_mem' := ⟨1, by rw [coeff_one]; simp, fun a => by change (1 : DualNumber ℂ).fst = _; simp,
    by convert Set.finite_empty; ext a; change (1 : DualNumber ℂ).snd ≠ 0 ↔ _; simp⟩
  add_mem' := by
    rintro f g ⟨p, hp1, hp2, hp3⟩ ⟨q, hq1, hq2, hq3⟩
    refine ⟨p + q, by simp [hp1, hq1], fun a => by simp [hp2, hq2], ?_⟩
    refine (hp3.union hq3).subset ?_
    intro a ha
    simp only [Set.mem_ofPred_eq, BB.add_apply, TrivSqZeroExt.snd_add] at ha
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    apply ha; rw [h.1, h.2]; ring
  zero_mem' := ⟨0, by simp, fun a => by change (0 : DualNumber ℂ).fst = _; simp,
    by convert Set.finite_empty; ext a; change (0 : DualNumber ℂ).snd ≠ 0 ↔ _; simp⟩
  neg_mem' := by
    rintro f ⟨p, hp1, hp2, hp3⟩
    refine ⟨-p, by simp [hp1], fun a => by simp [hp2], ?_⟩
    refine hp3.subset ?_
    intro a ha
    simpa using ha

/-- Root lemma: a polynomial with vanishing linear coefficient which is not a nonzero
constant has a root different from `1`. -/
lemma exists_root (p : ℂ[X]) (h1 : p.coeff 1 = 0) (h2 : ¬ ∃ c : ℂ, c ≠ 0 ∧ p = C c) :
    ∃ a : ℂ, a ≠ 1 ∧ p.eval a = 0 := by
  by_cases hp : p = 0
  · exact ⟨0, zero_ne_one, by simp [hp]⟩
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 1
  set k := rootMultiplicity 1 p
  have hq0 : q ≠ 0 := by
    rintro rfl; simp at hq; exact hp hq
  by_cases hdeg : q.degree = 0
  · obtain ⟨c, hc⟩ : ∃ c, q = C c := ⟨q.coeff 0, eq_C_of_degree_eq_zero hdeg⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hq0 hc
    exfalso
    rcases Nat.eq_zero_or_pos k with hk | hk
    · apply h2; refine ⟨c, hc0, ?_⟩; rw [hq, hk, hc]; simp
    · have hco : p.coeff 1 = c * ((-1 : ℂ) ^ (k - 1) * (k : ℂ)) := by
        rw [hq, hc, mul_comm, coeff_C_mul, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
        simp
      rw [h1] at hco
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      have hne : c * ((-1 : ℂ) ^ (k - 1) * (k : ℂ)) ≠ 0 := by
        apply mul_ne_zero hc0; apply mul_ne_zero (pow_ne_zero _ (by norm_num)) hk'
      exact hne hco.symm
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q hdeg
    refine ⟨a, ?_, ?_⟩
    · rintro rfl
      exact hdvd (dvd_iff_isRoot.mpr ha)
    · rw [hq, eval_mul, ha.eq_zero, mul_zero]

lemma eps_mem (a0 : SS) : good (fun b => if b = a0 then DualNumber.eps else 0 : BB) := by
  refine ⟨0, by simp, fun a => ?_, ?_⟩
  · by_cases h : a = a0 <;> simp [h]
  · refine (Set.finite_singleton a0).subset ?_
    intro a ha
    by_contra h
    simp only [Set.mem_singleton_iff] at h
    simp [h] at ha

lemma zero_div (r : RR) : IsUnit r ∨ ∃ s : RR, s ≠ 0 ∧ r * s = 0 := by
  obtain ⟨f, p, hp1, hp2, hp3⟩ := r
  by_cases hc : ∃ c : ℂ, c ≠ 0 ∧ p = C c
  · left
    obtain ⟨c, hc0, rfl⟩ := hc
    have hg : good (fun a => (f a)⁻¹ : BB) := by
      refine ⟨C c⁻¹, by simp, fun a => ?_, ?_⟩
      · simp [TrivSqZeroExt.fst_inv, hp2]
      · refine hp3.subset ?_
        intro a ha h
        apply ha
        simp [TrivSqZeroExt.snd_inv, h]
    refine IsUnit.of_mul_eq_one ⟨_, hg⟩ ?_
    apply Subtype.ext
    apply BB.ext
    intro a
    change f a * (f a)⁻¹ = 1
    apply TrivSqZeroExt.mul_inv_cancel
    rw [hp2]; simpa using hc0
  · right
    obtain ⟨a0, ha0, hroot⟩ := exists_root p hp1 hc
    refine ⟨⟨_, eps_mem ⟨a0, ha0⟩⟩, ?_, ?_⟩
    · intro h
      have := congrArg (fun x : RR => ((x : BB) ⟨a0, ha0⟩).snd) h
      simp at this
    · apply Subtype.ext
      apply BB.ext
      intro a
      change f a * (if a = ⟨a0, ha0⟩ then DualNumber.eps else 0) = 0
      by_cases h : a = ⟨a0, ha0⟩
      · subst h
        simp only [if_true]
        ext
        · simp
        · simp [hp2, hroot]
      · simp [h]


/-- Polynomial-valued constant elements. -/
def cst (q : ℂ[X]) (hq : q.coeff 1 = 0) : RR :=
  ⟨fun a => TrivSqZeroExt.inl (q.eval a.1), ⟨q, hq, fun a => by simp, by simp⟩⟩

@[simp] lemma cst_apply (q : ℂ[X]) (hq : q.coeff 1 = 0) (a : SS) :
    ((cst q hq : RR) : BB) a = TrivSqZeroExt.inl (q.eval a.1) := rfl

def g1 : RR := cst (X ^ 2 - 1) (by simp [coeff_X_pow, coeff_one])
def g2 : RR := cst (X ^ 3 - 1) (by simp [coeff_X_pow, coeff_one])
def h1 : RR := cst (X ^ 2 + X ^ 3) (by simp [coeff_X_pow])
def h2 : RR := cst (X ^ 2 + X ^ 3 + X ^ 4) (by simp [coeff_X_pow])
def half : RR := cst (C (1 / 2 : ℂ)) (by simp)

def w : BB := fun a => TrivSqZeroExt.inl (a.1 ^ 2 / (a.1 - 1))

def II : Ideal RR := Ideal.span {g1, g2}

lemma II_ne_top : II ≠ ⊤ := by
  intro h
  have h1m : (1 : RR) ∈ II := h ▸ Submodule.mem_top
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp h1m
  obtain ⟨px, -, hpx, -⟩ := x.2
  obtain ⟨py, -, hpy, -⟩ := y.2
  set Q : ℂ[X] := px * (X ^ 2 - 1) + py * (X ^ 3 - 1) - 1 with hQ
  have hroots : ∀ a : SS, Q.eval a.1 = 0 := by
    intro a
    have := congrArg (fun z : RR => ((z : BB) a).fst) hxy
    simp only [Subring.coe_add, Subring.coe_mul, BB.add_apply, BB.mul_apply,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul] at this
    change ((x : BB) a).fst * ((g1 : BB) a).fst + ((y : BB) a).fst * ((g2 : BB) a).fst
      = (1 : DualNumber ℂ).fst at this
    simp only [g1, g2, cst_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_one, hpx, hpy] at this
    simp only [hQ, eval_sub, eval_add, eval_mul, eval_one, eval_pow, eval_X]
    simp only [eval_sub, eval_pow, eval_X, eval_one] at this
    rw [this]; ring
  have hQ0 : Q = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.finite_singleton (1 : ℂ)).infinite_compl
    intro a ha
    exact hroots ⟨a, ha⟩
  have := congrArg (eval 1) hQ0
  simp [hQ] at this

lemma inj : Function.Injective (Algebra.linearMap RR BB) := Subtype.val_injective

def II' : Submodule RR BB := Submodule.map (Algebra.linearMap RR BB) II

def JJ : Submodule RR BB := Submodule.span RR {1, w}

lemma II'_eq : II' = Submodule.span RR {(g1 : BB), (g2 : BB)} := by
  rw [II', II, Ideal.span, Submodule.map_span, Set.image_pair]
  rfl

lemma g1w : (g1 : BB) * w = (h1 : BB) := by
  apply BB.ext; intro a
  have ha : a.1 - 1 ≠ 0 := sub_ne_zero.mpr a.2
  simp only [BB.mul_apply, g1, h1, w, cst_apply, ← TrivSqZeroExt.inl_mul]
  congr 1
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one]
  field_simp
  ring

lemma g2w : (g2 : BB) * w = (h2 : BB) := by
  apply BB.ext; intro a
  have ha : a.1 - 1 ≠ 0 := sub_ne_zero.mpr a.2
  simp only [BB.mul_apply, g2, h2, w, cst_apply, ← TrivSqZeroExt.inl_mul]
  congr 1
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one]
  field_simp
  ring

lemma one_eq : (1 : BB) = (half : BB) * ((h1 : BB) - (g2 : BB) - (g1 : BB)) := by
  apply BB.ext; intro a
  simp only [BB.mul_apply, BB.sub_apply, BB.one_apply, half, h1, g1, g2, cst_apply,
    ← TrivSqZeroExt.inl_sub, ← TrivSqZeroExt.inl_mul, ← TrivSqZeroExt.inl_one]
  congr 1
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_C]
  ring

lemma mul_eq_one : II' * JJ = 1 := by
  apply le_antisymm
  · rw [II'_eq, JJ, Submodule.span_mul_span, Submodule.span_le, Submodule.one_eq_range]
    rintro z ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨g1, by show _ = (g1 : BB) * 1; rw [mul_one]; rfl⟩
    · exact ⟨h1, by show _ = (g1 : BB) * w; rw [g1w]; rfl⟩
    · exact ⟨g2, by show _ = (g2 : BB) * 1; rw [mul_one]; rfl⟩
    · exact ⟨h2, by show _ = (g2 : BB) * w; rw [g2w]; rfl⟩
  · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    have m1 : (g1 : BB) * 1 ∈ II' * JJ :=
      Submodule.mul_mem_mul (II'_eq ▸ Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))
    have m2 : (g2 : BB) * 1 ∈ II' * JJ :=
      Submodule.mul_mem_mul (II'_eq ▸ Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))
    have m3 : (g1 : BB) * w ∈ II' * JJ :=
      Submodule.mul_mem_mul (II'_eq ▸ Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))
    rw [mul_one] at m1 m2
    rw [g1w] at m3
    have := Submodule.smul_mem _ half (Submodule.sub_mem _ (Submodule.sub_mem _ m3 m2) m1)
    rw [Algebra.smul_def] at this
    rw [one_eq]
    exact this

def uu : (Submodule RR BB)ˣ := ⟨II', JJ, mul_eq_one, by rw [mul_comm]; exact mul_eq_one⟩

def eqv : II ≃ₗ[RR] II' := Submodule.equivMapOfInjective _ inj II

instance inv : Module.Invertible RR II := by
  have : Module.Invertible RR (uu : Submodule RR BB) := inferInstance
  exact @Module.Invertible.congr RR (↥(uu : Submodule RR BB)) (↥II) _ _ _ _ _ this eqv.symm

lemma II'_le_one : II' ≤ 1 := by
  rw [Submodule.one_eq_range]; exact LinearMap.map_le_range

lemma pow_le (k : ℕ) : II' ^ (k + 1) ≤ II' := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc II' ^ (k + 1) * II' ≤ II' * 1 := mul_le_mul' ih II'_le_one
      _ = II' := mul_one _

lemma inf_order (n : ℕ) (hn : 0 < n) : CommRing.Pic.mk RR II ^ n ≠ 1 := by
  intro h
  have hmk : CommRing.Pic.mk RR II = Submodule.unitsToPic RR BB uu := by
    rw [Submodule.unitsToPic_apply]
    exact CommRing.Pic.mk_eq_mk_iff.mpr ⟨eqv⟩
  rw [hmk, ← map_pow] at h
  have hker : uu ^ n ∈ (Submodule.unitsToPic RR BB).ker := h
  rw [Submodule.ker_unitsToPic] at hker
  obtain ⟨x, hx⟩ := hker
  have hx' : Submodule.span RR {(x : BB)} = II' ^ n := by
    have := congrArg Units.val hx
    simp only [Units.coe_map, Units.val_pow_eq_pow_val] at this
    exact this
  have hxmem : (x : BB) ∈ II' := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact pow_le k (hx' ▸ Submodule.mem_span_singleton_self _)
  obtain ⟨r, hr, hrx⟩ := Submodule.mem_map.mp hxmem
  rcases zero_div r with hu | ⟨s, hs0, hrs⟩
  · exact II_ne_top (Ideal.eq_top_of_isUnit_mem _ hr hu)
  · apply hs0
    apply inj
    change (s : BB) = 0
    have h0 : (x : BB) * (s : BB) = 0 := by
      rw [← hrx]; change ((r * s : RR) : BB) = 0; rw [hrs]; rfl
    have : (s : BB) = ((x⁻¹ : BBˣ) : BB) * ((x : BB) * (s : BB)) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [this, h0, mul_zero]

end

end OMA.MO507128

theorem OMA.solution : type_of% @OMA.S_mo_507128.main :=
  ⟨OMA.MO507128.RR, inferInstance, OMA.MO507128.zero_div, OMA.MO507128.II,
    OMA.MO507128.II_ne_top, OMA.MO507128.inv, OMA.MO507128.inf_order⟩
