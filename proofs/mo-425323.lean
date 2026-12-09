import OMAStatements.S_mo_425323
import Mathlib

namespace OMA.MO425323

open MvPolynomial OMA.S_mo_425323

def Inv (f : Ambient) : Prop :=
  ∀ m ∈ f.support, m (Sum.inl false) + m (Sum.inl true) = m (Sum.inr false) + m (Sum.inr true)

theorem inv_of_mem {f : Ambient} (hf : f ∈ segreRing) : Inv f := by
  unfold segreRing at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    intro m hm
    have e : segreMonomial (i, j) =
        monomial (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) (1 : ℂ) := by
      simp [segreMonomial, X, monomial_mul]
    rw [e, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
    subst hm
    cases i <;> cases j <;> simp
  | algebraMap r =>
    intro m hm
    rw [MvPolynomial.algebraMap_eq, mem_support_iff, coeff_C] at hm
    split_ifs at hm with h
    · subst h; simp
    · exact absurd rfl hm
  | add x y _ _ hx hy =>
    intro m hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · exact hx m h
    · exact hy m h
  | mul x y _ _ hx hy =>
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul x y hm)
    have h1 := hx a ha
    have h2 := hy b hb
    simp only [Finsupp.add_apply]
    omega

theorem deg_ne_one {f : Ambient} (hf : Inv f) (hne : f ≠ 0) : f.totalDegree ≠ 1 := by
  intro h1
  have hs : f.support.Nonempty := support_nonempty.mpr hne
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support hs (fun s => s.sum fun _ e => e)
  have hm2 := hf m hm
  have hsum : (m.sum fun _ e => e) = m (Sum.inl false) + m (Sum.inl true) +
      (m (Sum.inr false) + m (Sum.inr true)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type, Fintype.sum_bool,
      Fintype.sum_bool]
    ring
  have : f.totalDegree = (m.sum fun _ e => e) := hmax
  omega

theorem unit_of_deg_zero {f : segreRing} (h0 : (f : Ambient).totalDegree = 0) (hne : (f : Ambient) ≠ 0) :
    IsUnit f := by
  obtain ⟨c, hc⟩ : ∃ c, (f : Ambient) = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp h0⟩
  have hc0 : c ≠ 0 := by
    intro hc'; apply hne; rw [hc, hc', C_0]
  have hmem : (C c⁻¹ : Ambient) ∈ segreRing := by
    rw [← MvPolynomial.algebraMap_eq]
    exact Subalgebra.algebraMap_mem _ _
  refine IsUnit.of_mul_eq_one (⟨C c⁻¹, hmem⟩ : segreRing) ?_
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
  rw [hc, ← C_mul, mul_inv_cancel₀ hc0, C_1]

theorem gen_mem (ij : Bool × Bool) : segreMonomial ij ∈ segreRing :=
  Algebra.subset_adjoin ⟨ij, rfl⟩

theorem deg_gen (ij : Bool × Bool) : (segreMonomial ij).totalDegree = 2 := by
  unfold segreMonomial
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _), totalDegree_X, totalDegree_X]

theorem irr_gen (ij : Bool × Bool) : Irreducible (⟨segreMonomial ij, gen_mem ij⟩ : segreRing) := by
  rw [irreducible_iff]
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hv' := congrArg Subtype.val hv
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at hv'
    have hv0 : (v : Ambient) ≠ 0 := by
      intro h; rw [h, mul_zero] at hv'; exact zero_ne_one hv'
    have := totalDegree_mul_of_isDomain (segreMonomial_ne ij) hv0
    rw [hv', totalDegree_one, deg_gen] at this
    omega
  · intro a b hab
    have hab' := congrArg Subtype.val hab
    simp only [Subalgebra.coe_mul] at hab'
    have ha0 : (a : Ambient) ≠ 0 := by
      intro h; rw [h, zero_mul] at hab'; exact segreMonomial_ne ij hab'
    have hb0 : (b : Ambient) ≠ 0 := by
      intro h; rw [h, mul_zero] at hab'; exact segreMonomial_ne ij hab'
    have hdeg := totalDegree_mul_of_isDomain ha0 hb0
    rw [← hab', deg_gen] at hdeg
    have h1 := deg_ne_one (inv_of_mem a.2) ha0
    have h2 := deg_ne_one (inv_of_mem b.2) hb0
    by_cases hz : (a : Ambient).totalDegree = 0
    · left; exact unit_of_deg_zero hz ha0
    · right; exact unit_of_deg_zero (by omega) hb0
where segreMonomial_ne (ij : Bool × Bool) : segreMonomial ij ≠ 0 :=
  mul_ne_zero (X_ne_zero _) (X_ne_zero _)

end OMA.MO425323

open MvPolynomial OMA.S_mo_425323 OMA.MO425323 in
theorem OMA.solution : type_of% @OMA.S_mo_425323.main := by
  intro hU
  let a : segreRing := ⟨segreMonomial (false, false), gen_mem _⟩
  let b : segreRing := ⟨segreMonomial (false, true), gen_mem _⟩
  let c : segreRing := ⟨segreMonomial (true, false), gen_mem _⟩
  let d : segreRing := ⟨segreMonomial (true, true), gen_mem _⟩
  have hp : Prime a := (irr_gen (false, false)).prime
  have hdvd : a ∣ b * c := ⟨d, by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, a, b, c, d, segreMonomial]
    ring⟩
  rcases hp.dvd_or_dvd hdvd with h | h
  · obtain ⟨k, hk⟩ := h
    have e := congrArg (fun z : segreRing => eval (Sum.elim (fun _ => (1 : ℂ))
      (fun j => if j then (1 : ℂ) else 0)) (z : Ambient)) hk
    simp [a, b, segreMonomial] at e
  · obtain ⟨k, hk⟩ := h
    have e := congrArg (fun z : segreRing => eval (Sum.elim (fun i => if i then (1 : ℂ) else 0)
      (fun _ => (1 : ℂ))) (z : Ambient)) hk
    simp [a, c, segreMonomial] at e
