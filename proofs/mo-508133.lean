import OMAStatements.S_mo_508133
import Mathlib

-- Problem: mo-508133
-- Upstream: https://mathoverflow.net/questions/508133
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux508133
open OMA.S_mo_508133 AddMonoidAlgebra

instance : NoZeroDivisors A := inferInstance

lemma single_mem (g : ℤ × ℕ) (c : ℂ) (d : ℤ) (h : wt g = d) : (single g c : A) ∈ gr d := by
  subst h; exact single_mem_gradeBy _ _ _

lemma mul_mem' {d e f : ℤ} {a b : A} (ha : a ∈ gr d) (hb : b ∈ gr e) (h : d + e = f) :
    a * b ∈ gr f := by
  subst h; exact SetLike.mul_mem_graded ha hb

lemma wt_apply (g : ℤ × ℕ) : wt g = 2 * g.1 + (g.2 : ℤ) := rfl

lemma single_ne (g : ℤ × ℕ) : (single g 1 : A) ≠ 0 := by
  intro h
  have := congrArg (fun x : A => x.coeff g) h
  simp at this

/-- Every element of `gr m` with `m = 2q + r` is `x^q y^r` times an element of `gr 0`. -/
lemma surj (q : ℤ) (r : ℕ) (hr : r ≤ 1) (b : A) (hb : b ∈ gr (2 * q + r)) :
    ∃ a ∈ gr 0, (single (q, r) 1 : A) * a = b := by
  refine ⟨∑ g ∈ b.coeff.support, single (g.1 - q, g.2 - r) (b.coeff g), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun g hg => single_mem _ _ _ ?_
    have := hb g hg
    rw [wt_apply] at this ⊢
    simp only
    omega
  · rw [Finset.mul_sum]
    conv_rhs => rw [← sum_coeff_single b]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    have := hb g hg
    rw [wt_apply] at this
    rw [single_mul_single, one_mul]
    congr 1
    ext
    · simp
    · simp only [Prod.snd_add]; omega

noncomputable def F : Multiplicative (ℤ × ℕ) →* ℂ where
  toFun g := 0 ^ (Multiplicative.toAdd g).2
  map_one' := by simp
  map_mul' a b := by simp [pow_add]

noncomputable def ev : A →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ (ℤ × ℕ) F

lemma ev_odd (m : ℤ) (hm : Odd m) (b : A) (hb : b ∈ gr m) : ev b = 0 := by
  unfold ev
  rw [lift_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  have := hb g hg
  rw [wt_apply] at this
  have h2 : g.2 ≠ 0 := by
    rintro h0
    obtain ⟨k, hk⟩ := hm
    omega
  simp [F, h2]

end OMA.Aux508133

open OMA.S_mo_508133 OMA.Aux508133 AddMonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_508133.main := by
  intro m
  constructor
  · obtain ⟨q, r, hr, hm⟩ : ∃ (q : ℤ) (r : ℕ), r ≤ 1 ∧ m = 2 * q + r := by
      rcases Int.even_or_odd' m with ⟨q, h | h⟩
      · exact ⟨q, 0, by omega, by simpa using h⟩
      · exact ⟨q, 1, by omega, by simpa using h⟩
    subst hm
    have hu : (single (q, r) 1 : A) ∈ gr (2 * q + r) := single_mem _ _ _ (by rw [wt_apply])
    refine ⟨fun a => single (q, r) 1 * a, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a ha
      exact mul_mem' hu ha (by simp)
    · intro a _ b _ hab
      exact mul_left_cancel₀ (single_ne _) hab
    · intro b hb
      obtain ⟨a, ha, hab⟩ := surj q r hr b hb
      exact ⟨a, ha, hab⟩
    · intro a _ b _
      exact mul_add _ _ _
    · intro s _ a _
      exact mul_left_comm _ _ _
  · constructor
    · rintro ⟨φ, h⟩
      by_contra hne
      have hodd : Odd m := Int.not_even_iff_odd.mp hne
      have h1 : (1 : A) ∈ gr 0 := SetLike.one_mem_graded _
      have hu : φ 1 ∈ gr m := by simpa using (h 0 1).mp h1
      have hv : φ (φ.symm 1) = φ.symm 1 * φ 1 := by
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      rw [LinearEquiv.apply_symm_apply] at hv
      have := congrArg ev hv
      rw [map_mul, ev_odd m hodd _ hu, mul_zero, map_one] at this
      exact one_ne_zero this
    · rintro ⟨q, hq⟩
      have hq : m = 2 * q := by omega
      subst hq
      have huv : (single (q, 0) 1 : A) * single (-q, 0) 1 = 1 := by
        rw [single_mul_single]; simp [one_def]; rfl
      have hvu : (single (-q, 0) 1 : A) * single (q, 0) 1 = 1 := by
        rw [single_mul_single]; simp [one_def]; rfl
      have hu : (single (q, 0) 1 : A) ∈ gr (2 * q) := single_mem _ _ _ (by simp [wt_apply])
      have hv : (single (-q, 0) 1 : A) ∈ gr (-(2 * q)) := single_mem _ _ _ (by simp [wt_apply])
      refine ⟨{ toFun := fun a => single (q, 0) 1 * a
                invFun := fun a => single (-q, 0) 1 * a
                map_add' := fun a b => mul_add _ _ _
                map_smul' := fun s a => by simp only [smul_eq_mul, RingHom.id_apply]; exact mul_left_comm _ _ _
                left_inv := fun a => by simp only; rw [← mul_assoc, hvu, one_mul]
                right_inv := fun a => by simp only; rw [← mul_assoc, huv, one_mul] }, ?_⟩
      intro e a
      constructor
      · intro ha
        exact mul_mem' hu ha (by ring)
      · intro ha
        have ha : (single (q, 0) 1 : A) * a ∈ gr (e + 2 * q) := ha
        have := mul_mem' hv ha (show -(2 * q) + (e + 2 * q) = e by ring)
        rwa [← mul_assoc, hvu, one_mul] at this
