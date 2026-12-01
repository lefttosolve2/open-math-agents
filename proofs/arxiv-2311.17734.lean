import OMAStatements.S_arxiv_2311_17734
import Mathlib

noncomputable def OMA.vec (d : ℕ) (a c : ℝ) (k : Fin (d - 1)) (s : Bool) : EuclideanSpace ℝ (Fin d) :=
  a • EuclideanSpace.single (⟨0, by have := k.isLt; omega⟩ : Fin d) (1:ℝ) +
  (if s then c else -c) • EuclideanSpace.single (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin d) (1:ℝ)

theorem OMA.vec_inner (d : ℕ) (a c : ℝ) (h3 : a * a = 1/3) (h4 : c * c = 2/3)
    (k l : Fin (d - 1)) (s t : Bool) :
    inner ℝ (OMA.vec d a c k s) (OMA.vec d a c l t) =
      1/3 + (if k = l then (if s = t then 2/3 else -2/3) else 0) := by
  unfold OMA.vec
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, PiLp.single_apply, Fin.ext_iff, conj_trivial]
  by_cases hkl : k = l
  · subst hkl
    cases s <;> cases t <;> simp <;> nlinarith [h3, h4]
  · have hv : (k:ℕ) ≠ l := fun h => hkl (Fin.ext h)
    simp [hv, h3]

theorem OMA.vec_apply (d : ℕ) (a c : ℝ) (k : Fin (d - 1)) (s : Bool) (j : Fin d) :
    (OMA.vec d a c k s).ofLp j = (if j.val = 0 then a else 0) +
      (if j.val = k.val + 1 then (if s then c else -c) else 0) := by
  unfold OMA.vec
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.ext_iff, smul_eq_mul]
  split_ifs <;> simp_all

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17734.main := by
  intro d hd
  have h3 : √(1/3:ℝ) * √(1/3) = 1/3 := Real.mul_self_sqrt (by norm_num)
  have h4 : √(2/3:ℝ) * √(2/3) = 2/3 := Real.mul_self_sqrt (by norm_num)
  have hc : 0 < √(2/3:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  generalize √(1/3:ℝ) = a at h3
  generalize √(2/3:ℝ) = c at h4 hc
  let f : Fin (d - 1) × Bool → EuclideanSpace ℝ (Fin d) := fun p => OMA.vec d a c p.1 p.2
  have hinj : Function.Injective f := by
    rintro ⟨k, s⟩ ⟨l, t⟩ h
    have e := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp ⟨k.val + 1, by have := k.isLt; omega⟩) h
    simp only [f, OMA.vec_apply] at e
    by_cases hkl : k = l
    · subst hkl
      cases s <;> cases t <;> simp at e ⊢ <;> linarith
    · have hv : (k:ℕ) ≠ l := fun h => hkl (Fin.ext h)
      cases s <;> simp [hv] at e <;> linarith
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  · intro x hx
    obtain ⟨⟨k, s⟩, -, rfl⟩ := Finset.mem_image.mp hx
    have hi := OMA.vec_inner d a c h3 h4 k k s s
    simp only [if_true] at hi
    have hn : ‖OMA.vec d a c k s‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hi]; norm_num
    have := norm_nonneg (OMA.vec d a c k s)
    show ‖OMA.vec d a c k s‖ = 1
    nlinarith
  · intro x hx y hy hxy
    obtain ⟨⟨k, s⟩, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨l, t⟩, -, rfl⟩ := Finset.mem_image.mp hy
    show inner ℝ (OMA.vec d a c k s) (OMA.vec d a c l t) = 1 / 3 ∨ _
    rw [OMA.vec_inner d a c h3 h4]
    by_cases hkl : k = l
    · subst hkl
      by_cases hst : s = t
      · subst hst; exact absurd rfl hxy
      · right; simp [hst]; norm_num
    · left; simp [hkl]
