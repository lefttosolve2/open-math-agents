import OMAStatements.S_mo_260612
import Mathlib

-- Problem: mo-260612, is every generally regular monoid eventually regular
-- Upstream: formal-conjectures statements/mo-260612.lean:0 (declaration OMA.S_mo_260612.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- This file REFUTES the target (OMA.disproof). No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: a counterexample. Let T consist of the identity map of the natural
-- numbers and of all injective maps of the natural numbers into themselves whose image has an
-- infinite complement, with composition written in diagram order (a * b is a followed by b).
-- T is generally regular: for s other than the identity take n = 2 and let x be the inverse
-- of s on the image of s after s, and an injection of the rest into the complement of the
-- image of s that still misses infinitely many points; then x is in T and s (x (s (s p))) =
-- s (s p), which is s^2 = s^2 * x * s. T is not eventually regular: for the doubling map s,
-- s^n = s^n * x * s^n forces x (2^n p) = p for all p because s^n is injective, and no injective
-- map x (nor the identity) can do that, since the point 1 would need a value as well.
-- The MathOverflow question 260612 (2017) had no answer and no comment when read through the
-- Stack Exchange API on 2026-11-29. No search of the semigroup literature was made, so no
-- claim of priority is made for this counterexample.

namespace OMA.Mo260612

/-- The identity, or an injective map of the natural numbers whose image has an infinite
complement. -/
def Good (f : ℕ → ℕ) : Prop := f = id ∨ (Function.Injective f ∧ (Set.range f)ᶜ.Infinite)

theorem good_comp {f g : ℕ → ℕ} (hf : Good f) (hg : Good g) : Good (g ∘ f) := by
  rcases hg with rfl | ⟨hg1, hg2⟩
  · exact hf
  · rcases hf with rfl | ⟨hf1, _⟩
    · exact Or.inr ⟨hg1, hg2⟩
    · refine Or.inr ⟨hg1.comp hf1, hg2.mono ?_⟩
      rintro y hy ⟨x, hx⟩
      exact hy ⟨f x, hx⟩

/-- The carrier of the counterexample: the maps that are `Good`. -/
structure T where
  f : ℕ → ℕ
  good : Good f

theorem T.eq_of_f {a b : T} (h : a.f = b.f) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Composition in diagram order: `a * b` is `a` followed by `b`. -/
instance : Monoid T where
  mul a b := ⟨b.f ∘ a.f, good_comp a.good b.good⟩
  one := ⟨id, Or.inl rfl⟩
  mul_assoc _ _ _ := T.eq_of_f rfl
  one_mul _ := T.eq_of_f rfl
  mul_one _ := T.eq_of_f rfl

theorem mul_f (a b : T) : (a * b).f = b.f ∘ a.f := rfl

theorem one_f : (1 : T).f = id := rfl

theorem pow_f (a : T) : ∀ n : ℕ, (a ^ n).f = a.f^[n]
  | 0 => by rw [pow_zero]; rfl
  | n + 1 => by rw [pow_succ, mul_f, pow_f a n, Function.iterate_succ']

open Classical in
/-- The inverse of `f` on the image of `f ∘ f`, and `q ↦ e (2 * q)` elsewhere. -/
noncomputable def xf (f e : ℕ → ℕ) (q : ℕ) : ℕ :=
  if q ∈ Set.range (f ∘ f) then Function.invFun f q else e (2 * q)

theorem xf_in {f : ℕ → ℕ} (hf : Function.Injective f) (e : ℕ → ℕ) (p : ℕ) :
    xf f e (f (f p)) = f p := by
  unfold xf
  rw [if_pos ⟨p, rfl⟩]
  exact Function.leftInverse_invFun hf (f p)

theorem xf_out (f e : ℕ → ℕ) {q : ℕ} (hq : q ∉ Set.range (f ∘ f)) : xf f e q = e (2 * q) := by
  unfold xf
  rw [if_neg hq]

theorem xf_injective {f e : ℕ → ℕ} (hf : Function.Injective f) (he : Function.Injective e)
    (hr : ∀ k, e k ∉ Set.range f) : Function.Injective (xf f e) := by
  intro q1 q2 h
  by_cases h1 : q1 ∈ Set.range (f ∘ f)
  · obtain ⟨p1, rfl⟩ := h1
    by_cases h2 : q2 ∈ Set.range (f ∘ f)
    · obtain ⟨p2, rfl⟩ := h2
      simp only [Function.comp_apply] at h ⊢
      rw [xf_in hf, xf_in hf] at h
      rw [h]
    · exfalso
      simp only [Function.comp_apply] at h
      rw [xf_in hf, xf_out f e h2] at h
      exact hr (2 * q2) ⟨p1, h⟩
  · by_cases h2 : q2 ∈ Set.range (f ∘ f)
    · exfalso
      obtain ⟨p2, rfl⟩ := h2
      simp only [Function.comp_apply] at h
      rw [xf_out f e h1, xf_in hf] at h
      exact hr (2 * q1) ⟨p2, h.symm⟩
    · rw [xf_out f e h1, xf_out f e h2] at h
      have := he h
      omega

theorem xf_coimage {f e : ℕ → ℕ} (hf : Function.Injective f) (he : Function.Injective e)
    (hr : ∀ k, e k ∉ Set.range f) : (Set.range (xf f e))ᶜ.Infinite := by
  have hinj : Function.Injective (fun k : ℕ => e (2 * k + 1)) := by
    intro a b h
    have := he h
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro y ⟨k, rfl⟩ ⟨q, hq⟩
  by_cases h1 : q ∈ Set.range (f ∘ f)
  · obtain ⟨p, rfl⟩ := h1
    simp only [Function.comp_apply] at hq
    rw [xf_in hf] at hq
    exact hr (2 * k + 1) ⟨p, hq⟩
  · rw [xf_out f e h1] at hq
    have := he hq
    omega

/-- The monoid `T` is generally regular. -/
theorem gen_reg (s : T) : ∃ n : ℕ, 1 ≤ n ∧ ∃ x : T, s ^ n = s ^ n * x * s := by
  rcases s.good with hid | ⟨hinj, hinf⟩
  · refine ⟨1, le_refl 1, 1, T.eq_of_f ?_⟩
    rw [mul_f, mul_f, pow_f, one_f, hid]
    rfl
  · obtain ⟨e, he, hr⟩ : ∃ e : ℕ → ℕ, Function.Injective e ∧ ∀ k, e k ∉ Set.range s.f :=
      ⟨fun k => (hinf.natEmbedding _ k).1,
        fun a b h => (hinf.natEmbedding _).injective (Subtype.ext h),
        fun k => (hinf.natEmbedding _ k).2⟩
    refine ⟨2, by norm_num, ⟨xf s.f e, Or.inr ⟨xf_injective hinj he hr, xf_coimage hinj he hr⟩⟩,
      T.eq_of_f ?_⟩
    rw [mul_f, mul_f, pow_f]
    funext p
    simp only [Function.comp_apply, Function.iterate_succ, Function.iterate_zero, id_eq]
    rw [xf_in hinj]

theorem double_iterate : ∀ n p : ℕ, (fun q : ℕ => 2 * q)^[n] p = 2 ^ n * p
  | 0, p => by simp
  | n + 1, p => by
    rw [Function.iterate_succ_apply', double_iterate n p]
    ring

/-- The doubling map. -/
def s0 : T :=
  ⟨fun q => 2 * q, Or.inr ⟨fun a b h => by simpa using h, by
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simpa using h
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro y ⟨k, rfl⟩ ⟨q, hq⟩
    simp only at hq
    omega⟩⟩

/-- No power of the doubling map is regular in `T`. -/
theorem not_ev_reg (n : ℕ) (hn : 1 ≤ n) (x : T) (h : s0 ^ n = s0 ^ n * x * s0 ^ n) : False := by
  have hf : (s0 ^ n).f = fun p => 2 ^ n * p := by
    rw [pow_f]
    funext p
    exact double_iterate n p
  have h2 : ∀ p : ℕ, x.f (2 ^ n * p) = p := by
    intro p
    have h3 := congrFun (congrArg T.f h) p
    rw [mul_f, mul_f, hf] at h3
    simp only [Function.comp_apply] at h3
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) h3).symm
  have hpow : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  rcases x.good with hid | ⟨hinj, _⟩
  · have := h2 1
    rw [hid] at this
    simp only [id_eq, mul_one] at this
    omega
  · have h4 := h2 (x.f 1)
    have h5 := hinj h4
    have h6 : 2 ^ n ∣ 1 := Dvd.intro _ h5
    have := Nat.le_of_dvd (by norm_num) h6
    omega

end OMA.Mo260612

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260612.main) := by
  intro h
  obtain ⟨n, hn, x, hx⟩ := h OMA.Mo260612.T OMA.Mo260612.gen_reg OMA.Mo260612.s0
  exact OMA.Mo260612.not_ev_reg n hn x hx
