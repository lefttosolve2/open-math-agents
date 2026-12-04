import OMAStatements.S_mo_496509

namespace OMA.W_mo_496509
open OMA.S_mo_496509

def chi (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma chi_add : ∀ a b : ZMod 2, chi (a + b) = chi a * chi b := by decide
lemma chi_sq : ∀ a : ZMod 2, chi a * chi a = 1 := by decide
lemma chi_one : chi 1 = -1 := by decide
lemma term : ∀ a b : ZMod 2, (2 : ℤ) * (if a + b = 0 then 0 else 1) = 1 - chi b * chi a := by decide
lemma zmod2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

variable {V : Type} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}

omit [Fintype V] in
lemma w2 (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (x : V) :
    2 * weight l b x = m - ∑ i, chi (b i) * chi (l i x) := by
  unfold weight
  rw [Finset.mul_sum]
  simp only [term, Finset.sum_sub_distrib]
  simp

noncomputable instance : Fintype (V →ₗ[ZMod 2] ZMod 2) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun f => (f : V → ZMod 2)) DFunLike.coe_injective)

lemma fib (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (x : V) :
    ∑ i, chi (b i) * chi (l i x) = ∑ f, signedMultiplicity l b f * chi (f x) := by
  classical
  symm
  have : ∀ f, signedMultiplicity l b f * chi (f x)
      = ∑ i, if l i = f then chi (b i) * chi (l i x) else 0 := by
    intro f
    unfold signedMultiplicity
    rw [Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : l i = f
    · rw [if_pos h, if_pos h, h]; rfl
    · rw [if_neg h, if_neg h]
  simp only [this]
  rw [Finset.sum_comm]
  simp

lemma char_sum (h : V →ₗ[ZMod 2] ZMod 2) (hh : h ≠ 0) : ∑ x, chi (h x) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, h v ≠ 0 := by
    by_contra hc
    exact hh (LinearMap.ext fun v => by_contra fun hv => hc ⟨v, hv⟩)
  have hv1 := zmod2 _ hv
  have e : ∑ x, chi (h x) = ∑ x, chi (h (x + v)) :=
    (Equiv.sum_comp (Equiv.addRight v) (fun x => chi (h x))).symm
  have e2 : ∑ x, chi (h (x + v)) = - ∑ x, chi (h x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_add, chi_add, hv1, chi_one]; ring
  linarith

lemma key (s : (V →ₗ[ZMod 2] ZMod 2) → ℤ) (f : V →ₗ[ZMod 2] ZMod 2) :
    ∑ x, chi (f x) * ∑ g, s g * chi (g x) = s f * (Fintype.card V : ℤ) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single f]
  · have : ∀ x : V, chi (f x) * (s f * chi (f x)) = s f := by
      intro x
      rw [mul_comm, mul_assoc, chi_sq, mul_one]
    simp [this, mul_comm]
  · intro g _ hg
    have : ∀ x : V, chi (f x) * (s g * chi (g x)) = s g * chi ((f + g) x) := by
      intro x
      rw [LinearMap.add_apply, chi_add]; ring
    simp only [this]
    rw [← Finset.mul_sum, char_sum, mul_zero]
    intro h0
    apply hg
    have : g = -f := (neg_eq_of_add_eq_zero_right h0).symm ▸ rfl
    rw [this]
    ext x
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

end OMA.W_mo_496509

theorem OMA.solution : type_of% @OMA.S_mo_496509.main := by
  intro V _ _ _ m l₀ l₁ b₀ b₁
  open OMA.W_mo_496509 OMA.S_mo_496509 in
  constructor
  · intro hw f
    have hx : ∀ x, ∑ g, signedMultiplicity l₀ b₀ g * chi (g x)
        = ∑ g, signedMultiplicity l₁ b₁ g * chi (g x) := by
      intro x
      have h0 := w2 l₀ b₀ x
      have h1 := w2 l₁ b₁ x
      rw [fib] at h0 h1
      rw [hw x] at h0
      linarith
    have k0 := key (signedMultiplicity l₀ b₀) f
    have k1 := key (signedMultiplicity l₁ b₁) f
    simp only [hx] at k0
    have hc : (Fintype.card V : ℤ) ≠ 0 := by
      have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨0⟩
      exact_mod_cast this.ne'
    exact mul_right_cancel₀ hc (k0.symm.trans k1)
  · intro hs x
    have h0 := w2 l₀ b₀ x
    have h1 := w2 l₁ b₁ x
    rw [fib] at h0 h1
    simp only [hs] at h0
    linarith

