import OMAStatements.S_mo_289962
import Mathlib

/-! Disproof: a half staircase over ℚ. C^{p,-p} = ℚ for p ≥ 0 and C^{p,-p+1} = ℚ for p ≥ 1,
all other terms zero; dh : C^{p,-p} → C^{p+1,-p} and dv : C^{p,-p} → C^{p,-p+1} (p ≥ 1) are
identities. Rows are exact, and columns are exact except at C^{0,0}. The class of 1 in C^{0,0}
is a vertical cocycle whose horizontal image is a vertical coboundary, but C^{-1,0} and
C^{0,-1} are zero, so it is not of the required form. -/

namespace MO289962

/-- The map `v ↦ (if H then ∑ v else 0)` between spaces of dimension at most one. -/
def T (H : Prop) [Decidable H] (m k : ℕ) : (Fin m → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun v := fun _ => if H then ∑ j, v j else 0
  map_add' v w := by
    funext i; split_ifs <;> simp [Finset.sum_add_distrib]
  map_smul' c v := by
    funext i; split_ifs <;> simp [Finset.mul_sum]

lemma T_apply (H : Prop) [Decidable H] (m k : ℕ) (v : Fin m → ℚ) (i : Fin k) :
    T H m k v i = if H then ∑ j, v j else 0 := rfl

lemma T_comp (H1 H2 : Prop) [Decidable H1] [Decidable H2] (a m b : ℕ) (h : ¬ (H1 ∧ H2))
    (x : Fin a → ℚ) : T H2 m b (T H1 a m x) = 0 := by
  funext i
  simp only [T_apply, Pi.zero_apply]
  by_cases h2 : H2
  · have h1 : ¬ H1 := fun h1 => h ⟨h1, h2⟩
    rw [if_pos h2]; simp only [if_neg h1, Finset.sum_const_zero]
  · rw [if_neg h2]

lemma exact_T (H1 H2 : Prop) [Decidable H1] [Decidable H2] (a m b : ℕ)
    (h : m = 0 ∨ (m = 1 ∧ H2 ∧ b = 1 ∧ ¬ H1) ∨ (m = 1 ∧ ¬ H2 ∧ H1 ∧ a = 1)) :
    Function.Exact (T H1 a m) (T H2 m b) := by
  intro y
  rcases h with h | ⟨hm, h2, hb, h1⟩ | ⟨hm, h2, h1, ha⟩
  · subst h
    have : y = 0 := Subsingleton.elim _ _
    subst this
    simp only [map_zero, true_iff]
    exact ⟨0, map_zero _⟩
  · subst hm hb
    constructor
    · intro hy
      have e := congrFun hy 0
      simp only [T_apply, if_pos h2, Fin.sum_univ_one, Pi.zero_apply] at e
      refine ⟨0, ?_⟩
      funext i
      rw [map_zero, Pi.zero_apply, Fin.fin_one_eq_zero i, e]
    · rintro ⟨v, rfl⟩
      funext i
      simp [T_apply, h1]
  · subst hm ha
    constructor
    · intro _
      refine ⟨fun _ => y 0, ?_⟩
      funext i
      simp [T_apply, h1, Fin.fin_one_eq_zero i]
    · intro _
      funext i
      simp [T_apply, h2]

def inD (p q : ℤ) : Prop := 0 ≤ p ∧ q = -p
def inD' (p q : ℤ) : Prop := 1 ≤ p ∧ q = -p + 1

instance (p q : ℤ) : Decidable (inD p q) := by unfold inD; infer_instance
instance (p q : ℤ) : Decidable (inD' p q) := by unfold inD'; infer_instance

def cnt (p q : ℤ) : ℕ := if inD p q ∨ inD' p q then 1 else 0

abbrev C (p q : ℤ) : Type := Fin (cnt p q) → ℚ

def dh (p q : ℤ) : C p q →ₗ[ℚ] C (p + 1) q := T (inD p q) _ _
def dv (p q : ℤ) : C p q →ₗ[ℚ] C p (q + 1) := T (1 ≤ p ∧ q = -p) _ _

lemma cnt_eq (p q : ℤ) : cnt p q = 0 ∨ (cnt p q = 1 ∧ (inD p q ∨ inD' p q)) := by
  unfold cnt; split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

theorem final : ¬ (∀ (A : Type) [Ring A] (C : ℤ → ℤ → Type)
      [∀ p q, AddCommGroup (C p q)] [∀ p q, Module A (C p q)]
      (dh : ∀ p q, C p q →ₗ[A] C (p + 1) q)
      (dv : ∀ p q, C p q →ₗ[A] C p (q + 1)),
      (∀ p q (x : C p q), dh (p + 1) q (dh p q x) = 0) →
      (∀ p q (x : C p q), dv p (q + 1) (dv p q x) = 0) →
      (∀ p q (x : C p q), dv (p + 1) q (dh p q x) = dh p (q + 1) (dv p q x)) →
      (∀ p q, Function.Exact (dh p q) (dh (p + 1) q)) →
      (∀ p q, q + 1 ≠ 0 → Function.Exact (dv p q) (dv p (q + 1))) →
      ∀ (p q : ℤ) (x : C (p + 1) (q + 1)),
        dv (p + 1) (q + 1) x = 0 →
        (∃ y : C (p + 1 + 1) q, dh (p + 1) (q + 1) x = dv (p + 1 + 1) q y) →
        ∃ (z : C p (q + 1)) (w : C (p + 1) q),
          dv p (q + 1) z = 0 ∧ x = dh p (q + 1) z + dv (p + 1) q w) := by
  intro H
  have h1 : ∀ p q (x : C p q), dh (p + 1) q (dh p q x) = 0 := by
    intro p q x
    exact T_comp _ _ _ _ _ (by unfold inD; omega) x
  have h2 : ∀ p q (x : C p q), dv p (q + 1) (dv p q x) = 0 := by
    intro p q x
    exact T_comp _ _ _ _ _ (by omega) x
  have h3 : ∀ p q (x : C p q), dv (p + 1) q (dh p q x) = dh p (q + 1) (dv p q x) := by
    intro p q x
    rw [show dv (p + 1) q (dh p q x) = 0 from T_comp _ _ _ _ _ (by unfold inD; omega) x,
      show dh p (q + 1) (dv p q x) = 0 from T_comp _ _ _ _ _ (by unfold inD; omega) x]
  have h4 : ∀ p q, Function.Exact (dh p q) (dh (p + 1) q) := by
    intro p q
    apply exact_T
    rcases cnt_eq (p + 1) q with h | ⟨h, h'⟩
    · exact Or.inl h
    · rcases h' with h' | h'
      · refine Or.inr (Or.inl ⟨h, h', ?_, ?_⟩)
        · unfold cnt; rw [if_pos]; right; simp only [inD, inD'] at h' ⊢; omega
        · simp only [inD] at h' ⊢; omega
      · refine Or.inr (Or.inr ⟨h, ?_, ?_, ?_⟩)
        · simp only [inD, inD'] at h' ⊢; omega
        · simp only [inD, inD'] at h' ⊢; omega
        · unfold cnt; rw [if_pos]; left; simp only [inD, inD'] at h' ⊢; omega
  have h5 : ∀ p q, q + 1 ≠ 0 → Function.Exact (dv p q) (dv p (q + 1)) := by
    intro p q hq
    apply exact_T
    rcases cnt_eq p (q + 1) with h | ⟨h, h'⟩
    · exact Or.inl h
    · rcases h' with h' | h'
      · refine Or.inr (Or.inl ⟨h, ?_, ?_, ?_⟩)
        · simp only [inD] at h' ⊢; omega
        · unfold cnt; rw [if_pos]; right; simp only [inD, inD'] at h' ⊢; omega
        · simp only [inD] at h' ⊢; omega
      · refine Or.inr (Or.inr ⟨h, ?_, ?_, ?_⟩)
        · simp only [inD'] at h' ⊢; omega
        · simp only [inD'] at h' ⊢; omega
        · unfold cnt; rw [if_pos]; left; simp only [inD, inD'] at h' ⊢; omega
  have c00 : cnt (-1 + 1) (-1 + 1) = 1 := by decide
  have c1 : cnt (-1 + 1 + 1) (-1) = 1 := by decide
  let x : C (-1 + 1) (-1 + 1) := fun _ => 1
  let y : C (-1 + 1 + 1) (-1) := fun _ => 1
  have hx : dv (-1 + 1) (-1 + 1) x = 0 := by
    funext i; simp only [dv, T_apply, Pi.zero_apply]; rw [if_neg (by decide)]
  have hy : dh (-1 + 1) (-1 + 1) x = dv (-1 + 1 + 1) (-1) y := by
    funext i
    simp only [dv, dh, T_apply]
    rw [if_pos (by decide), if_pos (by decide)]
    simp [x, y]
    decide
  obtain ⟨z, w, _, hzw⟩ := @H ℚ _ C _ _ dh dv h1 h2 h3 h4 h5 (-1) (-1) x hx ⟨y, hy⟩
  have e := congrFun hzw ⟨0, by rw [c00]; norm_num⟩
  simp only [Pi.add_apply, dh, dv, T_apply, x] at e
  rw [if_neg (by decide), if_neg (by decide)] at e
  norm_num at e

end MO289962

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289962.main) := MO289962.final
