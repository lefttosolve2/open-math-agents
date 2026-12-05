import OMAStatements.S_mo_299998
import Mathlib

namespace OMA299998

variable {K : Type} [Field K] {n : ℕ}

/-- The normal form vector `[a₀ : … : a_{i-1} : 1 : 0 : … : 0]`. -/
def vec (x : Σ i : Fin n, (Fin i.val → K)) : Fin n → K :=
  fun j => if h : j.val < x.1.val then x.2 ⟨j.val, h⟩ else if j = x.1 then 1 else 0

lemma vec_self (x : Σ i : Fin n, (Fin i.val → K)) : vec x x.1 = 1 := by
  simp [vec]

lemma vec_gt (x : Σ i : Fin n, (Fin i.val → K)) (j : Fin n) (h : x.1 < j) : vec x j = 0 := by
  have h1 : ¬ (j.val < x.1.val) := by
    have : x.1.val < j.val := h
    omega
  have h2 : j ≠ x.1 := ne_of_gt h
  simp [vec, h1, h2]

lemma vec_lt (x : Σ i : Fin n, (Fin i.val → K)) (j : Fin n) (h : j.val < x.1.val) :
    vec x j = x.2 ⟨j.val, h⟩ := by
  simp [vec, h]

lemma vec_ne (x : Σ i : Fin n, (Fin i.val → K)) : vec x ≠ 0 := by
  intro h
  have := congrFun h x.1
  rw [vec_self] at this
  simp at this

lemma toProj_inj (x y : Σ i : Fin n, (Fin i.val → K))
    (h : Projectivization.mk K (vec x) (vec_ne x) = Projectivization.mk K (vec y) (vec_ne y)) :
    x = y := by
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exfalso
      have h1 := congrFun hc j
      have h2 := congrFun hc i
      rw [vec_gt ⟨i, a⟩ j h] at h1
      have h3 : vec (⟨j, b⟩ : Σ i : Fin n, (Fin i.val → K)) j = 1 := vec_self ⟨j, b⟩
      have h4 : vec (⟨i, a⟩ : Σ i : Fin n, (Fin i.val → K)) i = 1 := vec_self ⟨i, a⟩
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h3, mul_one] at h1
      rw [h4, h1, zero_mul] at h2
      exact zero_ne_one h2
    · exact h
    · exfalso
      have h2 := congrFun hc i
      have h4 : vec (⟨i, a⟩ : Σ i : Fin n, (Fin i.val → K)) i = 1 := vec_self ⟨i, a⟩
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      rw [vec_gt ⟨j, b⟩ i h, h4, mul_zero] at h2
      exact zero_ne_one h2
  subst hij
  have hc1 : c = 1 := by
    have h2 := congrFun hc i
    have h3 : vec (⟨i, b⟩ : Σ i : Fin n, (Fin i.val → K)) i = 1 := vec_self ⟨i, b⟩
    have h4 : vec (⟨i, a⟩ : Σ i : Fin n, (Fin i.val → K)) i = 1 := vec_self ⟨i, a⟩
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [h3, h4, mul_one] at h2
    exact h2
  subst hc1
  have hab : a = b := by
    funext k
    have h2 := congrFun hc ⟨k.val, k.2.trans i.2⟩
    rw [vec_lt ⟨i, a⟩ ⟨k.val, k.2.trans i.2⟩ k.2] at h2
    simp only [Pi.smul_apply, smul_eq_mul, one_mul] at h2
    rw [vec_lt ⟨i, b⟩ ⟨k.val, k.2.trans i.2⟩ k.2] at h2
    exact h2.symm
  rw [hab]

lemma toProj_surj (p : Projectivization K (Fin n → K)) :
    ∃ x : Σ i : Fin n, (Fin i.val → K), Projectivization.mk K (vec x) (vec_ne x) = p := by
  classical
  induction p using Projectivization.ind with
  | h v hv =>
    have hne : (Finset.univ.filter (fun j => v j ≠ 0)).Nonempty := by
      by_contra hcon
      apply hv
      funext j
      show v j = 0
      by_contra hj
      exact hcon ⟨j, by simp [hj]⟩
    obtain ⟨i, hi⟩ : ∃ i, i = (Finset.univ.filter (fun j => v j ≠ 0)).max' hne := ⟨_, rfl⟩
    have hvi : v i ≠ 0 := by
      have := Finset.max'_mem _ hne
      rw [← hi] at this
      simpa using this
    have hgt : ∀ j, i < j → v j = 0 := by
      intro j hj
      by_contra hj0
      have : j ≤ (Finset.univ.filter (fun j => v j ≠ 0)).max' hne :=
        Finset.le_max' _ j (by simp [hj0])
      rw [← hi] at this
      exact absurd hj (not_lt.mpr this)
    refine ⟨⟨i, fun k => (v i)⁻¹ * v ⟨k.val, k.2.trans i.2⟩⟩, ?_⟩
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(v i)⁻¹, ?_⟩
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases lt_trichotomy j i with h | h | h
    · rw [vec_lt _ j h]
    · subst h
      have := vec_self (⟨j, fun k => (v j)⁻¹ * v ⟨k.val, k.2.trans j.2⟩⟩ :
        Σ i : Fin n, (Fin i.val → K))
      rw [this]
      exact inv_mul_cancel₀ hvi
    · rw [vec_gt _ j h, hgt j h, mul_zero]

end OMA299998

open OMA299998 in
theorem OMA.solution : type_of% @OMA.S_mo_299998.main := by
  have part1 : ∀ (K : Type) [Field K] (n : ℕ),
      Nonempty ((Σ i : Fin n, (Fin i.val → K)) ≃ Projectivization K (Fin n → K)) := by
    intro K _ n
    exact ⟨Equiv.ofBijective (fun x => Projectivization.mk K (vec x) (vec_ne x))
      ⟨fun x y h => toProj_inj x y h, fun p => toProj_surj p⟩⟩
  refine ⟨part1, ?_, ?_⟩
  · intro K _ _ n
    obtain ⟨e⟩ := part1 K n
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  · intro n
    simp
