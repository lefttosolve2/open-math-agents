import OMAStatements.S_mo_124897
import Mathlib

namespace OMA.Sol
open OMA.S_mo_124897

theorem prod_zero {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) :
    ∀ n p q (a b : A), p + q = n + 1 → ((D : A →ₗ[ℂ] A)^p) a = 0 → ((D : A →ₗ[ℂ] A)^q) b = 0 →
      ((D : A →ₗ[ℂ] A)^n) (a*b) = 0 := by
  intro n
  induction n with
  | zero =>
    intro p q a b h ha hb
    have : p = 0 ∨ q = 0 := by omega
    rcases this with rfl | rfl
    · simp at ha; simp [ha]
    · simp at hb; simp [hb]
  | succ n ih =>
    intro p q a b h ha hb
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp at ha; simp [ha]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp at hb; simp [hb]
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have e : ((D : A →ₗ[ℂ] A)^(n+1)) (a*b) = ((D : A →ₗ[ℂ] A)^n) ((D : A →ₗ[ℂ] A) (a*b)) := by
      rw [pow_succ]; rfl
    have hl : (D : A →ₗ[ℂ] A) (a*b) = (D : A →ₗ[ℂ] A) a * b + a * (D : A →ₗ[ℂ] A) b := by
      show D (a*b) = D a * b + a * D b
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h1 := ih p' (q'+1) ((D : A →ₗ[ℂ] A) a) b (by omega) (by simpa [pow_succ] using ha) hb
    have h2 := ih (p'+1) q' a ((D : A →ₗ[ℂ] A) b) (by omega) ha (by simpa [pow_succ] using hb)
    rw [e, hl, map_add, h1, h2, add_zero]

theorem mono {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (n m : ℕ) (x : A)
    (h : ((D : A →ₗ[ℂ] A)^n) x = 0) : ((D : A →ₗ[ℂ] A)^(m+n)) x = 0 := by
  rw [pow_add]; show ((D : A →ₗ[ℂ] A)^m) (((D : A →ₗ[ℂ] A)^n) x) = 0
  rw [h, map_zero]

theorem filt_mem {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (i : ℕ) (x : A) :
    x ∈ filt D i ↔ ((D : A →ₗ[ℂ] A)^(i+1)) x = 0 := by
  simp [filt, LinearMap.mem_ker]

theorem filt_mono {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (i : ℕ) :
    filt D i ≤ filt D (i+1) := by
  intro x hx
  rw [filt_mem] at *
  have := mono D (i+1) 1 x hx
  rwa [add_comm] at this

abbrev P := MvPolynomial (Fin 2) ℂ
noncomputable abbrev DD : Derivation ℂ P P := MvPolynomial.pderiv (1 : Fin 2)

theorem nil : ∀ f : P, ∃ n : ℕ, ((DD : P →ₗ[ℂ] P)^n) f = 0 := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨1, by simp [DD]⟩
  | add p q hp hq =>
    obtain ⟨n, hn⟩ := hp
    obtain ⟨m, hm⟩ := hq
    refine ⟨m + n, ?_⟩
    rw [map_add, mono DD n m p hn, add_comm m n, mono DD m n q hm, add_zero]
  | mul_X p j hp =>
    obtain ⟨n, hn⟩ := hp
    have hX : ((DD : P →ₗ[ℂ] P)^2) (MvPolynomial.X j) = 0 := by
      rw [pow_two]
      show DD (DD (MvPolynomial.X j)) = 0
      by_cases hj : j = 1
      · subst hj; simp [DD]
      · have : j = 0 := by omega
        subst this; simp [DD, MvPolynomial.pderiv_X]
    exact ⟨n+1, prod_zero DD (n+1) n 2 p _ (by omega) hn hX⟩

theorem hx0 : DD (MvPolynomial.X 0 * MvPolynomial.X 1 : P) = MvPolynomial.X 0 := by
  simp [DD, MvPolynomial.pderiv_X]

noncomputable def Sf : ℕ → Submodule ℂ P
  | 0 => Submodule.span ℂ {1}
  | i + 1 => filt DD (i + 1)

theorem Sf_graded : IsGradedSubalgebra DD Sf := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i with
    | zero =>
      refine ⟨bot_le, ?_⟩
      show Submodule.span ℂ {(1:P)} ≤ _
      rw [Submodule.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx; subst hx
      rw [SetLike.mem_coe, filt_mem]
      show DD 1 = 0
      simp
    | succ i => exact ⟨filt_mono DD i, le_rfl⟩
  · exact Submodule.mem_span_singleton_self _
  · intro i j a b ha hb
    have key : ∀ i j (a b : P), a ∈ filt DD i → b ∈ filt DD j → a * b ∈ filt DD (i+j) := by
      intro i j a b ha hb
      rw [filt_mem] at *
      exact prod_zero DD (i+j+1) (i+1) (j+1) a b (by omega) ha hb
    cases i with
    | zero =>
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
      cases j with
      | zero =>
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hb
        exact Submodule.mem_span_singleton.mpr ⟨c * c', by rw [smul_mul_smul_comm, one_mul, mul_smul]⟩
      | succ j =>
        have : c • (1:P) * b = c • b := by simp
        rw [this, show 0 + (j+1) = j+1 by omega]
        exact Submodule.smul_mem _ _ hb
    | succ i =>
      cases j with
      | zero =>
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
        have : a * c • (1:P) = c • a := by simp [mul_comm]
        rw [this]
        exact Submodule.smul_mem _ _ ha
      | succ j =>
        exact key (i+1) (j+1) a b ha hb

theorem sol_false : ¬ (type_of% @OMA.S_mo_124897.main) := by
  intro h
  obtain ⟨B, hB, hg⟩ := h P DD (fun f => by obtain ⟨n, hn⟩ := nil f; exact ⟨n, by simpa [Module.End.pow_apply] using hn⟩) Sf Sf_graded
  have h1 : MvPolynomial.X 0 * MvPolynomial.X 1 ∈ grOf DD B 1 := by
    rw [hg 1]
    show _ ∈ filt DD 1
    rw [filt_mem]
    show DD (DD _) = 0
    rw [hx0]; simp [DD]
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp h1
  have hbB : b ∈ B := hb.1
  have hb1 : b ∈ filt DD 1 := hb.2
  have hc0 : DD c = 0 := by
    have := (filt_mem DD 0 c).mp (by simpa [filtPrev] using hc)
    simpa using this
  have hDb : DD b = MvPolynomial.X 0 := by
    have : DD (b + c) = MvPolynomial.X 0 := by rw [hbc, hx0]
    rwa [map_add, hc0, add_zero] at this
  have hmem : MvPolynomial.X 0 ∈ grOf DD B 0 := by
    refine Submodule.mem_sup_left ⟨?_, ?_⟩
    · rw [← hDb]; exact hB b hbB
    · rw [SetLike.mem_coe, filt_mem, ← hDb]
      have := (filt_mem DD 1 b).mp hb1
      simpa [pow_two] using this
  rw [hg 0] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have := congrArg (MvPolynomial.pderiv (0 : Fin 2)) hc
  simp [MvPolynomial.pderiv_X] at this

end OMA.Sol
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124897.main) := OMA.Sol.sol_false
