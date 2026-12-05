import OMAStatements.S_mo_149734
import Mathlib

open OMA.S_mo_149734

theorem OMA.aux_T_mul (n : ℤ) (g : LaurentPolynomial ℚ) (k : ℤ) :
    (LaurentPolynomial.T n * g).coeff k = g.coeff (k - n) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply]
  simp [neg_add_eq_sub]

theorem OMA.aux_mul_T (n : ℤ) (g : LaurentPolynomial ℚ) (k : ℤ) :
    (g * LaurentPolynomial.T n).coeff k = g.coeff (k - n) := by
  rw [mul_comm, OMA.aux_T_mul]

theorem OMA.aux_decomp (g : LaurentPolynomial ℚ) :
    ∃ b c : LaurentPolynomial ℚ, (∀ k, k < 0 → b.coeff k = 0) ∧
      (∀ k, 0 ≤ k → c.coeff k = 0) ∧ g = b + c := by
  refine ⟨AddMonoidAlgebra.ofCoeff (g.coeff.filter (fun k => 0 ≤ k)),
    AddMonoidAlgebra.ofCoeff (g.coeff.filter (fun k => ¬ 0 ≤ k)), ?_, ?_, ?_⟩
  · intro k hk
    simp [not_le.mpr hk]
  · intro k hk
    simp [hk]
  · ext k
    by_cases hk : 0 ≤ k <;> simp [Finsupp.filter_apply, hk]

theorem OMA.aux_decomp_sec {r : ℕ} (a : Sec r) :
    ∃ b c : Sec r, (∀ j k, k < 0 → (b j).coeff k = 0) ∧
      (∀ j k, 0 ≤ k → (c j).coeff k = 0) ∧ a = b + c := by
  choose b c hb hc habc using OMA.aux_decomp
  exact ⟨fun j => b (a j), fun j => c (a j), fun j k hk => hb _ k hk,
    fun j k hk => hc _ k hk, funext fun j => habc (a j)⟩

theorem OMA.aux_reg {r : ℕ} (d : Fin r → ℤ) (m : ℤ) (h : ∀ j, -1 ≤ d j + (m - 1)) :
    reg d m := by
  intro a
  obtain ⟨b, c, hb, hc, habc⟩ := OMA.aux_decomp_sec a
  refine ⟨b, c, ?_, ?_, habc⟩
  · intro j k hk
    simp at hk
    exact hb j k hk
  · intro j k hk
    simp at hk
    exact hc j k (by have := h j; omega)

theorem OMA.aux_not_reg : ¬ reg (![-2] : Fin 1 → ℤ) 1 := by
  intro h
  obtain ⟨b, c, hb, hc, habc⟩ := h ![LaurentPolynomial.T (-1)]
  have h1 := hb 0 (-1) (by simp)
  have h2 := hc 0 (-1) (by simp)
  have h3 := congrArg (fun x => (x 0).coeff (-1)) habc
  simp [h1, h2] at h3

theorem OMA.aux_i : ∃ i : Sec 1 →ₗ[L] Sec 2,
    ∀ a, i a = ![LaurentPolynomial.T 1 * a 0, - a 0] :=
  ⟨{ toFun := fun a => ![LaurentPolynomial.T 1 * a 0, - a 0]
     map_add' := by
       intro a b
       funext j
       fin_cases j
       · simp [mul_add]
       · simp [add_comm]
     map_smul' := by
       intro c a
       funext j
       fin_cases j
       · simp [mul_left_comm]
       · simp }, fun a => rfl⟩

theorem OMA.aux_p : ∃ p : Sec 2 →ₗ[L] Sec 1,
    ∀ b, p b = ![b 0 + LaurentPolynomial.T 1 * b 1] :=
  ⟨{ toFun := fun b => ![b 0 + LaurentPolynomial.T 1 * b 1]
     map_add' := by
       intro a b
       funext j
       fin_cases j
       simp [mul_add]
       ring
     map_smul' := by
       intro c a
       funext j
       fin_cases j
       simp [mul_add, mul_left_comm] }, fun a => rfl⟩

theorem OMA.aux_lsF1 (d0 t : ℤ) (a : Sec 1) :
    localSec ![d0] t false a ↔ ∀ k, k < 0 → (a 0).coeff k = 0 := by
  unfold localSec
  rw [Fin.forall_fin_one]
  simp

theorem OMA.aux_lsT1 (d0 t : ℤ) (a : Sec 1) :
    localSec ![d0] t true a ↔ ∀ k, d0 + t < k → (a 0).coeff k = 0 := by
  unfold localSec
  rw [Fin.forall_fin_one]
  simp

theorem OMA.aux_lsF2 (d0 d1 t : ℤ) (b : Sec 2) :
    localSec ![d0, d1] t false b ↔
      (∀ k, k < 0 → (b 0).coeff k = 0) ∧ (∀ k, k < 0 → (b 1).coeff k = 0) := by
  unfold localSec
  rw [Fin.forall_fin_two]
  simp

theorem OMA.aux_lsT2 (d0 d1 t : ℤ) (b : Sec 2) :
    localSec ![d0, d1] t true b ↔
      (∀ k, d0 + t < k → (b 0).coeff k = 0) ∧ (∀ k, d1 + t < k → (b 1).coeff k = 0) := by
  unfold localSec
  rw [Fin.forall_fin_two]
  simp

theorem OMA.aux_inj (i : Sec 1 →ₗ[L] Sec 2)
    (hi : ∀ a, i a = ![LaurentPolynomial.T 1 * a 0, - a 0]) : Function.Injective i := by
  intro a a' h
  rw [hi, hi] at h
  have h1 := congrFun h 1
  simp at h1
  funext j
  fin_cases j
  simpa using h1

theorem OMA.aux_pi (i : Sec 1 →ₗ[L] Sec 2) (p : Sec 2 →ₗ[L] Sec 1)
    (hi : ∀ a, i a = ![LaurentPolynomial.T 1 * a 0, - a 0])
    (hp : ∀ b, p b = ![b 0 + LaurentPolynomial.T 1 * b 1]) (a : Sec 1) : p (i a) = 0 := by
  rw [hp, hi]
  funext j
  fin_cases j
  simp

theorem OMA.aux_lift (i : Sec 1 →ₗ[L] Sec 2) (p : Sec 2 →ₗ[L] Sec 1)
    (hi : ∀ a, i a = ![LaurentPolynomial.T 1 * a 0, - a 0])
    (hp : ∀ b, p b = ![b 0 + LaurentPolynomial.T 1 * b 1]) (b : Sec 2) (h0 : p b = 0) :
    b 0 + LaurentPolynomial.T 1 * b 1 = 0 ∧ i ![- b 1] = b := by
  rw [hp] at h0
  have h1 : b 0 + LaurentPolynomial.T 1 * b 1 = 0 := by simpa using congrFun h0 0
  refine ⟨h1, ?_⟩
  rw [hi]
  funext j
  fin_cases j
  · simp
    linear_combination (-1 : L) * h1
  · simp

theorem OMA.aux_SES_false (i : Sec 1 →ₗ[L] Sec 2) (p : Sec 2 →ₗ[L] Sec 1)
    (hi : ∀ a, i a = ![LaurentPolynomial.T 1 * a 0, - a 0])
    (hp : ∀ b, p b = ![b 0 + LaurentPolynomial.T 1 * b 1]) (t : ℤ) :
    (∀ a, localSec ![-2] t false a → localSec ![-1, -1] t false (i a)) ∧
    (∀ b, localSec ![-1, -1] t false b → localSec ![0] t false (p b)) ∧ Function.Injective i ∧
    (∀ b, localSec ![-1, -1] t false b →
      (p b = 0 ↔ ∃ a, localSec ![-2] t false a ∧ i a = b)) ∧
    (∀ c, localSec ![0] t false c → ∃ b, localSec ![-1, -1] t false b ∧ p b = c) := by
  refine ⟨?_, ?_, OMA.aux_inj i hi, ?_, ?_⟩
  · intro a ha
    rw [OMA.aux_lsF1] at ha
    rw [OMA.aux_lsF2, hi]
    constructor
    · intro k hk
      simp [OMA.aux_T_mul, OMA.aux_mul_T]
      exact ha _ (by omega)
    · intro k hk
      simp
      exact ha k hk
  · intro b hb
    rw [OMA.aux_lsF2] at hb
    rw [OMA.aux_lsF1, hp]
    intro k hk
    simp [OMA.aux_T_mul, OMA.aux_mul_T]
    rw [hb.1 k hk, hb.2 (k - 1) (by omega)]
    simp
  · intro b hb
    rw [OMA.aux_lsF2] at hb
    constructor
    · intro h0
      obtain ⟨h1, h2⟩ := OMA.aux_lift i p hi hp b h0
      refine ⟨![- b 1], ?_, h2⟩
      rw [OMA.aux_lsF1]
      intro k hk
      simp
      exact hb.2 k hk
    · rintro ⟨a, -, rfl⟩
      exact OMA.aux_pi i p hi hp a
  · intro c hc
    rw [OMA.aux_lsF1] at hc
    refine ⟨![c 0, 0], ?_, ?_⟩
    · rw [OMA.aux_lsF2]
      constructor
      · intro k hk
        simp
        exact hc k hk
      · intro k hk
        simp
    · rw [hp]
      funext j
      fin_cases j
      simp

theorem OMA.aux_SES_true (i : Sec 1 →ₗ[L] Sec 2) (p : Sec 2 →ₗ[L] Sec 1)
    (hi : ∀ a, i a = ![LaurentPolynomial.T 1 * a 0, - a 0])
    (hp : ∀ b, p b = ![b 0 + LaurentPolynomial.T 1 * b 1]) (t : ℤ) :
    (∀ a, localSec ![-2] t true a → localSec ![-1, -1] t true (i a)) ∧
    (∀ b, localSec ![-1, -1] t true b → localSec ![0] t true (p b)) ∧ Function.Injective i ∧
    (∀ b, localSec ![-1, -1] t true b →
      (p b = 0 ↔ ∃ a, localSec ![-2] t true a ∧ i a = b)) ∧
    (∀ c, localSec ![0] t true c → ∃ b, localSec ![-1, -1] t true b ∧ p b = c) := by
  refine ⟨?_, ?_, OMA.aux_inj i hi, ?_, ?_⟩
  · intro a ha
    rw [OMA.aux_lsT1] at ha
    rw [OMA.aux_lsT2, hi]
    constructor
    · intro k hk
      simp [OMA.aux_T_mul, OMA.aux_mul_T]
      exact ha _ (by omega)
    · intro k hk
      simp
      exact ha k (by omega)
  · intro b hb
    rw [OMA.aux_lsT2] at hb
    rw [OMA.aux_lsT1, hp]
    intro k hk
    simp [OMA.aux_T_mul, OMA.aux_mul_T]
    rw [hb.1 k (by omega), hb.2 (k - 1) (by omega)]
    simp
  · intro b hb
    rw [OMA.aux_lsT2] at hb
    constructor
    · intro h0
      obtain ⟨h1, h2⟩ := OMA.aux_lift i p hi hp b h0
      refine ⟨![- b 1], ?_, h2⟩
      rw [OMA.aux_lsT1]
      intro k hk
      have h3 := congrArg (fun x => x.coeff (k + 1)) h1
      simp [OMA.aux_T_mul, OMA.aux_mul_T, hb.1 (k + 1) (by omega)] at h3
      simp
      exact h3
    · rintro ⟨a, -, rfl⟩
      exact OMA.aux_pi i p hi hp a
  · intro c hc
    rw [OMA.aux_lsT1] at hc
    refine ⟨![0, LaurentPolynomial.T (-1) * c 0], ?_, ?_⟩
    · rw [OMA.aux_lsT2]
      constructor
      · intro k hk
        simp
      · intro k hk
        simp [OMA.aux_T_mul, OMA.aux_mul_T]
        exact hc _ (by omega)
    · rw [hp]
      funext j
      fin_cases j
      simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149734.main) := by
  intro h
  obtain ⟨i, hi⟩ := OMA.aux_i
  obtain ⟨p, hp⟩ := OMA.aux_p
  have hSES : SES (![-2] : Fin 1 → ℤ) (![-1, -1] : Fin 2 → ℤ) (![0] : Fin 1 → ℤ) i p := by
    intro t v
    cases v
    · exact OMA.aux_SES_false i p hi hp t
    · exact OMA.aux_SES_true i p hi hp t
  have hregf : reg (![0] : Fin 1 → ℤ) (1 - 1) :=
    OMA.aux_reg _ _ (by intro j; fin_cases j; simp)
  have hrege : reg (![-1, -1] : Fin 2 → ℤ) 1 :=
    OMA.aux_reg _ _ (by intro j; fin_cases j <;> simp)
  exact OMA.aux_not_reg (h _ _ _ i p 1 hSES hregf hrege)
