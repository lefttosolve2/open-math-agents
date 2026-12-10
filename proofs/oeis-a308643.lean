import OMAStatements.S_oeis_a308643
import Mathlib

-- Problem: oeis-a308643
-- Upstream: https://oeis.org/A308643
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux308643
open OMA.S_oeis_a308643

theorem gt_both (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) (hne : p ≠ q) :
    p < third p q ∧ q < third p q := by
  unfold third
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 3 := ⟨p - 3, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, q = c + 3 := ⟨q - 3, by omega⟩
  have e : (a + 3 - 1) * (c + 3 - 1) = (a + 2) * (c + 2) := by
    rw [show a + 3 - 1 = a + 2 by omega, show c + 3 - 1 = c + 2 by omega]
  rw [e]
  have h1 : (a + 2) * (c + 2) = a * c + 2 * a + 2 * c + 4 := by ring
  rw [h1]
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos c with hc | hc
  · subst ha; subst hc; omega
  · subst ha; omega
  · subst hc; omega
  · have : 1 ≤ a * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega

theorem sum_eq (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) : p + q + third p q = p * q := by
  unfold third
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 3 := ⟨p - 3, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, q = c + 3 := ⟨q - 3, by omega⟩
  rw [show a + 3 - 1 = a + 2 by omega, show c + 3 - 1 = c + 2 by omega]
  have h1 : (a + 2) * (c + 2) = a * c + 2 * a + 2 * c + 4 := by ring
  have h2 : (a + 3) * (c + 3) = a * c + 3 * a + 3 * c + 9 := by ring
  rw [h1, h2]; omega

theorem term (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q) (hne : p ≠ q)
    (hr : (third p q).Prime) : IsTerm (p * q * third p q) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hpo with ⟨k, hk⟩; omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    rcases hqo with ⟨k, hk⟩; omega
  obtain ⟨hrp, hrq⟩ := gt_both p q hp3 hq3 hne
  have hrne_p : p ≠ third p q := by omega
  have hrne_q : q ≠ third p q := by omega
  have hro : Odd (third p q) := by
    apply hr.odd_of_ne_two; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hpo.mul hqo).mul hro
  · rw [Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).mpr hrne_p)
      ((Nat.coprime_primes hq hr).mpr hrne_q), ⟨(Nat.coprime_primes hp hq).mpr hne,
      hp.squarefree, hq.squarefree⟩, hr.squarefree⟩
  · have := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
    omega
  · rw [mul_assoc]
    exact Nat.not_prime_mul hp.ne_one (by
      have := Nat.mul_le_mul hq.two_le hr.two_le; omega)
  · rw [Nat.primeFactors_mul (by positivity) hr.ne_zero, Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
      hp.primeFactors, hq.primeFactors, hr.primeFactors]
    have h1 : ({p} ∪ {q} ∪ {third p q} : Finset ℕ) = {p, q, third p q} := by
      ext x; simp
    rw [h1, Finset.sum_insert (by simp [hne, hrne_p]), Finset.sum_insert (by simp [hrne_q]),
      Finset.sum_singleton, ← add_assoc, sum_eq p q hp3 hq3]
    exact Dvd.intro _ rfl

theorem third_mono (p x y : ℕ) (h : x ≤ y) : third p x ≤ third p y := by
  unfold third
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h 1)) 1

end OMA.Aux308643

open OMA.S_oeis_a308643 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308643.main := by
  refine ⟨fun p q hp hq hpo hqo hne hr => OMA.Aux308643.term p q hp hq hpo hqo hne hr, ?_⟩
  intro hD p hp hpo
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hpo with ⟨k, hk⟩; omega
  have hS := hD 2 ![1, p - 1] ![0, -(p : ℤ)] (by
      intro i; fin_cases i <;> simp; omega) (by
      intro ℓ hℓ
      refine ⟨1, ?_⟩
      intro i
      have h1 : ¬ (ℓ : ℤ) ∣ 1 := by
        rw [Int.natCast_dvd_ofNat]; exact hℓ.not_dvd_one
      fin_cases i
      · simpa using h1
      · intro hd
        apply h1
        change (ℓ : ℤ) ∣ ((p - 1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) + -(p : ℤ) at hd
        have : ((p - 1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) + -(p : ℤ) = -1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [this] at hd
        exact (dvd_neg).mp hd)
  set S := {x : ℕ | ∀ i, ((((![1, p - 1] : Fin 2 → ℕ) i : ℤ) * (x : ℤ) +
      (![0, -(p : ℤ)] : Fin 2 → ℤ) i).toNat).Prime} with hSdef
  have key : ∀ x ∈ S, x.Prime ∧ (third p x).Prime := by
    intro x hx
    have h0 := hx 0
    have h1 := hx 1
    simp only [Fin.isValue, Matrix.cons_val_zero, Nat.cast_one, one_mul, add_zero,
      Int.toNat_natCast, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    refine ⟨h0, ?_⟩
    have hx2 := h0.two_le
    have : (((p - 1 : ℕ) : ℤ) * (x : ℤ) + -(p : ℤ)).toNat = third p x := by
      unfold third
      obtain ⟨a, rfl⟩ : ∃ a, p = a + 3 := ⟨p - 3, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c, x = c + 2 := ⟨x - 2, by omega⟩
      rw [show a + 3 - 1 = a + 2 by omega, show c + 2 - 1 = c + 1 by omega]
      have hle : 1 ≤ (a + 2) * (c + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have : ((a + 2 : ℕ) : ℤ) * ((c + 2 : ℕ) : ℤ) + -((a + 3 : ℕ) : ℤ)
          = (((a + 2) * (c + 1) - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [this, Int.toNat_natCast]
    rwa [this] at h1
  let f : ℕ → ℕ := fun x => p * x * third p x
  have hT : (S \ {2, p}).Infinite := hS.sdiff (Set.toFinite _)
  have hinj : Set.InjOn f (S \ {2, p}) := by
    have mono : ∀ x y, x < y → 0 < third p y → f x < f y := by
      intro x y hxy hty
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hxy (by omega))
        (OMA.Aux308643.third_mono p x y hxy.le) hty
    intro x hx y hy hxy
    have hxp := (key x hx.1).2.pos
    have hyp := (key y hy.1).2.pos
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (ne_of_lt (mono x y h hyp))
    · exact h
    · exact absurd hxy (ne_of_gt (mono y x h hxp))
  apply Set.Infinite.mono _ (hT.image hinj)
  rintro k ⟨x, ⟨hxS, hx2p⟩, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx2p
  obtain ⟨hxpr, hrpr⟩ := key x hxS
  have hxo : Odd x := hxpr.odd_of_ne_two hx2p.1
  exact ⟨x, hxpr, hxo, fun h => hx2p.2 h.symm, hrpr, rfl,
    OMA.Aux308643.term p x hp hxpr hpo hxo (fun h => hx2p.2 h.symm) hrpr⟩
