import OMAStatements.S_mo_336335
import Mathlib.Tactic

open OMA.S_mo_336335 Matrix
namespace D7Congruence336335

lemma root : ¬ (∀ n : ℕ, ∃ (C : ℝ) (P : ℕ), 0 ≤ C ∧
    ∀ (A : Matrix (Fin n) (Fin n) ℤ) (p N : Fin n → ℕ),
    A.det ≠ 0 → (∀ i, (p i).Prime ∧ P ≤ p i) → Function.Injective p →
    ∃ σ : Equiv.Perm (Fin n),
      (Nat.card (Points A p N) : ℝ) ≤ C * (A.det.natAbs : ℝ) *
        ∏ i, ((N i : ℝ) / (p (σ i) : ℝ) + 1)) := by
  intro h
  obtain ⟨C,P,hC,hbound⟩ := h 2
  obtain ⟨N,hN⟩ := exists_nat_gt (4*C)
  obtain ⟨p,hp,hprimep⟩ := Nat.exists_infinite_primes (max N P + 1)
  obtain ⟨q,hq,hprimeq⟩ := Nat.exists_infinite_primes (p+1)
  have hpq : p ≠ q := by omega
  have hcop := (Nat.coprime_primes hprimep hprimeq).mpr hpq
  let a : ℤ := Nat.gcdA p q
  let b : ℤ := Nat.gcdB p q
  have hBez : (p : ℤ)*a + (q : ℤ)*b = 1 := by
    have hh := Nat.gcd_eq_gcd_ab p q
    rw [hcop.gcd_eq_one] at hh
    exact hh.symm
  let A : Matrix (Fin 2) (Fin 2) ℤ := ![![b, (p:ℤ)-b], ![-a, (q:ℤ)+a]]
  let primes : Fin 2 → ℕ := ![p,q]
  let box : Fin 2 → ℕ := fun _ => N
  have hdet : A.det = 1 := by
    rw [Matrix.det_fin_two]
    change b*((q:ℤ)+a)-((p:ℤ)-b)*(-a) = 1
    nlinarith only [hBez]
  have hrow : ∀ i : Fin 2, ∑ j, A i j = (primes i : ℤ) := by
    intro i
    fin_cases i <;> norm_num [A, primes, Fin.sum_univ_two] <;> ring
  let embed : Fin (N+1) → Points A primes box := fun t =>
    ⟨fun _ => t, by
      intro i
      change (primes i : ℤ) ∣ ∑ j : Fin 2, A i j * (t.val : ℤ)
      rw [← Finset.sum_mul, hrow]
      exact dvd_mul_right _ _⟩
  have hi : Function.Injective embed := by
    intro x y hxy
    have hh := congrArg (fun z : Points A primes box => z.val 0) hxy
    exact hh
  haveI : Finite (Points A primes box) := by unfold Points; infer_instance
  have hcard : N+1 ≤ Nat.card (Points A primes box) := by
    simpa only [Nat.card_fin] using
      Nat.card_le_card_of_injective embed hi
  have hprimes : ∀ i, (primes i).Prime ∧ P ≤ primes i := by
    intro i
    fin_cases i
    · exact ⟨hprimep, by dsimp [primes]; omega⟩
    · exact ⟨hprimeq, by dsimp [primes]; omega⟩
  have hpinj : Function.Injective primes := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · change p = q at he; exact False.elim (hpq he)
    · change q = p at he; exact False.elim (hpq he.symm)
    · rfl
  obtain ⟨σ,hσ⟩ := hbound A primes box (by rw [hdet]; norm_num) hprimes hpinj
  have hlarge : ∀ i, N ≤ primes i := by
    intro i
    fin_cases i <;> dsimp [primes] <;> omega
  have hfactor : ∀ i : Fin 2, (N : ℝ)/(primes (σ i) : ℝ)+1 ≤ 2 := by
    intro i
    have hpos : (0 : ℝ) < primes (σ i) := by
      exact_mod_cast (hprimes (σ i)).1.pos
    have hn : (N : ℝ) ≤ primes (σ i) := by exact_mod_cast hlarge (σ i)
    have hh : (N : ℝ)/(primes (σ i) : ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using hn)
    linarith
  have hprod : (∏ i : Fin 2, ((N : ℝ)/(primes (σ i) : ℝ)+1)) ≤ 4 := by
    calc
      _ ≤ ∏ i : Fin 2, (2 : ℝ) := Finset.prod_le_prod (fun i hi => by positivity)
        (fun i hi => hfactor i)
      _ = 4 := by norm_num
  have hup : (Nat.card (Points A primes box) : ℝ) ≤ C*4 := by
    calc
      _ ≤ C * ∏ i : Fin 2, ((N : ℝ)/(primes (σ i) : ℝ)+1) := by
        simpa only [hdet, Int.natAbs_one, Nat.cast_one, mul_one, box] using hσ
      _ ≤ C*4 := mul_le_mul_of_nonneg_left hprod hC
  have hlo : (N : ℝ)+1 ≤ (Nat.card (Points A primes box) : ℝ) := by exact_mod_cast hcard
  linarith

end D7Congruence336335

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336335.main) := D7Congruence336335.root
