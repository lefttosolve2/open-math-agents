import OMAStatements.S_oeis_a048669
import Mathlib

open OMA.S_oeis_a048669

/-- Any `n` consecutive integers contain one that is `≡ 1 (mod n)`, hence coprime to `n`. -/
theorem OMA.a048669_ex (n : ℕ) (hn : 1 ≤ n) : HasCoprimeInEveryInterval n n := by
  intro i
  have h0 : 0 ≤ (1 - i) % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : (1 - i) % (n : ℤ) < n := Int.emod_lt_of_pos _ (by omega)
  refine ⟨((1 - i) % (n : ℤ)).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg h0]
  have hc : IsCoprime (i + (1 - i) % (n : ℤ)) (n : ℤ) := by
    rw [Int.emod_def]
    exact ⟨1, (1 - i) / n, by ring⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp hc

theorem OMA.solution : type_of% @OMA.S_oeis_a048669.main := by
  classical
  have hex : ∀ n : {n : ℕ // 1 ≤ n}, ∃ L, HasCoprimeInEveryInterval n.1 L :=
    fun n => ⟨n.1, OMA.a048669_ex n.1 n.2⟩
  refine ⟨fun n => Nat.find (hex n),
    fun n => ⟨Nat.find_spec (hex n), fun m hm => Nat.find_min (hex n) hm⟩, ?_⟩
  intro g hg
  funext n
  obtain ⟨h1, h2⟩ := hg n
  apply le_antisymm
  · by_contra hc
    exact h2 _ (lt_of_not_ge hc) (Nat.find_spec (hex n))
  · exact Nat.find_min' (hex n) h1
