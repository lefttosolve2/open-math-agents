import OMAStatements.S_oeis_a048669

/-!
Proof. For `n ≥ 1`, every interval of `n` consecutive integers starting at `i` contains
`x = i + r` with `r = (1 - i) mod n`, so `x = 1 - n*q` for some integer `q`; then `x` and `n`
are coprime. Hence the set of admissible lengths is nonempty and `g n` can be taken as its
least element (`Nat.find`). Uniqueness: if `g` satisfies the definition, `g n` is admissible
and no smaller length is admissible, so `g n` equals that least element.
-/

namespace OMA.S_oeis_a048669.Pf
open OMA.S_oeis_a048669

lemma adm (n : ℕ) (hn : 1 ≤ n) : HasCoprimeInEveryInterval n n := by
  intro i
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ (1 - i) % (n : ℤ) := Int.emod_nonneg _ hn'.ne'
  have h1 : (1 - i) % (n : ℤ) < n := Int.emod_lt_of_pos _ hn'
  refine ⟨((1 - i) % (n : ℤ)).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg h0]
  have hco : IsCoprime (i + (1 - i) % (n : ℤ)) (n : ℤ) := by
    refine ⟨1, (1 - i) / (n : ℤ), ?_⟩
    have := Int.emod_def (1 - i) (n : ℤ)
    linarith
  have hg := Int.isCoprime_iff_gcd_eq_one.mp hco
  rw [Int.gcd_eq_natAbs] at hg
  simpa using hg

end OMA.S_oeis_a048669.Pf

theorem OMA.solution : type_of% @OMA.S_oeis_a048669.main := by
  classical
  have hex : ∀ n : {n : ℕ // 1 ≤ n}, ∃ m, OMA.S_oeis_a048669.HasCoprimeInEveryInterval n.1 m :=
    fun n => ⟨n.1, OMA.S_oeis_a048669.Pf.adm n.1 n.2⟩
  refine ⟨fun n => Nat.find (hex n),
    fun n => ⟨Nat.find_spec (hex n), fun m hm => Nat.find_min (hex n) hm⟩, ?_⟩
  intro g hg
  funext n
  apply le_antisymm
  · by_contra h
    exact (hg n).2 _ (not_le.mp h) (Nat.find_spec (hex n))
  · exact Nat.find_min' (hex n) (hg n).1
