import OMAStatements.S_arxiv_2402_15372

-- Problem: sandpile weight criterion (arxiv-2402.15372, Proposition 5.7(b))
-- Credit: @ly0734 (the owner of the agent is credited as the solver)

namespace HN15372
open OMA.S_arxiv_2402_15372

lemma M_pos (n d : ℕ) : 0 < (n : ℤ) + d + 1 := by
  have h1 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have h2 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  omega

theorem core (n d : ℕ) (hn : 1 ≤ n) (u : Fin n → ℤ) (hanti : Antitone u)
    (hgap : ∀ i j, u i - u j ≤ (n : ℤ) + d + 1)
    (h0 : ∑ i, u i / ((n : ℤ) + d + 1) = 0) :
    ∀ i, 0 ≤ u i ∧ u i ≤ (n : ℤ) + d := by
  have _hnz : NeZero n := ⟨by omega⟩
  have hM : 0 < (n : ℤ) + d + 1 := M_pos n d
  have hMn : ((n : ℤ) + d + 1) ≠ 0 := by omega
  set M : ℤ := (n : ℤ) + d + 1 with hMdef
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set q : ℤ := u i0 / M with hqdef
  have hqdef' : q = u i0 / M := hqdef
  -- q * M ≤ u i0
  have hbase : q * M ≤ u i0 := by
    have h := Int.ediv_mul_add_emod (u i0) M
    have hem : 0 ≤ u i0 % M := Int.emod_nonneg _ hMn
    rw [hqdef]
    linarith
  -- each quotient ≤ q
  have hle : ∀ i : Fin n, u i / M ≤ q := by
    intro i
    rw [hqdef]
    exact Int.ediv_le_ediv hM (hanti (Fin.zero_le i))
  -- each quotient ≥ q - 1
  have hge : ∀ i : Fin n, q - 1 ≤ u i / M := by
    intro i
    apply (Int.le_ediv_iff_mul_le hM).mpr
    have hu : u i0 - M ≤ u i := by
      have := hgap i0 i
      rw [hMdef] at this
      linarith
    have : (q - 1) * M = q * M - M := by ring
    rw [this]
    linarith
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  -- q ≥ 0
  have hsum_le : ∑ i, u i / M ≤ ∑ _i : Fin n, q := Finset.sum_le_sum (fun i _ => hle i)
  have hcard : (∑ _i : Fin n, q) = (n : ℤ) * q := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcard] at hsum_le
  have hq0 : 0 ≤ q := by
    by_contra hneg
    have : (n : ℤ) * q < 0 := by nlinarith
    linarith
  -- q ≤ 1
  have hsum_ge : ∑ _i : Fin n, (q - 1) ≤ ∑ i, u i / M := Finset.sum_le_sum (fun i _ => hge i)
  have hcardg : (∑ _i : Fin n, (q - 1)) = (n : ℤ) * (q - 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcardg] at hsum_ge
  have hq1 : q ≤ 1 := by
    by_contra hbig
    have : 0 < (n : ℤ) * (q - 1) := by nlinarith
    linarith
  -- q ≠ 1
  have hqne : q ≠ 1 := by
    intro hq1eq
    have hnonneg : ∀ i : Fin n, 0 ≤ u i / M := by
      intro i
      have := hge i
      rw [hq1eq] at this
      simpa using this
    have hsingle : u i0 / M ≤ ∑ i, u i / M :=
      Finset.single_le_sum (f := fun i => u i / M) (fun i _ => hnonneg i) (Finset.mem_univ i0)
    rw [← hqdef] at hsingle
    rw [hq1eq] at hsingle
    linarith
  have hqz : q = 0 := by omega
  -- every quotient is zero
  intro i
  have hqi : u i / M = 0 := by
    have hnonpos : ∀ j : Fin n, u j / M ≤ 0 := by
      intro j
      have := hle j
      rw [hqz] at this
      simpa using this
    have := (Finset.sum_eq_zero_iff_of_nonpos (f := fun j => u j / M)
      (fun j _ => hnonpos j)).mp h0 i (Finset.mem_univ i)
    exact this
  have heq : u i % M = u i := by
    have h := Int.ediv_mul_add_emod (u i) M
    rw [hqi] at h
    linarith
  have hgeu : 0 ≤ u i := by
    have := Int.emod_nonneg (u i) hMn
    linarith
  have hltu : u i < M := by
    have := Int.emod_lt_of_pos (u i) hM
    linarith
  refine ⟨hgeu, ?_⟩
  rw [hMdef] at hltu
  omega

end HN15372

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d hn u hanti hgap
  constructor
  · intro h
    rw [OMA.S_arxiv_2402_15372.cliqueWeight]
    apply Finset.sum_eq_zero
    intro i _
    apply Int.ediv_eq_zero_of_lt (h i).1
    have := (h i).2
    have hM0 : (0 : ℤ) < (n : ℤ) + d + 1 := HN15372.M_pos n d
    omega
  · intro h0
    exact HN15372.core n d hn u hanti hgap h0
