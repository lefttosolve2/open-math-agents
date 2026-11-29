import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R10.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R10.H1.R2.H2
-- Credit: @LiJiaHua1024

/-!
# Strict Monotonicity of Prime-Divisibility Chains and Mod-4 Support Split

In any residual prime support `P` avoiding `{2, 3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661}`,
every `q ∈ P` is an odd prime (`q ≥ 3`). Along any chain `f : ℕ → ℕ` in `P` with
`f i ∣ f (i + 1) + 1` for all `i < n`:
- `f (i + 1)` is odd, so `2 ∣ f (i + 1) + 1`;
- `f i` is odd, so `Nat.Coprime 2 (f i)`, and therefore `2 * f i ∣ f (i + 1) + 1`;
- hence `2 * f i ≤ f (i + 1) + 1`, which with `3 ≤ f i` forces `f i < f (i + 1)`.

Thus `f` is strictly increasing—and hence injective—on `{0, 1, ..., n}` into `P`, yielding
`n + 1 ≤ P.card`. Since every odd prime satisfies `q % 4 = 1` or `q % 4 = 3`, bounding the
chain length `n` reduces to bounding the cardinalities of the two mod-4 subsets
`P.filter (fun q => q % 4 = 1)` and `P.filter (fun q => q % 4 = 3)`, completely eliminating
the chain `f`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H2_R1

/-- Bound the number of residual primes `q ∈ P` with `q ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∃ L₁ : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    (P.filter (fun q => q % 4 = 1)).card ≤ L₁

/-- Bound the number of residual primes `q ∈ P` with `q ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∃ L₂ : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    (P.filter (fun q => q % 4 = 3)).card ≤ L₂

/-- Along a divisibility chain of odd primes, each step strictly increases. -/
lemma step_lt {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : p ∣ q + 1) : p < q := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  have h2_dvd : 2 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hcop : Nat.Coprime 2 p := (Nat.coprime_two_left).mpr (Nat.odd_iff.mpr hp_odd)
  have hmul : 2 * p ∣ q + 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hdvd
  have hle : 2 * p ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos q) hmul
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  omega

/-- A step-wise strictly increasing sequence on `0..n` is strictly increasing on all pairs `i < j ≤ n`. -/
lemma strict_mono_prefix {n : ℕ} {f : ℕ → ℕ}
    (hstep : ∀ i < n, f i < f (i + 1)) :
    ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → f i < f j := by
  intro i j hij hjn
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hik | rfl
    · exact lt_trans (ih hik (by omega)) (hstep k (by omega))
    · exact hstep i (by omega)

/-- Any prime-divisibility chain `f 0, ..., f n` in a finite set `P` of odd primes has length
at most `P.card - 1` (in particular `n + 1 ≤ P.card`). -/
lemma chain_len_le_card {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    {n : ℕ} {f : ℕ → ℕ} (hf_mem : ∀ i ≤ n, f i ∈ P)
    (hf_dvd : ∀ i < n, f i ∣ f (i + 1) + 1) :
    n + 1 ≤ P.card := by
  have hstep : ∀ i < n, f i < f (i + 1) := by
    intro i hi
    have hfi := hP (f i) (hf_mem i (by omega))
    have hfi1 := hP (f (i + 1)) (hf_mem (i + 1) (by omega))
    exact step_lt hfi.1 hfi.2 hfi1.1 hfi1.2 (hf_dvd i hi)
  have hmono := strict_mono_prefix hstep
  have hinj : Set.InjOn f (Finset.range (n + 1) : Set ℕ) := by
    intro i hi j hj hEq
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd hEq (ne_of_lt (hmono hij hjn))
    · rfl
    · exact absurd hEq.symm (ne_of_lt (hmono hji hin))
  have hsub : (Finset.range (n + 1)).image f ⊆ P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact hf_mem i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  calc
    n + 1 = (Finset.range (n + 1)).card := (Finset.card_range (n + 1)).symm
    _ = ((Finset.range (n + 1)).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.card := Finset.card_le_card hsub

/-- Every finite set of odd primes is covered by its `1 (mod 4)` and `3 (mod 4)` subsets. -/
lemma card_le_mod4_split {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) :
    P.card ≤ (P.filter (fun q => q % 4 = 1)).card + (P.filter (fun q => q % 4 = 3)).card := by
  have hcov : P ⊆ P.filter (fun q => q % 4 = 1) ∪ P.filter (fun q => q % 4 = 3) := by
    intro q hq
    have hq_odd : q % 2 = 1 := (hP q hq).1.eq_two_or_odd.resolve_left (hP q hq).2
    have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h3⟩)
  exact (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2.H2 := by
  rintro ⟨L₁, h1⟩ ⟨L₂, h2⟩
  refine ⟨L₁ + L₂, ?_⟩
  intro a P ha hP hEq n f hf_mem hf_dvd
  have hodd : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := by
    intro q hq
    refine ⟨(hP q hq).1, ?_⟩
    intro hq2
    subst hq2
    exact (hP 2 hq).2 (Finset.mem_insert_self 2 _)
  have hlen : n + 1 ≤ P.card := chain_len_le_card hodd hf_mem hf_dvd
  have hsplit : P.card ≤ (P.filter (fun q => q % 4 = 1)).card +
      (P.filter (fun q => q % 4 = 3)).card := card_le_mod4_split hodd
  have hb1 := h1 a P ha hP hEq
  have hb2 := h2 a P ha hP hEq
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H2_R1
