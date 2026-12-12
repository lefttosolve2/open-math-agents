import OMAStatements.S_oeis_a239428

/-!
The finite range is verified by computing the qualifying summands before counting
unordered representations. For larger odd sums the even summand identifies a
representation uniquely. For larger even sums both summands have the same parity,
so either a pair of each parity or two pairs of the same parity suffice.
-/

namespace OMA.R_oeis_a239428_R1

open OMA.S_oeis_a239428 (a intervalCount)

/-- Beyond the checked range, every odd number has two distinct even summands
whose odd complements also meet the prime-count condition. -/
def H1 : Prop :=
  ∀ m : ℕ, 64 ≤ m → ∃ u v : ℕ,
    0 < u ∧ u < v ∧ v ≤ m ∧
      (intervalCount (2 * u)).Prime ∧ (intervalCount (2 * (m - u) + 1)).Prime ∧
      (intervalCount (2 * v)).Prime ∧ (intervalCount (2 * (m - v) + 1)).Prime

/-- Beyond the checked range, each even number has two ordered-by-smaller-part
representations. Their two parity choices can coincide. -/
def H2 : Prop :=
  ∀ m : ℕ, 64 < m → ∃ u v ε δ : ℕ,
    ε ≤ 1 ∧ δ ≤ 1 ∧ 0 < 2 * u + ε ∧ 2 * u + ε < 2 * v + δ ∧ 2 * v + δ ≤ m ∧
      (intervalCount (2 * u + ε)).Prime ∧ (intervalCount (2 * (m - u - ε) + ε)).Prime ∧
      (intervalCount (2 * v + δ)).Prime ∧ (intervalCount (2 * (m - v - δ) + δ)).Prime

section

private theorem two_representations {n k l : ℕ}
    (hk₀ : 1 ≤ k) (hkn : k ≤ n / 2) (hl₀ : 1 ≤ l) (hln : l ≤ n / 2) (hne : k ≠ l)
    (hk : (intervalCount k).Prime) (hk' : (intervalCount (n - k)).Prime)
    (hl : (intervalCount l).Prime) (hl' : (intervalCount (n - l)).Prime) : 1 < a n := by
  unfold a
  exact Finset.one_lt_card_iff.mpr ⟨k, l,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₀, hkn⟩, hk, hk'⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl₀, hln⟩, hl, hl'⟩, hne⟩

private theorem odd_tail (h : H1) {m : ℕ} (hm : 64 ≤ m) : 1 < a (2 * m + 1) := by
  obtain ⟨u, v, hu, huv, hv, hpu, hqu, hpv, hqv⟩ := h m hm
  let n := 2 * m + 1
  let k := min (2 * u) (n - 2 * u)
  let l := min (2 * v) (n - 2 * v)
  have normalize (w : ℕ) (hw₀ : 0 < w) (hw : w ≤ m) (hp : (intervalCount (2 * w)).Prime)
      (hq : (intervalCount (2 * (m - w) + 1)).Prime) :
      let j := min (2 * w) (n - 2 * w)
      1 ≤ j ∧ j ≤ n / 2 ∧ (intervalCount j).Prime ∧ (intervalCount (n - j)).Prime := by
    change 1 ≤ min (2 * w) (n - 2 * w) ∧ min (2 * w) (n - 2 * w) ≤ n / 2 ∧ _
    have hsub : n - 2 * w = 2 * (m - w) + 1 := by dsimp [n]; omega
    rcases le_total (2 * w) (n - 2 * w) with hle | hle
    · rw [min_eq_left hle, hsub]
      exact ⟨by omega, by omega, hp, hq⟩
    · rw [min_eq_right hle]
      have hsub' : n - (n - 2 * w) = 2 * w := by dsimp [n]; omega
      rw [hsub', hsub]
      exact ⟨by omega, by omega, hq, hp⟩
  obtain ⟨hk₀, hkn, hk, hk'⟩ := normalize u hu (huv.le.trans hv) hpu hqu
  obtain ⟨hl₀, hln, hl, hl'⟩ := normalize v (hu.trans huv) hv hpv hqv
  have hne : k ≠ l := by
    dsimp [k, l, n]
    rcases le_total (2 * u) (2 * m + 1 - 2 * u) with h₁ | h₁ <;>
      rcases le_total (2 * v) (2 * m + 1 - 2 * v) with h₂ | h₂
    · rw [min_eq_left h₁, min_eq_left h₂]; omega
    · rw [min_eq_left h₁, min_eq_right h₂]; omega
    · rw [min_eq_right h₁, min_eq_left h₂]; omega
    · rw [min_eq_right h₁, min_eq_right h₂]; omega
  exact two_representations hk₀ hkn hl₀ hln hne hk hk' hl hl'

private theorem even_tail (h : H2) {m : ℕ} (hm : 64 < m) : 1 < a (2 * m) := by
  obtain ⟨u, v, ε, δ, hε, hδ, hu, huv, hv, hpu, hqu, hpv, hqv⟩ := h m hm
  have hsub : 2 * m - (2 * u + ε) = 2 * (m - u - ε) + ε := by omega
  have hsub' : 2 * m - (2 * v + δ) = 2 * (m - v - δ) + δ := by omega
  exact two_representations (by omega) (by omega) (by omega) (by omega) (by omega)
    hpu (hsub ▸ hqu) hpv (hsub' ▸ hqv)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem small_range (n : ℕ) (hn : n ≤ 128) :
    (9 < n → 0 < a n) ∧ (1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  have checked : ∀ i : Fin 129,
      (9 < i.val → 0 < a i.val) ∧
        (1 ≤ i.val → (a i.val = 1 ↔ i.val ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
    decide +kernel
  exact checked ⟨n, by omega⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239428.main := by
  intro h₁ h₂
  have large (n : ℕ) (hn : 128 < n) : 1 < a n := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have eq : n = 2 * (n / 2) := by omega
      rw [eq]
      exact even_tail h₂ (by omega)
    · have eq : n = 2 * (n / 2) + 1 := by omega
      rw [eq]
      exact odd_tail h₁ (by omega)
  constructor
  · intro n hn
    by_cases h : n ≤ 128
    · exact (small_range n h).1 hn
    · exact Nat.zero_lt_of_lt (large n (by omega))
  · intro n hn
    by_cases h : n ≤ 128
    · exact (small_range n h).2 hn
    · have largeₙ := large n (by omega)
      constructor
      · intro hcount
        omega
      · intro hmem
        simp at hmem
        omega

end OMA.R_oeis_a239428_R1
