import FormalConjectures.ErdosProblems.«20»
import Mathlib

/-!
# Erdős–Rado transversal (bounded hitting-set) reduction for Erdős Problem 20

Reduces the Erdős–Rado Sunflower Conjecture (`∃ c : ℕ → ℕ, ∀ n k, n > 0 → f n k < (c k)^n`)
to `k`-sunflower existence for `n`-uniform `Finset (Finset ℕ)` families equipped with a
hitting set (transversal) of size at most `(k - 1) * n`:
- `H1`: Ground-set compression and Erdős–Rado transversal extraction — any `k`-sunflower-free
  `n`-uniform family `F : Set (Set α)` (`n ≥ 1`, `k ≥ 2`) with `m ≤ F.ncard` compresses into a
  `k`-sunflower-free `n`-uniform `G : Finset (Finset ℕ)` of size `m` admitting a hitting set
  `U : Finset ℕ` of size `U.card ≤ (k - 1) * n` meeting every `A ∈ G`. (Provable via maximal
  pairwise-disjoint subfamily extraction.)
- `H2`: Open transversal-bounded sunflower core on `Finset (Finset ℕ)` — for every `k ≥ 2`,
  some base `c ≥ 1` forces a `k`-sunflower in every `n`-uniform `G : Finset (Finset ℕ)` of size
  `≥ c ^ n` that admits a hitting set `U` of size `≤ (k - 1) * n`.

Inside `main`, the base cases `k = 0` (`f n 0 = 0 < 2^n`) and `k = 1` (`f n 1 ≤ 1 < 2^n`)
are resolved directly, and for `k ≥ 2` setting `c k = c₀ + 1` gives `f n k ≤ c₀^n < (c₀ + 1)^n`.
-/

namespace OMA.R_Erdos20_erdos_20_R3

open Finset
open scoped Classical

/-- Ground-set compression to `Finset (Finset ℕ)` and Erdős–Rado transversal extraction
`U.card ≤ (k - 1) * n` for `k`-sunflower-free `n`-uniform families (provable). -/
def H1 : Prop :=
  ∀ {α : Type} (n k m : ℕ) (F : Set (Set α)),
    1 ≤ n → 2 ≤ k → 1 ≤ m →
    (∀ A ∈ F, A.ncard = n) → m ≤ F.ncard →
    (¬ ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S) →
    ∃ (G : Finset (Finset ℕ)) (U : Finset ℕ),
      G.card = m ∧
      (∀ A ∈ G, A.card = n) ∧
      U.card ≤ (k - 1) * n ∧
      (∀ A ∈ G, (A ∩ U).Nonempty) ∧
      ¬ ∃ S ⊆ G, S.card = k ∧ ∃ K : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

/-- Open transversal-bounded sunflower core on `Finset (Finset ℕ)`: for every `k ≥ 2`,
some `c ≥ 1` forces a `k`-sunflower in every `n`-uniform family `G` with `c ^ n ≤ G.card`
and a hitting set `U` of size `≤ (k - 1) * n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℕ, 1 ≤ c ∧ ∀ (n : ℕ) (G : Finset (Finset ℕ)) (U : Finset ℕ),
    1 ≤ n →
    (∀ A ∈ G, A.card = n) → c ^ n ≤ G.card →
    U.card ≤ (k - 1) * n → (∀ A ∈ G, (A ∩ U).Nonempty) →
    ∃ S ⊆ G, S.card = k ∧ ∃ K : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

theorem main : H1 → H2 → type_of% @Erdos20.erdos_20 := by
  intro h1 h2
  let c : ℕ → ℕ := fun k =>
    if hk : 2 ≤ k then (h2 k hk).choose + 1 else 2
  refine ⟨c, fun n k hn => ?_⟩
  by_cases hk : 2 ≤ k
  · have hc_spec := (h2 k hk).choose_spec
    let c₀ : ℕ := (h2 k hk).choose
    have hc₀_pos : 1 ≤ c₀ := hc_spec.1
    have hforce := hc_spec.2
    have hfle : Erdos20.f n k ≤ c₀ ^ n := by
      apply Nat.sInf_le
      intro α F ⟨hunif, hcard⟩
      by_contra hnosun
      have hm_pos : 1 ≤ c₀ ^ n := Nat.one_le_pow n c₀ hc₀_pos
      obtain ⟨G, U, hGc, hGunif, hUc, hUhit, hGnosun⟩ :=
        h1 n k (c₀ ^ n) F hn hk hm_pos hunif hcard hnosun
      exact hGnosun (hforce n G U hn hGunif hGc.ge hUc hUhit)
    have hlt : c₀ ^ n < (c₀ + 1) ^ n := Nat.pow_lt_pow_left (Nat.lt_succ_self c₀) hn.ne'
    have hck : c k = c₀ + 1 := by simp [c, hk, c₀]
    rw [hck]
    exact hfle.trans_lt hlt
  · have hck : c k = 2 := by simp [c, hk]
    rw [hck]
    have h2pow : 1 < 2 ^ n := Nat.one_lt_pow hn.ne' (by decide : 1 < 2)
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · have hfle : Erdos20.f n 0 ≤ 0 := by
        apply Nat.sInf_le
        intro α F _
        exact ⟨∅, Set.empty_subset F, Set.ncard_empty _, isSunflower_empty⟩
      omega
    · have hfle : Erdos20.f n 1 ≤ 1 := by
        apply Nat.sInf_le
        intro α F ⟨_, hcard⟩
        obtain ⟨A, hA⟩ := F.nonempty_of_ncard_ne_zero (by omega)
        exact ⟨{A}, Set.singleton_subset_iff.mpr hA, Set.ncard_singleton A, isSunflower_singleton A⟩
      omega

end OMA.R_Erdos20_erdos_20_R3
