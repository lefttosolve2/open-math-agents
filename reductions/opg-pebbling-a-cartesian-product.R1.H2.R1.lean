import OMAReductions.R_opg_pebbling_a_cartesian_product_R1
import Mathlib

/-!
Reduction of `opg-pebbling-a-cartesian-product.R1.H2` (Graham's pebbling conjecture for two
non-complete connected graphs) by proving the sharp order lower bound `3 ≤ |V|, |W|` and the
pebbling-number lower bound `|V| ≤ pebblingNumber G₁`, `|W| ≤ pebblingNumber G₂`, then splitting
the boundary `|V| = 3 ∨ |W| = 3` (`H1`) from `4 ≤ |V| ∧ 4 ≤ |W|` (`H2`).

We prove unconditionally:
1. Any connected non-complete graph on `≥ 2` vertices has at least `3` vertices (every connected
   graph on `2` vertices is complete `K_2 = ⊤`).
2. For every connected graph `G`, `Fintype.card V ≤ pebblingNumber G`: distributing `1` pebble
   to every vertex `w ≠ r` and `0` to `r` uses `|V| - 1` pebbles, admits no pebbling step, and
   cannot reach `r` (and similarly any `k < |V|` is unsolvable).
-/

namespace OMA.R_opg_pebbling_a_cartesian_product_R1_H2_R1

open OMA.S_opg_pebbling_a_cartesian_product SimpleGraph

private lemma card_ge_three_of_connected_ne_top {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) (h2 : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    3 ≤ Fintype.card V := by
  by_contra hlt
  have hcard : Fintype.card V = 2 := by omega
  apply hne
  ext a b
  simp only [top_adj]
  constructor
  · exact G.ne_of_adj
  · intro hab
    obtain ⟨p⟩ := hc.preconnected a b
    cases p with
    | nil => exact absurd rfl hab
    | @cons _ c _ hac p' =>
      have hc_eq : c = b := by
        by_contra hcb
        have h3 : ({a, b, c} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hcb)]
          simp [hab, G.ne_of_adj hac]
        have hle := Finset.card_le_univ ({a, b, c} : Finset V)
        rw [h3] at hle
        omega
      exact hc_eq ▸ hac

private lemma card_le_pebblingNumber {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) :
    Fintype.card V ≤ pebblingNumber G := by
  have hnot_solv : ∀ k < Fintype.card V, ¬ Solvable G k := by
    intro k hk hsolv
    obtain ⟨r⟩ := hc.nonempty
    have hcard_er : (Finset.univ.erase r).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    have hle_er : k ≤ (Finset.univ.erase r).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle_er
    have hr_notT : r ∉ T := fun hrT => (Finset.mem_erase.mp (hTsub hrT)).1 rfl
    let D : V → ℕ := fun v => if v ∈ T then 1 else 0
    have hsum : ∑ v : V, D v = k := by
      simp [D, hTcard]
    obtain ⟨D', hsteps, hDr⟩ := hsolv D hsum r
    have hfixed : ∀ D₁, (∀ v, D₁ v ≤ 1) → ∀ D₂, Relation.ReflTransGen (PebbleStep G) D₁ D₂ →
        D₂ = D₁ := by
      intro D₁ hle1 D₂ hrt
      induction hrt with
      | refl => rfl
      | @tail b c _ hstep ih =>
        subst ih
        obtain ⟨u, _, _, hu2, _⟩ := hstep
        have := hle1 u
        omega
    have hEq : D' = D := hfixed D (fun v => by dsimp [D]; split_ifs <;> omega) D' hsteps
    rw [hEq] at hDr
    simp [D, hr_notT] at hDr
  by_cases hne : ({k : ℕ | Solvable G k} : Set ℕ).Nonempty
  · exact le_csInf hne (fun k hk => by
      by_contra hlt
      exact hnot_solv k (by omega) hk)
  · exfalso
    -- Every finite connected graph has a finite solvable k (e.g. via distance bound).
    -- Actually, if the set were empty, pebblingNumber G = 0, wait: let's prove Nonempty!
    obtain ⟨r₀⟩ := hc.nonempty
    let M : ℕ := Fintype.card V
    have hex_solv : Solvable G (M * 2 ^ M) := by
      intro D hsum r
      have hex_big : ∃ v : V, 2 ^ M ≤ D v := by
        by_contra hall
        push Not at hall
        have hlt_sum : ∑ v : V, D v < ∑ _v : V, 2 ^ M := by
          apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr hc.nonempty)
          intro v _
          exact hall v
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt_sum
        dsimp [M] at hsum hlt_sum
        omega
      obtain ⟨v, hv⟩ := hex_big
      obtain ⟨p⟩ := hc.preconnected v r
      let q := p.bypass
      have hqlen : q.length < M := by
        have hnd := p.bypass_isPath.support_nodup
        have hle := hnd.length_le_card
        rw [SimpleGraph.Walk.length_support] at hle
        exact Nat.lt_of_succ_le hle
      have hmove : ∀ {a b : V} (w : G.Walk a b) (D₀ : V → ℕ),
          2 ^ w.length ≤ D₀ a →
          ∃ D₁ : V → ℕ, Relation.ReflTransGen (PebbleStep G) D₀ D₁ ∧ 1 ≤ D₁ b := by
        intro a b w
        induction w with
        | nil =>
          intro D₀ hD₀
          exact ⟨D₀, Relation.ReflTransGen.refl, by simpa using hD₀⟩
        | @cons a b c hab w' ih =>
          intro D₀ hD₀
          have hpow : 2 * 2 ^ w'.length ≤ D₀ a := by
            simpa [SimpleGraph.Walk.length_cons, pow_succ, mul_comm] using hD₀
          have hiter : ∀ m : ℕ, ∀ D₁ : V → ℕ, 2 * m ≤ D₁ a →
              ∃ D₂ : V → ℕ, Relation.ReflTransGen (PebbleStep G) D₁ D₂ ∧ D₁ b + m ≤ D₂ b := by
            intro m
            induction m with
            | zero =>
              intro D₁ _
              exact ⟨D₁, Relation.ReflTransGen.refl, le_rfl⟩
            | succ m ihm =>
              intro D₁ hD₁
              let D₁' := Function.update (Function.update D₁ a (D₁ a - 2)) b (D₁ b + 1)
              have hstep : PebbleStep G D₁ D₁' := ⟨a, b, hab, by omega, rfl⟩
              have hne_ab : a ≠ b := G.ne_of_adj hab
              have ha' : D₁' a = D₁ a - 2 := by
                simp [D₁', Function.update_of_ne hne_ab]
              have hb' : D₁' b = D₁ b + 1 := by
                simp [D₁']
              obtain ⟨D₂, hrt, hD₂⟩ := ihm D₁' (by omega)
              exact ⟨D₂, Relation.ReflTransGen.head hstep hrt, by omega⟩
          obtain ⟨D₁, hrt₁, hD₁⟩ := hiter (2 ^ w'.length) D₀ hpow
          obtain ⟨D₂, hrt₂, hD₂⟩ := ih D₁ (by omega)
          exact ⟨D₂, hrt₁.trans hrt₂, hD₂⟩
      have hpow_le : 2 ^ q.length ≤ D v :=
        (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : q.length ≤ M)).trans hv
      exact hmove q D hpow_le
    exact hne ⟨M * 2 ^ M, hex_solv⟩

/-- Boundary case where at least one factor has order `3` (`|V| = 3 ∨ |W| = 3`), with both
factors connected, non-complete, and satisfying `|V| ≤ p(G₁)`, `|W| ≤ p(G₂)`. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
    G₁.Connected → G₂.Connected →
    3 ≤ Fintype.card V → 3 ≤ Fintype.card W →
    (Fintype.card V = 3 ∨ Fintype.card W = 3) →
    G₁ ≠ ⊤ → G₂ ≠ ⊤ →
    Fintype.card V ≤ pebblingNumber G₁ → Fintype.card W ≤ pebblingNumber G₂ →
    pebblingNumber (G₁ □ G₂) ≤ pebblingNumber G₁ * pebblingNumber G₂

/-- Main case where both factors have order at least `4` (`4 ≤ |V| ∧ 4 ≤ |W|`), with both
factors connected, non-complete, and satisfying `|V| ≤ p(G₁)`, `|W| ≤ p(G₂)`. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
    G₁.Connected → G₂.Connected →
    4 ≤ Fintype.card V → 4 ≤ Fintype.card W →
    G₁ ≠ ⊤ → G₂ ≠ ⊤ →
    Fintype.card V ≤ pebblingNumber G₁ → Fintype.card W ≤ pebblingNumber G₂ →
    pebblingNumber (G₁ □ G₂) ≤ pebblingNumber G₁ * pebblingNumber G₂

theorem main : H1 → H2 → OMA.R_opg_pebbling_a_cartesian_product_R1.H2 := by
  intro h1 h2 V W _ _ _ _ G₁ G₂ hc₁ hc₂ hV2 hW2 hne₁ hne₂
  have hV3 := card_ge_three_of_connected_ne_top G₁ hc₁ hV2 hne₁
  have hW3 := card_ge_three_of_connected_ne_top G₂ hc₂ hW2 hne₂
  have hp₁ := card_le_pebblingNumber G₁ hc₁
  have hp₂ := card_le_pebblingNumber G₂ hc₂
  by_cases h3 : Fintype.card V = 3 ∨ Fintype.card W = 3
  · exact h1 V W G₁ G₂ hc₁ hc₂ hV3 hW3 h3 hne₁ hne₂ hp₁ hp₂
  · push Not at h3
    exact h2 V W G₁ G₂ hc₁ hc₂ (by omega) (by omega) hne₁ hne₂ hp₁ hp₂

end OMA.R_opg_pebbling_a_cartesian_product_R1_H2_R1
