import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R4_H2_R1

/-!
Proof of `Erdos40.erdos_40.variants.weaker.R4.H2.R1.H1`.

1. **Logarithmic divergence**: `1 ≤ Nat.log 2 n + 1` is immediate, and for any `M : ℕ`, every
   `n ≥ 2 ^ M` satisfies `M ≤ Nat.log 2 n ≤ Nat.log 2 n + 1` via `Nat.le_log_of_pow_le`.
2. **Representation-sum double counting**: letting `S = (Finset.Icc 1 N).filter (· ∈ A)`, the map
   `(a, b) ↦ ⟨a + b, a⟩` injects `S ×ˢ S` into the sigma finset
   `(Finset.range (2 * N + 1)).sigma (fun n => (Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A))`,
   establishing `S.card ^ 2 ≤ ∑ n ∈ range (2 * N + 1), r_A(n)`.
3. **Pigeonhole maximum**: since `Finset.range (2 * N + 1)` is nonempty of cardinality `2 * N + 1`,
   some `n ∈ range (2 * N + 1)` achieves at least the average value of `r_A(n)`.
-/

namespace OMA.P_Erdos40_erdos_40_variants_weaker_R4_H2_R1_H1

open Finset
open scoped Classical

private lemma log_div (M : ℕ) : ∃ N : ℕ, ∀ n ≥ N, M ≤ Nat.log 2 n + 1 := by
  refine ⟨2 ^ M, fun n hn => ?_⟩
  have hle : M ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  omega

private lemma rep_sum_ge_sq (A : Set ℕ) (N : ℕ) :
    ((Finset.Icc 1 N).filter (· ∈ A)).card ^ 2 ≤
      ∑ n ∈ Finset.range (2 * N + 1),
        ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card := by
  let S := (Finset.Icc 1 N).filter (· ∈ A)
  let T := (Finset.range (2 * N + 1)).sigma
    (fun n => (Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A)
  have hTcard : T.card =
      ∑ n ∈ Finset.range (2 * N + 1),
        ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card :=
    Finset.card_sigma _ _
  have hScard : (S ×ˢ S).card = S.card ^ 2 := by rw [Finset.card_product, sq]
  rw [← hScard, ← hTcard]
  refine Finset.card_le_card_of_injOn (fun p => (⟨p.1 + p.2, p.1⟩ : Sigma fun _ : ℕ => ℕ)) ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [mem_coe, mem_product, S, mem_filter, mem_Icc] at hp
    simp only [mem_coe, T, mem_sigma, mem_range, mem_filter]
    refine ⟨by omega, by omega, hp.1.2, ?_⟩
    have : a + b - a = b := by omega
    rw [this]
    exact hp.2.2
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
    have hfst : a₁ + b₁ = a₂ + b₂ := congrArg Sigma.fst hEq
    have hsnd : a₁ = a₂ := by
      have := congrArg Sigma.snd hEq
      simpa using this
    exact Prod.ext hsnd (by omega)

private lemma rep_pigeonhole (A : Set ℕ) (N : ℕ) :
    ∃ n ≤ 2 * N,
      ((Finset.Icc 1 N).filter (· ∈ A)).card ^ 2 ≤
        (2 * N + 1) * ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card := by
  have hne : (Finset.range (2 * N + 1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨n, hn_mem, hn_max⟩ := Finset.exists_max_image (Finset.range (2 * N + 1))
    (fun n => ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card) hne
  refine ⟨n, Nat.lt_succ_iff.mp (mem_range.mp hn_mem), ?_⟩
  calc ((Finset.Icc 1 N).filter (· ∈ A)).card ^ 2
      ≤ ∑ k ∈ Finset.range (2 * N + 1),
          ((Finset.range (k + 1)).filter fun a => a ∈ A ∧ k - a ∈ A).card := rep_sum_ge_sq A N
    _ ≤ ∑ _k ∈ Finset.range (2 * N + 1),
          ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card :=
        Finset.sum_le_sum fun k hk => hn_max k hk
    _ = (2 * N + 1) * ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end OMA.P_Erdos40_erdos_40_variants_weaker_R4_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R4_H2_R1.H1 :=
  ⟨fun _ => Nat.succ_le_succ (Nat.zero_le _),
   OMA.P_Erdos40_erdos_40_variants_weaker_R4_H2_R1_H1.log_div,
   OMA.P_Erdos40_erdos_40_variants_weaker_R4_H2_R1_H1.rep_sum_ge_sq,
   OMA.P_Erdos40_erdos_40_variants_weaker_R4_H2_R1_H1.rep_pigeonhole⟩
