import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-! Rank-zero normalization and transfer from an actual box mean at the manuscript dimension. OpenAI supplied the progression proof. Thomas Fredrickson with Codex ported and specialized the argument at the registry pin. -/
open Real Set MvPolynomial
open scoped BigOperators Classical NNReal

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ s : ℕ,
  let W := fun (I : Type) (d t : ℕ) (p : ℝ) (g : (I → ℝ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (Finset.univ.image w).card ≤ t ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧ d+log (1+(L:ℝ)) ≤ p ∧
    ∀ v, g v = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval (Sum.elim v (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  ∀ (I : Type) (B : Finset (I → ℤ)), B.Nonempty → ∀ (f : (I → ℤ) → ℝ) (d : ℕ) (g : (I → ℝ) → ℝ) (p a u : ℝ),
    W I d 0 p g → 0 < u → u ≤ 𝔼 z ∈ B, (f z-a)*g (fun i => (z i:ℝ)) → d=0 ∧ a+u ≤ 𝔼 z ∈ B, f z

def H2 : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
  let n := (s+1)*(s+3)
  let B := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) => Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
  let W := fun (I : Type) (d t : ℕ) (p : ℝ) (g : (I → ℝ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (Finset.univ.image w).card ≤ t ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧ d+log (1+(L:ℝ)) ≤ p ∧
    ∀ v, g v = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval (Sum.elim v (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let Q := fun {I : Type} [Fintype I] (N : I → ℕ) (f : (I → ℤ) → ℝ) (b : ℝ) (D : ℕ) (p : ℝ) =>
    ∃ (q d : ℕ) (u M : I → ℕ), ∃ g, 0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-p)*N i ≤ M i) ∧ d ≤ D ∧ W I d s p g ∧
    exp (-p) ≤ 𝔼 j : (i:I) → Fin (M i), (f (fun i => (u i+q*(j i).val : ℕ))-b)*g (fun i => ((j i).val:ℝ))
  let F := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) (f : (I → ℤ) → ℝ) =>
    (∀ z ∈ B N, f z ∈ Icc 0 1) ∧ ∀ u v : I → ℤ, v ≠ 0 → ∃ i : Fin (s+2), u+(i.val:ℤ) • v ∉ {z | z ∈ B N ∧ f z ≠ 0}
  ∃ E : ℕ, 2 ≤ E ∧ ∀ (p a b : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp p ≤ N i) →
      ∀ f, F N f → a ≤ 𝔼 z ∈ B N, f z → Q N f b D p) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], (Fintype.card I:ℝ) ≤ p → ∀ (N : I → ℕ), (∀ i, exp ((p+2)^E) ≤ N i) →
    ∀ f, F N f → a+exp (-p) ≤ 𝔼 z ∈ B N, f z → Q N f ((1-τ)*b) D ((p+2)^E)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1.H1 := by
  classical
  intro zero transfer s hs τ hτ ht n B W Q F R
  obtain ⟨E,hE,move⟩ := transfer s hs τ hτ ht
  refine ⟨E,hE,?_⟩
  intro p a b D hp ha hab hb absolute I _ _ _ hm N hN f hf d g hw hsc
  have hB : (B N).Nonempty := by
    refine ⟨fun _ => 0,?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    have hn : 0 < (N i : ℝ) := (exp_pos _).trans_le (hN i)
    exact Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hn⟩
  obtain ⟨hd,hmean⟩ := zero s I (B N) hB f d g p a (exp (-p)) hw (exp_pos _) hsc
  subst d
  simpa only [Nat.zero_add, pow_one, Nat.mul_zero, Nat.add_zero] using
    move p a b D hp ha hab hb absolute I hm N hN f hf hmean

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1
