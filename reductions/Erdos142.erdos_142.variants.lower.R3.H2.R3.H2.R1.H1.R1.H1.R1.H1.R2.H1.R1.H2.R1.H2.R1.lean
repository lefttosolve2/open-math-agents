import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-! Transport patches with inherited weights and isolate the new distinct weight. OpenAI supplied the progression mathematics and Lean proof. Thomas Fredrickson with Codex ported the result and specialized the registry formulation. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1
open Real Set MvPolynomial
open scoped BigOperators Classical NNReal
def H1 : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
  let n := (s+1)*(s+3)
  let B := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) => Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
  let W := fun (I : Type) (d l t : ℕ) (p : ℝ) (g : (I → ℝ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (Finset.univ.image w).card ∈ Finset.Icc l t ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧ d+log (1+(L:ℝ)) ≤ p ∧
    ∀ v, g v = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval (Sum.elim v (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let Q := fun {I : Type} [Fintype I] (N : I → ℕ) (f : (I → ℤ) → ℝ) (b : ℝ) (D : ℕ) (p : ℝ) =>
    ∃ (q d : ℕ) (u M : I → ℕ), ∃ g, 0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-p)*N i ≤ M i) ∧ d ≤ D ∧ W I d 0 s p g ∧
    exp (-p) ≤ 𝔼 j : (i:I) → Fin (M i), (f (fun i => (u i+q*(j i).val : ℕ))-b)*g (fun i => ((j i).val:ℝ))
  let F := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) (f : (I → ℤ) → ℝ) =>
    (∀ z ∈ B N, f z ∈ Icc 0 1) ∧ ∀ u v : I → ℤ, v ≠ 0 → ∃ i : Fin (s+2), u+(i.val:ℤ) • v ∉ {z | z ∈ B N ∧ f z ≠ 0}
  let R := fun (l t j E : ℕ) => ∀ (p a b : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp p ≤ N i) →
      ∀ f, F N f → a ≤ 𝔼 z ∈ B N, f z → Q N f b D p) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], (Fintype.card I:ℝ) ≤ p → ∀ (N : I → ℕ), (∀ i, exp ((p+2)^E) ≤ N i) →
    ∀ f, F N f → ∀ d g, W I d l t p g → exp (-p) ≤ 𝔼 z ∈ B N, (f z-a)*g (fun i => (z i:ℝ)) →
    Q N f ((1-τ)^(j+1)*b) (D+s*d) ((p+2)^E)
  ∀ t < s, ∀ E ≥ 2, R 0 t t E → ∀ J ≥ E, R 0 t (t+1) J

def H2 : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
  let n := (s+1)*(s+3)
  let B := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) => Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
  let W := fun (I : Type) (d l t : ℕ) (p : ℝ) (g : (I → ℝ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (Finset.univ.image w).card ∈ Finset.Icc l t ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧ d+log (1+(L:ℝ)) ≤ p ∧
    ∀ v, g v = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval (Sum.elim v (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let Q := fun {I : Type} [Fintype I] (N : I → ℕ) (f : (I → ℤ) → ℝ) (b : ℝ) (D : ℕ) (p : ℝ) =>
    ∃ (q d : ℕ) (u M : I → ℕ), ∃ g, 0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-p)*N i ≤ M i) ∧ d ≤ D ∧ W I d 0 s p g ∧
    exp (-p) ≤ 𝔼 j : (i:I) → Fin (M i), (f (fun i => (u i+q*(j i).val : ℕ))-b)*g (fun i => ((j i).val:ℝ))
  let F := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) (f : (I → ℤ) → ℝ) =>
    (∀ z ∈ B N, f z ∈ Icc 0 1) ∧ ∀ u v : I → ℤ, v ≠ 0 → ∃ i : Fin (s+2), u+(i.val:ℤ) • v ∉ {z | z ∈ B N ∧ f z ≠ 0}
  let R := fun (l t j E : ℕ) => ∀ (p a b : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp p ≤ N i) →
      ∀ f, F N f → a ≤ 𝔼 z ∈ B N, f z → Q N f b D p) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], (Fintype.card I:ℝ) ≤ p → ∀ (N : I → ℕ), (∀ i, exp ((p+2)^E) ≤ N i) →
    ∀ f, F N f → ∀ d g, W I d l t p g → exp (-p) ≤ 𝔼 z ∈ B N, (f z-a)*g (fun i => (z i:ℝ)) →
    Q N f ((1-τ)^(j+1)*b) (D+s*d) ((p+2)^E)
  ∀ t < s, ∀ E ≥ 2, R 0 t t E → ∃ J ≥ E, R (t+1) (t+1) (t+1) J

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1.H2 := by
  classical
  intro old fresh s hs τ hτ hh n B0 W0 Q0 F0 R0 t ht E hE stage
  let B := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) => Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
  let W := fun (I : Type) (d l t : ℕ) (p : ℝ) (g : (I → ℝ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (Finset.univ.image w).card ∈ Finset.Icc l t ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧ d+log (1+(L:ℝ)) ≤ p ∧
    ∀ v, g v = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval (Sum.elim v (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let Q := fun {I : Type} [Fintype I] (N : I → ℕ) (f : (I → ℤ) → ℝ) (b : ℝ) (D : ℕ) (p : ℝ) =>
    ∃ (q d : ℕ) (u M : I → ℕ), ∃ g, 0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-p)*N i ≤ M i) ∧ d ≤ D ∧ W I d 0 s p g ∧
    exp (-p) ≤ 𝔼 j : (i:I) → Fin (M i), (f (fun i => (u i+q*(j i).val : ℕ))-b)*g (fun i => ((j i).val:ℝ))
  let F := fun {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ) (f : (I → ℤ) → ℝ) =>
    (∀ z ∈ B N, f z ∈ Icc 0 1) ∧ ∀ u v : I → ℤ, v ≠ 0 → ∃ i : Fin (s+2), u+(i.val:ℤ) • v ∉ {z | z ∈ B N ∧ f z ≠ 0}
  let R := fun (l t j E : ℕ) => ∀ (p a b : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ b → b ≤ 1 →
    (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp p ≤ N i) →
      ∀ f, F N f → a ≤ 𝔼 z ∈ B N, f z → Q N f b D p) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], (Fintype.card I:ℝ) ≤ p → ∀ (N : I → ℕ), (∀ i, exp ((p+2)^E) ≤ N i) →
    ∀ f, F N f → ∀ d g, W I d l t p g → exp (-p) ≤ 𝔼 z ∈ B N, (f z-a)*g (fun i => (z i:ℝ)) →
    Q N f ((1-τ)^(j+1)*b) (D+s*d) ((p+2)^E)
  have wzero (I : Type) (d u : ℕ) (p : ℝ) (g : (I → ℝ) → ℝ) :
      W I d 0 u p g ↔ W0 I d u p g := by simp only [W,W0,Finset.mem_Icc,Nat.zero_le,true_and]
  have qzero {I : Type} [Fintype I] (N : I → ℕ) (f : (I → ℤ) → ℝ) (b : ℝ) (D : ℕ) (p : ℝ) :
      Q N f b D p ↔ Q0 N f b D p := by simp only [Q,Q0,wzero]
  have current : R 0 t t E := by
    intro p a b D hp ha hab hb pre I _ _ _ hm N hN f hf d g hw hscore
    apply (qzero ..).mpr
    exact stage p a b D hp ha hab hb
      (fun M hpr hi hc hM v hv hav => (qzero ..).mp (pre M hpr hi hc hM v hv hav))
      I hm N hN f hf d g ((wzero ..).mp hw) hscore
  obtain ⟨J,hJ,hn⟩ := fresh s hs τ hτ hh t ht E hE current
  have ho := old s hs τ hτ hh t ht E hE current J hJ
  refine ⟨J,hE.trans hJ,?_⟩
  intro p a b D hp ha hab hb pre I _ _ _ hm N hN f hf d g hw hscore
  have pre' : ∀ M : Fin n → ℕ, (∀ i, (M i).Prime) → Function.Injective M → (∀ i j, M i ≤ 2^(n+1)*M j) →
      (∀ i, exp p ≤ M i) → ∀ v, F M v → a ≤ 𝔼 z ∈ B M, v z → Q M v b D p :=
    fun M hpr hi hc hM v hv hav => (qzero ..).mpr (pre M hpr hi hc hM v hv hav)
  obtain ⟨w,P,φ,L,hmw,hwe,hcount,rest⟩ := hw
  apply (qzero ..).mp
  by_cases h : (Finset.univ.image w).card ≤ t
  · exact ho p a b D hp ha hab hb pre' I hm N hN f hf d g
      ⟨w,P,φ,L,hmw,hwe,Finset.mem_Icc.mpr ⟨Nat.zero_le _,h⟩,rest⟩ hscore
  · exact hn p a b D hp ha hab hb pre' I hm N hN f hf d g
      ⟨w,P,φ,L,hmw,hwe,Finset.mem_Icc.mpr ⟨by omega,hcount⟩,rest⟩ hscore

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1
