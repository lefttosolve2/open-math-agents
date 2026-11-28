import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-! The CRT Fourier discrepancy for progression-free support on the manuscript prime box, and inversion on its cyclic product. Mathematics by OpenAI. Registry port and specialization by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal Classical

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
  let s := k-2
  let n := (s+1)*(s+3)
  ∃ ε : ℝ, 0 < ε ∧ ∀ (N : Fin n → ℕ) [NeZero (∏ i, N i)],
    (∀ i, (N i).Prime) → Function.Injective N → (∀ i, 64*k ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    (∀ z ∈ B, f z ∈ Icc 0 1) → (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ i : Fin k, u+(i.val:ℤ) • v ∉ {z | z ∈ B ∧ f z ≠ 0}) → ∀ α : ℝ, 0 < α →
      let m := ∏ i, N i
      let μ := fun u : ZMod m => f (fun j => ((u.val % N j : ℕ) : ℤ)) / α
      ∃ χ : AddChar (ZMod m × ZMod m) ℂ, ε < ‖𝔼 z, χ z *
        ((∏ i : Fin k, ((μ (z.1+(i.val:ZMod m)*z.2)):ℂ))-1)‖

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
  let s := k-2
  let n := (s+1)*(s+3)
  let Q := fun (I : Type) [Fintype I] (x b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ) (D : ℕ) =>
    ∃ (q d : ℕ) (M u : I → ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-x)*N i ≤ M i) ∧ d ≤ D ∧
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
      (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
    d+log (1+(L:ℝ)) ≤ x ∧ exp (-x) ≤ 𝔼 t : (i : I) → Fin (M i),
      (f (fun i => (u i+q*(t i).val : ℕ)) - b)*∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => ((t j).val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  ∀ ε : ℝ, 0 < ε → ∃ (C : ℕ) (H : ℝ), 2 ≤ C ∧ 1 < H ∧ ∀ p ≥ (2:ℝ), ∀ a ≥ exp (-p),
    let x := (p+2)^(C+1)
    ∀ (N : Fin n → ℕ) [NeZero (∏ i, N i)], (∀ i, (N i).Prime) → Function.Injective N →
    (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    let α := 𝔼 z ∈ B, f z
    (∀ z ∈ B, f z ∈ Icc 0 1) → a ≤ α → ((∀ i, 64*k ≤ N i) →
      let m := ∏ i, N i
      let μ := fun u : ZMod m => f (fun j => ((u.val % N j : ℕ) : ℤ)) / α
      ∃ χ : AddChar (ZMod m × ZMod m) ℂ, ε < ‖𝔼 z, χ z *
        ((∏ i : Fin k, ((μ (z.1+(i.val:ZMod m)*z.2)):ℂ))-1)‖) → Q (Fin n) x (H*a) N f ⌊(p+2)^C⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro detect invert k hk s n Q P
  obtain ⟨ε,hε,gap⟩ := detect k hk
  obtain ⟨C,H,hC,hH,inv⟩ := invert k hk ε hε
  refine ⟨C,H,hC,hH,?_⟩
  intro p hp a ha N prime inj ratio big f B S hf free hm
  letI : NeZero (∏ i, N i) := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (prime i).ne_zero)⟩
  exact inv p hp a ha N prime inj ratio big f hf hm
    (fun size => gap N prime inj size f hf free _ ((exp_pos (-p)).trans_le (ha.trans hm)))

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
