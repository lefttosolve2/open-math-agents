import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Counting by masked rectangular averages for cyclic moduli with unit slope differences, and inversion of a failed rectangle. OpenAI mathematics, specialized by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal Classical

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ (η B : ℝ) (L : ℕ),
    0 < η ∧ η < 1 ∧ 1 ≤ B ∧ 2 ≤ L ∧ ∀ p ≥ (2:ℝ), ∀ (m : ℕ) [NeZero m],
    (∀ j : ℕ, 1 ≤ j → j < k → IsUnit (j:ZMod m)) → ∀ μ : ZMod m → ℝ,
    (∀ u, 0 ≤ μ u ∧ μ u ≤ exp p) → (𝔼 u,μ u) = 1 → (∀ (c : AddChar (ZMod m) ℂ) (t : Bool × Bool),
      let F := fun u : ZMod m => 1 + ((1 + (if t.2 then 1 else -1) *
        (if t.1 then (c u).re else (c u).im))/2) * (μ u-1)
      ∀ j : ℕ, 1 ≤ j → j ≤ k-1 → ∀ d : Fin j → ℕ,
        (∀ i, 1 ≤ d i ∧ (d i:ℝ) ≤ B*p) → ∀ e : ((i:Fin j) → Fin (d i)) → Bool,
        (𝔼 z : (i:Fin j) → Fin (d i) → ZMod m,
          ∏ b : (i:Fin j) → Fin (d i), if e b then F (∑ i,z i (b i)) else 1)
          ≤ ((1+η)^k)^(∏ i,d i) + exp (-(L:ℝ))) →
    ∀ χ : AddChar (ZMod m × ZMod m) ℂ,
      ‖𝔼 z, χ z*((∏ i : Fin k, ((μ (z.1+(i.val:ZMod m)*z.2)):ℂ))-1)‖ ≤ ε

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → let s := k-2
  let A := fun (I : Type) (d : ℕ) (x : ℝ) (g : (I → ℕ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1)
        (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
      d+log (2+(L:ℝ)) ≤ x ∧ ∀ t, g t = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => (t j:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  ∀ η B : ℝ, 0 < η → η < 1 → 1 ≤ B → ∀ L : ℕ, 2 ≤ L →
    ∃ (C : ℕ) (H : ℝ), 2 ≤ C ∧ 1 < H ∧ ∀ p ≥ (2:ℝ),
    let x := (p+2)^C
    ∀ (m : ℕ) [NeZero m], Odd m → exp x ≤ m → ∀ f : ZMod m → ℝ,
    (∀ u, f u ∈ Icc 0 1) → let α := 𝔼 u,f u
    let μ := fun u => f u/α
    exp (-p) ≤ α → (¬ (∀ (c : AddChar (ZMod m) ℂ) (t : Bool × Bool),
      let F := fun u : ZMod m => 1 + ((1 + (if t.2 then 1 else -1) *
        (if t.1 then (c u).re else (c u).im))/2) * (μ u-1)
      ∀ j : ℕ, 1 ≤ j → j ≤ k-1 → ∀ d : Fin j → ℕ,
        (∀ i, 1 ≤ d i ∧ (d i:ℝ) ≤ B*p) → ∀ e : ((i:Fin j) → Fin (d i)) → Bool,
        (𝔼 z : (i:Fin j) → Fin (d i) → ZMod m,
          ∏ b : (i:Fin j) → Fin (d i), if e b then F (∑ i,z i (b i)) else 1)
          ≤ ((1+η)^k)^(∏ i,d i) + exp (-(L:ℝ)))) →
    H*α ≤ 1 ∧ ∃ (d : ℕ) (g : (Unit → ℕ) → ℝ), A Unit d x g ∧
        exp (-x) ≤ 𝔼 z : ZMod m, (f z-H*α)*g (fun _ => z.val)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro count detect k hk s A ε hε
  obtain ⟨η,B,L,hη,hη1,hB,hL,rects⟩ := count k hk ε hε
  obtain ⟨C,H,hC,hH,inv⟩ := detect k hk η B hη hη1 hB L hL
  refine ⟨C,H,hC,hH,?_⟩
  intro p hp x m _ hodd units hbig f hf α ha gap
  apply inv p hp m hodd hbig f hf ha
  intro boxes
  let μ := fun u => f u/α
  have hα := (exp_pos (-p)).trans_le ha
  have hm : (𝔼 u, μ u)=1 := by
    change (𝔼 u, f u / α) = 1
    rw [← Finset.expect_div]
    exact div_self hα.ne'
  have hu (u) : 0 ≤ μ u ∧ μ u ≤ exp p := by
    refine ⟨div_nonneg (hf u).1 hα.le, (div_le_iff₀ hα).mpr ?_⟩
    have h := mul_le_mul_of_nonneg_left ha (exp_pos p).le
    rw [← exp_add] at h
    have hh : p+-p=0 := by ring
    rw [hh, exp_zero] at h
    exact (hf u).2.trans h
  obtain ⟨χ,hχ⟩ := gap
  exact (not_le_of_gt hχ) (by simpa only [μ,Complex.ofReal_div] using rects p hp m units μ hu hm boxes χ)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1
