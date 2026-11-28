import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Translated-shift testing and the manuscript-box certificate for arbitrary cyclic moduli. OpenAI mathematics, port and registry bridge by Thomas Fredrickson with Codex. Registry R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal Classical

def H1 : Prop :=
∀ T : (N : ℕ) → [NeZero N] → ℕ → ℝ → (ZMod N → ℝ) → Prop, let cmp := fun (N : ℕ) [NeZero N] s r (f : ZMod N → ℝ) (g : ℝ) => ∀ v, T N s r v → (𝔼 x, (f x-g)*v x) ≤ exp (-r)
 ((∀ (N : ℕ) [NeZero N] s r, 2 ≤ r → T N s r (fun _ => 1)) ∧
 (∀ (N : ℕ) [NeZero N] s p q v, p ≤ q → T N s p v → T N s q v) ∧
 (∀ s : ℕ, 1 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
  ∀ (f J : ZMod N → ℝ) (g : ℝ), (∀ x, f x ∈ Icc 0 (exp p)) → (∀ x, J x ∈ Icc 0 (exp p)) → g ∈ Icc 1 (exp p) →
  cmp N s ((p+2)^C) f g → ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
  T N (s-1) p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p))) →
 ∀ k : ℕ, 4 ≤ k → ∀ ε ∈ Ioo (0:ℝ) 1, ∀ B ≥ (1:ℝ), ∀ L : ℕ, 2 ≤ L → ∃ D : ℕ,
 ∀ p ≥ (2:ℝ), ∀ (N : ℕ) [NeZero N], Odd N → exp ((2+p)^D) ≤ N → ∀ F : ZMod N → ℝ,
 (∀ x, F x ∈ Icc 0 (exp p)) → (∀ b : Bool, cmp N (k-2) ((2+p)^D) (fun x => if b then F x else 1) (1+ε)) →
 ∀ j : ℕ, 1 ≤ j → j ≤ k-1 → ∀ d : Fin j → ℕ,
        (∀ i, 1 ≤ d i ∧ (d i : ℝ) ≤ B*p) → ∀ e : ((i : Fin j) → Fin (d i)) → Bool,
        (𝔼 z : (i : Fin j) → Fin (d i) → ZMod N,
          ∏ b : (i : Fin j) → Fin (d i), if e b then F (∑ i, z i (b i)) else 1)
           ≤ ((1+ε)^k)^(∏ i, d i) + exp (-(L:ℝ))

def H2 : Prop :=

 ∃ T : (N : ℕ) → [NeZero N] → ℕ → ℝ → (ZMod N → ℝ) → Prop, let cmp := fun (N : ℕ) [NeZero N] s r (f : ZMod N → ℝ) (g : ℝ) => ∀ v, T N s r v → (𝔼 x, (f x-g)*v x) ≤ exp (-r)
 ((∀ (N : ℕ) [NeZero N] s r, 2 ≤ r → T N s r (fun _ => 1)) ∧
 (∀ (N : ℕ) [NeZero N] s p q v, p ≤ q → T N s p v → T N s q v) ∧
 (∀ s : ℕ, 1 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
 ∀ (f J : ZMod N → ℝ) (g : ℝ), (∀ x, f x ∈ Icc 0 (exp p)) → (∀ x, J x ∈ Icc 0 (exp p)) → g ∈ Icc 1 (exp p) →
 cmp N s ((p+2)^C) f g → ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
 T N (s-1) p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p))) ∧ ∀ k : ℕ, 4 ≤ k → let s := k-2
  let A := fun (d : ℕ) (x : ℝ) (g : (Unit → ℕ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1)
        (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
      d+log (2+(L:ℝ)) ≤ x ∧ ∀ t, g t = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => (t j:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  ∀ ε ∈ Ioo (0:ℝ) 1, ∀ D : ℕ, ∃ (C : ℕ) (H : ℝ), 2 ≤ C ∧ 1 < H ∧ D ≤ C ∧
 ∀ p ≥ (2:ℝ), let x := (p+2)^C
 ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℝ), (∀ u, f u ∈ Icc 0 1) → let a := 𝔼 u,f u
 exp (-p) ≤ a → (¬∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool) (b : Bool), cmp N s ((2+p)^D)
 (fun u => if b then 1+((1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2)*(f u/a-1) else 1) (1+ε)) →
 H*a ≤ 1 ∧ ∃ d g, A d x g ∧ exp (-x) ≤ 𝔼 u : ZMod N, (f u-H*a)*g (fun _ => u.val)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro grid cert k hk s patch ε B he he1 hB L hL
  obtain ⟨T,laws,coverage⟩ := cert
  obtain ⟨D,grid⟩ := grid T laws k (by omega) ε ⟨he,he1⟩ B hB L hL
  obtain ⟨C,H,hC,hH,hD,produce⟩ := coverage k (by omega) ε ⟨he,he1⟩ D
  refine ⟨C,H,hC,hH,?_⟩
  intro p hp x N _ ho hsize f hf a μ ha bad
  apply produce p hp N f hf ha
  intro tests
  apply bad
  intro c t
  let m := fun u : ZMod N => (1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2
  let F := fun u : ZMod N => 1+m u*(f u/a-1)
  have hsize' : exp ((2+p)^D) ≤ N := by
    rw [add_comm 2 p]
    exact (exp_le_exp.mpr (pow_le_pow_right₀ (by linarith : 1 ≤ p+2) hD)).trans hsize
  apply grid p hp N ho hsize' F _ (tests c t)
  intro u
  have hnorm : ‖c u‖ = 1 := by simpa using AddChar.norm_apply c u
  have hm : m u ∈ Icc (0:ℝ) 1 := by
    have hr := Complex.abs_re_le_norm (c u)
    have hi := Complex.abs_im_le_norm (c u)
    rw [hnorm] at hr hi
    rcases abs_le.mp hr with ⟨hr1,hr2⟩
    rcases abs_le.mp hi with ⟨hi1,hi2⟩
    rcases t with ⟨_ | _, _ | _⟩ <;> constructor <;> dsimp [m] <;> linarith
  have ha0 := (exp_pos (-p)).trans_le ha
  have hfa : f u / a ∈ Icc (0:ℝ) (exp p) := by
    refine ⟨div_nonneg (hf _).1 ha0.le,(div_le_iff₀ ha0).mpr ?_⟩
    calc
      f u ≤ 1 := (hf _).2
      _ = exp p * exp (-p) := by rw [← exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (exp_pos _).le
  change 1+m u*(f u/a-1) ∈ Icc 0 (exp p)
  constructor
  · nlinarith [mul_nonneg hm.1 hfa.1,hm.2]
  · nlinarith [mul_nonneg hm.1 (sub_nonneg.mpr hfa.2),mul_nonneg (sub_nonneg.mpr hm.2) (sub_nonneg.mpr (one_le_exp (by linarith : 0 ≤ p)))]

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
