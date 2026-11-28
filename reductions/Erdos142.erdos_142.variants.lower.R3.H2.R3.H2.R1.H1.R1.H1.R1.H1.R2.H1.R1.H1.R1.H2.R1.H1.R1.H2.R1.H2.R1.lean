import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! A failed normalized character test gives an unnormalized signed score. A scalar geometric certificate converts the masked score into a polynomial patch. OpenAI mathematics, Thomas Fredrickson’s registry port and bridge. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal Classical

def H1 : Prop :=
 ∀ (N : ℕ) [NeZero N] (f φ v : ZMod N → ℝ) (a ε r p : ℝ) (b : Bool),
  (∀ u, f u ≤ 1) → (∀ u, φ u ∈ Icc 0 1) → (∀ u, 0 ≤ v u) → 0 < ε → exp (-p) ≤ a →
  exp (-r) < (𝔼 u, ((if b then 1+φ u*(f u/a-1) else 1)-(1+ε))*v u) →
  (1+ε)*a ≤ 1 ∧ exp (-(r+p)) ≤ 𝔼 u, (f u-(1+ε)*a)*φ u*v u

def H2 : Prop :=

 ∃ T : (N : ℕ) → [NeZero N] → ℕ → ℝ → (ZMod N → ℝ) → Prop, let cmp := fun (N : ℕ) [NeZero N] s r (f : ZMod N → ℝ) (g : ℝ) => ∀ v, T N s r v → (𝔼 x, (f x-g)*v x) ≤ exp (-r)
 ((∀ (N : ℕ) [NeZero N] s r, 2 ≤ r → T N s r (fun _ => 1)) ∧
 (∀ (N : ℕ) [NeZero N] s p q v, p ≤ q → T N s p v → T N s q v) ∧
 (∀ s : ℕ, 1 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
 ∀ (f J : ZMod N → ℝ) (g : ℝ), (∀ x, f x ∈ Icc 0 (exp p)) → (∀ x, J x ∈ Icc 0 (exp p)) → g ∈ Icc 1 (exp p) →
 cmp N s ((p+2)^C) f g → ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
 T N (s-1) p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p))) ∧ (∀ (N : ℕ) [NeZero N] s q v, T N s q v → ∀ u, 0 ≤ v u) ∧
 ∀ s : ℕ, 1 ≤ s →
  let A := fun (d : ℕ) (x : ℝ) (g : (Unit → ℕ) → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1)
        (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, φ z ∈ Icc 0 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
      d+log (2+(L:ℝ)) ≤ x ∧ ∀ t, g t = ∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => (t j:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
 ∃ K : ℕ, 2 ≤ K ∧ ∀ (N : ℕ) [NeZero N] q, 13 ≤ q →
 ∀ (v : ZMod N → ℝ), T N s q v → ∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool),
 let φ := (fun u : ZMod N => (1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2)
 ∀ F : ZMod N → ℝ, exp (-q) ≤ (𝔼 u, F u*φ u*v u) →
 ∃ d g, A d ((q+2)^K) g ∧ exp (-((q+2)^K)) ≤ 𝔼 u : ZMod N, F u*g (fun _ => u.val)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro score family
  obtain ⟨T,laws,nonneg,geometry⟩ := family
  refine ⟨T,laws,?_⟩
  intro k hk s patch ε he D
  obtain ⟨K,hK,convert⟩ := geometry s (by dsimp [s]; omega)
  let C := (D+3)*K+D+2
  refine ⟨C,1+ε,by dsimp [C]; omega,by linarith [he.1],by dsimp [C]; omega,?_⟩
  intro p hp x N _ f hf a ha bad
  let r := (2+p)^D
  let q := (p+2)^(D+2)
  have hb : 1 ≤ p+2 := by linarith
  have hq : 13 ≤ q := by
    have lb := pow_le_pow_right₀ hb (show 2 ≤ D+2 by omega)
    exact (show (13:ℝ) ≤ (p+2)^2 by nlinarith).trans lb
  have hrp : r+p ≤ q := by
    have hu := pow_le_pow_right₀ hb (show D ≤ D+1 by omega)
    have hv := pow_le_pow_right₀ hb (show 1 ≤ D+1 by omega)
    rw [pow_one] at hv
    have hm := mul_le_mul_of_nonneg_left (show 2 ≤ p+2 by linarith) (pow_nonneg (by linarith : 0 ≤ p+2) (D+1))
    dsimp [r,q]
    rw [add_comm 2 p,pow_succ (p+2) (D+1)]
    exact (add_le_add hu (by linarith only [hv] : p ≤ (p+2)^(D+1))).trans
      (by simpa only [mul_two] using hm)
  have hcost : (q+2)^K ≤ x := by
    have hnext : q+2 ≤ (p+2)^(D+3) := by
      rw [pow_succ (p+2) (D+2)]
      change q+2 ≤ q*(p+2)
      nlinarith [mul_nonneg (show 0 ≤ q by linarith) (show 0 ≤ p by linarith)]
    calc
      _ ≤ ((p+2)^(D+3))^K := pow_le_pow_left₀ (by linarith) hnext K
      _ = (p+2)^((D+3)*K) := (pow_mul ..).symm
      _ ≤ x := pow_le_pow_right₀ hb (by dsimp [C]; omega)
  change ¬∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool) (b : Bool) (v : ZMod N → ℝ),
    T N s r v → (𝔼 u, ((if b then 1+(fun u : ZMod N => (1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2) u*(f u/a-1) else 1)-(1+ε))*v u) ≤ exp (-r) at bad
  push_neg at bad
  obtain ⟨c,t,b,v,hv,hbad⟩ := bad
  let φ := (fun u : ZMod N => (1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2)
  have hφ (u) : φ u ∈ Icc 0 1 := by
    have hn : ‖c u‖ = 1 := AddChar.norm_apply c u
    have hr := Complex.abs_re_le_norm (c u)
    have hi := Complex.abs_im_le_norm (c u)
    rw [hn] at hr hi
    obtain ⟨ha,hb⟩ := abs_le.mp hr
    obtain ⟨hc,hd⟩ := abs_le.mp hi
    rcases t with ⟨_ | _,_ | _⟩ <;> constructor <;> dsimp [φ] <;> linarith
  obtain ⟨hbound,positive⟩ := score N f φ v a ε r p b (fun u => (hf u).2) hφ
    (nonneg N s r v hv) he.1 ha hbad
  have hvr := laws.2.1 N s r q v (by linarith) hv
  obtain ⟨d,g,hg,hgscore⟩ := convert N q hq v hvr c t (fun u => f u-(1+ε)*a)
    ((exp_le_exp.mpr (neg_le_neg hrp)).trans positive)
  obtain ⟨wt,P,ψ,L,hm,hw,hP,hψ,hs,hl,hc,eval⟩ := hg
  exact ⟨hbound,d,g,⟨wt,P,ψ,L,hm,hw,hP,hψ,hs,hl,hc.trans hcost,eval⟩,
    (exp_le_exp.mpr (neg_le_neg hcost)).trans hgscore⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
