import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Correlated patches for one maximizing set at the manuscript dimension.
H1 is the interval consequence of OpenAI's relative power and its iterated
absolute rules at (s+1)(s+3). H2 pays for the rank, the final cost and the
discount at the selected level. The proof chooses a maximizer and changes its
coordinates from [1,N] to [0,N). Source: OpenAI Progressions, 3344da59991e.
Registry port and specialization by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2
open Real Filter MvPolynomial Erdos142
open scoped BigOperators NNReal
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- The interval patch available at a low-density level. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
  let s := k-2
  let n₀ := (s+1)*(s+3)
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∃ (C E : ℕ) (κ H : ℝ), 1 ≤ C ∧ 2 ≤ E ∧ 0 < κ ∧ κ < 1 ∧ 1 < H ∧ 1 ≤ κ^2*H ∧
  ∀ (p : ℝ) (j N : ℕ) (V : Finset ℕ), 2 ≤ p → (n₀ : ℝ) ≤ p → 1 < N →
    V.Nonempty → V ⊆ Finset.range N → V.card = r k N →
    (¬ ∃ a q : ℕ, 0 < q ∧ ∀ i < k, a+i*q ∈ V) →
    let α := (V.card : ℝ)/N
    let G := κ⁻¹*(κ*H)^(2^j)
    let x := Nat.rec ((2+p)^(C+1)) (fun _ y => (2+y)^(E+1)) j
    let U := (2+x)^E
    exp (-p) = α/2 → G^2*exp (-p) ≤ 1 → exp U ≤ N →
    ∃ (d M a q : ℕ) (g : ℕ → ℝ), patch d U g ∧ 0 < q ∧ (∀ i < M, a+q*i < N) ∧
      d ≤ (s+1)^j*⌊(p+2)^C⌋₊ ∧ log N-U ≤ log M ∧
      exp (-U) ≤ 𝔼 i : Fin M, ((if a+q*i.val ∈ V then 1 else 0) - (κ*H)^(2^j)/2*α)*g i.val

/-- Quantitative estimates at the selected level. -/
def H2 : Prop :=
  ∀ (b C E : ℕ) (κ H : ℝ), 1 ≤ b → 1 ≤ C → 2 ≤ E → 0 < κ → κ < 1 → 1 < H → 1 ≤ κ^2*H →
  let K : ℝ := (E+1 : ℕ)
  let t := 1/(4*log K)
  let β := 1-t*log 2/2
  ∃ B D T : ℝ, 0 < B ∧ 0 < D ∧ ∀ p > T,
    let j := ⌊t*log p⌋₊
    let G := κ⁻¹*(κ*H)^(2^j)
    let x := Nat.rec ((2+p)^(C+1)) (fun _ y => (2+y)^(E+1)) j
    let U := (2+x)^E
    G^2*exp (-p) ≤ 1 ∧ 1 ≤ U ∧ log U ≤ D*p^(1/4:ℝ)*log (2+p) ∧
    (∀ d ≤ b^j*⌊(p+2)^C⌋₊, log ((d:ℝ)+1) ≤ B*log (2+p)) ∧
    ∀ N : ℕ, 1 < N → p^β+log 2 ≤ log (log N) → exp U ≤ N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro raw schedule k hk patch
  let s := k-2
  let n₀ := (s+1)*(s+3)
  obtain ⟨C,E,κ,H,hC,hE,hκ,hκ1,hH,hκH,raw⟩ := raw k hk
  let K : ℝ := (E+1 : ℕ)
  have hK : 2 ≤ K := by dsimp [K]; exact_mod_cast (show 2 ≤ E+1 by omega)
  have hA : 1 < κ*H := by
    have hh := mul_lt_mul_of_pos_right hκ1 (mul_pos hκ (by linarith : 0 < H))
    nlinarith
  obtain ⟨B,D,T,hB,hD,hsched⟩ := schedule (s+1) C E κ H (by omega) hC hE hκ hκ1 hH hκH
  refine ⟨κ*H,K,B,D,max (max 2 n₀) T,hA,hK,hB,hD,?_⟩
  intro N α p t β hN hr hlarge hbudget
  have hp : 2 < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hlarge
  have hn : (n₀ : ℝ) ≤ p := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hlarge.le
  obtain ⟨hl,hU,hcost,hrank,hsize⟩ := hsched p (lt_of_le_of_lt (le_max_right _ _) hlarge)
  obtain ⟨S,hS,hfree,he⟩ := exists_maximizer (show 1 < k by omega) N
  have hf := (apFree_iff (show 1 < k by omega)).mp hfree
  let V := (Finset.range N).filter fun i => i+1 ∈ S
  have hc : V.card = S.card := by
    apply Finset.card_bij (fun i _ => i+1)
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij; omega
    · intro y hy
      obtain ⟨hy₁,hyN⟩ := Finset.mem_Icc.mp (hS hy)
      exact ⟨y-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa [Nat.sub_add_cancel hy₁] using hy⟩, by omega⟩
  have hcard := hc.trans he.symm
  have hV : ¬ ∃ a q : ℕ, 0 < q ∧ ∀ i < k, a+i*q ∈ V := by
    rintro ⟨a,q,hq,hw⟩
    exact hf ⟨a+1,q,hq,fun i hi => by
      change a+1+i*q ∈ S
      simpa only [Nat.add_right_comm] using (Finset.mem_filter.mp (hw i hi)).2⟩
  have hα : exp (-p) = ((V.card : ℝ)/N)/2 := by
    have hh : p = log (2*N/(r k N : ℝ)) := by
      apply max_eq_right
      by_contra! h
      have heq : p = 2 := max_eq_left h.le
      linarith
    rw [hh,exp_neg,exp_log (by positivity),hcard]
    field_simp
  obtain ⟨d,M,a,q,g,cert,hq,hin,hd,hlen,hscore⟩ := raw p ⌊t*log p⌋₊ N V
    hp.le hn hN (Finset.card_pos.mp (hcard ▸ hr)) (Finset.filter_subset _ _) hcard hV
    hα hl (hsize N hN hbudget)
  refine ⟨S,hS,he.symm,hf,d,M,a,q,_,g,cert,hq,hin,hU,hlen,hrank d hd,hcost,?_⟩
  apply hscore.trans_eq
  apply Finset.expect_congr rfl
  intro i _
  have hmem : a+q*i.val ∈ V ↔ a+q*i.val+1 ∈ S := by
    simp only [V,Finset.mem_filter,Finset.mem_range,hin i.val i.isLt,true_and]
  simp only [hmem,hcard,α]

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2
