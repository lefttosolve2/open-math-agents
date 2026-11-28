import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1
import Mathlib

/-! Correlated polynomial patches on extremal sets of length at least five.
Only one maximizing set needs a certificate at each eligible length. The affine
reset is the published polynomial restriction from OpenAI Progressions 3344da59991e,
adapted by Thomas Fredrickson with Codex from the pointwise branch. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1
open Erdos142 Real Filter MvPolynomial
open scoped BigOperators NNReal
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- A maximizing set admitting the correlated patch. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → 
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∃ A K B D T : ℝ, 1 < A ∧ 2 ≤ K ∧ 0 < B ∧ 0 < D ∧
  ∀ N : ℕ, 
  let α := (r k N : ℝ) / N
  let p := max 2 (log (2*N/(r k N : ℝ)))
  let t := 1/(4*log K)
  let β := 1-t*log 2/2
  1 < N → 0 < r k N → T < p → p^β + log 2 ≤ log (log N) →
  ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = r k N ∧
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S) ∧ ∃ (d M a q : ℕ) (U : ℝ) (g : ℕ → ℝ), patch d U g ∧ 0 < q ∧
    (∀ i < M, a+q*i < N) ∧ 1 ≤ U ∧ log N-U ≤ log M ∧
    log (d+1 : ℝ) ≤ B*log (2+p) ∧ log U ≤ D*p^(1/4 : ℝ)*log (2+p) ∧
    exp (-U) ≤ 𝔼 i : Fin M, ((if a+q*i.val+1 ∈ S then 1 else 0) -
      A^(2^⌊t*log p⌋₊)/2*α) * g i.val

/-- Reset an available patch on a maximizing set to an affine density increment. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → 
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∀ A K B D : ℝ, 1 < A → 2 ≤ K → 0 < B → 0 < D →
  ∃ T Cmin : ℝ, ∀ (N : ℕ) (S : Finset ℕ), 
  let α := (S.card : ℝ) / N
  let p := max 2 (log (2*N/(S.card : ℝ)))
  let t := 1/(4*log K)
  let β := 1-t*log 2/2
  1 < N → S.card = r k N → S.Nonempty → S ⊆ Finset.Icc 1 N →
  (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S) → T < p →
  ∀ C ≥ Cmin, p^β+C ≤ log (log N) → (∃ (d M a q : ℕ) (U : ℝ) (g : ℕ → ℝ), patch d U g ∧ 0 < q ∧
    (∀ i < M, a+q*i < N) ∧ 1 ≤ U ∧ log N-U ≤ log M ∧
    log (d+1 : ℝ) ≤ B*log (2+p) ∧ log U ≤ D*p^(1/4 : ℝ)*log (2+p) ∧
    exp (-U) ≤ 𝔼 i : Fin M, ((if a+q*i.val+1 ∈ S then 1 else 0) -
      A^(2^⌊t*log p⌋₊)/2*α) * g i.val) →
  ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
    (∀ i ∈ Finset.Icc 1 M, a+(i-1)*q ∈ Finset.Icc 1 N) ∧
    let V := (Finset.Icc 1 M).filter (fun i => a+(i-1)*q ∈ S)
    let p' := max 2 (log (2*M/(V.card : ℝ)))
    0 < V.card ∧ p'+1 ≤ p ∧ p'^β+C ≤ log (log M)

lemma progression_preimage_free {k a q M : ℕ} {S : Finset ℕ}
    (hk : 4 ≤ k) (hq : 0 < q)
    (hfree : ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k, b + i * d ∈ S) :
    ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k,
      b + i * d ∈ (Finset.Icc 1 M).filter (fun j ↦ a + (j - 1) * q ∈ S) := by
  rintro ⟨b, d, hd, hAP⟩
  have hbase : b ∈ Finset.Icc 1 M := by
    simpa only [zero_mul, add_zero] using (Finset.mem_filter.mp (hAP 0 (by omega))).1
  have hb : 1 ≤ b := (Finset.mem_Icc.mp hbase).1
  refine hfree ⟨a + (b - 1) * q, d * q, Nat.mul_pos hd hq, fun i hi ↦ ?_⟩
  have hmem := (Finset.mem_filter.mp (hAP i hi)).2
  have he : b + i * d - 1 = b - 1 + i * d := by omega
  rw [he] at hmem
  simpa only [add_mul, Nat.add_assoc, Nat.mul_assoc] using hmem


theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1.H1 := by
  intro hsource hreset k hk
  obtain ⟨G,K,B,D,Ts,hG,hK,hB,hD,source⟩ := hsource k hk
  obtain ⟨Tr,Cr,reset⟩ := hreset k hk G K B D hG hK hB hD
  let β := 1 - 1/(4*log K)*log 2/2
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hKlog : log 2 ≤ log K := log_le_log (by norm_num) hK
  have hKpos : 0 < log K := hl.trans_le hKlog
  have hfrac : 0 < 1/(4*log K)*log 2 := by positivity
  have hupper : 1/(4*log K)*log 2 ≤ 1 := by
    rw [one_div,inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hb : 0 < β := by dsimp [β]; linarith
  have hlt : β < 1 := by dsimp [β]; linarith
  refine ⟨1,β,max Ts Tr,max Cr (log 2),by norm_num,hb,hlt,?_⟩
  intro R hR
  dsimp only
  intro N hN hr ht hI
  let p := max 2 (log (2*(N:ℝ)/(r k N : ℝ)))
  have ht' : max Ts Tr < p := by simpa only [p,div_div_eq_mul_div] using ht
  have hi : p^β + R ≤ log (log N) := by simpa only [p,one_mul,div_div_eq_mul_div] using hI
  obtain ⟨S,hS,hcard,hno,cert⟩ := source N hN hr ((le_max_left _ _).trans_lt ht')
    ((add_le_add_right ((le_max_right _ _).trans hR) _).trans hi)
  obtain ⟨a,q,M,hq,hM,_,hU,hdrop,hI'⟩ := reset N S hN hcard
    (Finset.card_pos.mp (hcard.symm ▸ hr)) hS hno
    (by simpa only [hcard] using (le_max_right _ _).trans_lt ht') R ((le_max_left _ _).trans hR)
    (by simpa only [hcard] using hi) (by simpa only [hcard] using cert)
  let U := (Finset.Icc 1 M).filter fun i => a+(i-1)*q ∈ S
  have hUS : U ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
  have hUm : U.card ≤ r k M := card_le_r hUS ((apFree_iff (by omega)).mpr
    (progression_preimage_free (by omega) hq hno))
  have hu : (0:ℝ) < U.card := by exact_mod_cast hU
  have hd : (U.card : ℝ) ≤ r k M := by exact_mod_cast hUm
  have hM' : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hrr := hu.trans_le hd
  have hp : max 2 (log (2*(M:ℝ)/(r k M : ℝ))) ≤ max 2 (log (2*(M:ℝ)/U.card)) := by
    apply max_le_max_left
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hu hd
  refine ⟨M,hM,(show 0 < U.card from hU).trans_le hUm,?_,?_⟩
  · change max 2 (log (2*(M:ℝ)/U.card)) + 1 ≤ max 2 (log (2*(N:ℝ)/S.card)) at hdrop
    rw [hcard] at hdrop
    simp only [div_div_eq_mul_div]
    linarith only [hp,hdrop]
  · simp only [div_div_eq_mul_div,one_mul]
    apply le_trans _ hI'
    gcongr

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1
