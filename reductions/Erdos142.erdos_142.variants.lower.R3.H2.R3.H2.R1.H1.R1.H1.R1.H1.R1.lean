import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Prime subintervals for maximizing progression-free sets. The selected-level
prime rule acts on indicators and uses the density of the original interval.
OpenAI Progressions 3344da59991e, adapted by Thomas Fredrickson with Codex. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R1
open Erdos142 Real Filter MvPolynomial
open scoped BigOperators NNReal
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- The amplified correlation at one selected level, tested on prime intervals. -/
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
  ∃ A K B D T : ℝ, 1 < A ∧ 2 ≤ K ∧ 0 < B ∧ 0 < D ∧ ∀ p > T,
  let t := 1/(4*log K)
  let β := 1-t*log 2/2
  ∃ x : ℝ, 2 ≤ x ∧ p ≤ x ∧ log ((2+x)^2) ≤ D*p^(1/4:ℝ)*log (2+p) ∧
    (∀ N : ℕ, 1 < N → p^β+log 2 ≤ log (log N) → exp ((2+x)^2) ≤ N) ∧
    ∀ (P : ℕ) (S : Finset ℕ), P.Prime → exp x ≤ P →
    (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < P ∧ u+j*v ∈ S) →
    exp (-p) ≤ 𝔼 i : Fin P, (if i.val ∈ S then (1:ℝ) else 0) →
    ∃ (d M u v : ℕ) (g : ℕ → ℝ), patch d x g ∧ 0 < v ∧ (∀ i < M, u+v*i < P) ∧
    exp (-x)*P ≤ M ∧ log (d+1 : ℝ) ≤ B*log (2+p) ∧
    exp (-x) ≤ 𝔼 i : Fin M, ((if u+v*i.val ∈ S then 1 else 0) -
      A^(2^⌊t*log p⌋₊)*exp (-p))*g i.val

/-- A full prime block with half the original density and the length budget
needed to carry a correlated subprogression back into the original interval. -/
def H2 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (x a : ℝ), S ⊆ Finset.Icc 1 N → 2 ≤ x →
  exp (-x) ≤ a → exp ((2+x)^2) ≤ N → 2*a ≤ (S.card : ℝ)/N →
  ∃ P m : ℕ, P.Prime ∧ exp x ≤ P ∧ (m+1)*P ≤ N ∧
    exp (-((2+x)^2))*N ≤ exp (-x)*P ∧
    a ≤ 𝔼 i : Fin P, (if m*P+i.val+1 ∈ S then (1:ℝ) else 0)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro prime block k hk patch
  obtain ⟨A,K,B,D,T,hA,hK,hB,hD,source⟩ := prime k hk
  refine ⟨A,K,B,D,max T 2,hA,hK,hB,hD,?_⟩
  intro N α p t β hN hr ht hinv
  obtain ⟨S,hsub,hfree,hcard⟩ := exists_maximizer (show 1 < k by omega) N
  have hno := (apFree_iff (by omega)).mp hfree
  refine ⟨S,hsub,hcard.symm,hno,?_⟩
  have hp : 2 < p := (le_max_right _ _).trans_lt ht
  have hid : exp (-p) = α/2 := by
    have hlt : 2 < log (2*N/(r k N:ℝ)) := (lt_max_iff.mp hp).resolve_left (lt_irrefl _)
    change exp (-max 2 (log (2*N/(r k N:ℝ)))) = ((r k N:ℝ)/N)/2
    rw [max_eq_right hlt.le,Real.exp_neg,Real.exp_log (by positivity)]
    field_simp
  obtain ⟨x,hx,hpx,hlog,hsize,cert⟩ := source p ((le_max_left _ _).trans_lt ht)
  obtain ⟨P,m,hP,hPx,hin,hlen,hden⟩ := block N S x (exp (-p)) hsub hx
    (exp_le_exp.mpr (neg_le_neg hpx)) (hsize N hN hinv)
    (by rw [hid, ← hcard]; dsimp [α]; linarith)
  let V := (Finset.range P).filter (fun i => m*P+i+1 ∈ S)
  have hm (i : ℕ) (hi : i < P) : m*P+i < N := by
    rw [Nat.add_mul,Nat.one_mul] at hin
    omega
  have hV : ¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < P ∧ u+j*v ∈ V := by
    rintro ⟨u,v,hv,h⟩
    refine hno ⟨m*P+u+1,v,hv,fun j hj => ?_⟩
    have hmem := (Finset.mem_filter.mp (h j hj).2).2
    have he : m*P+u+1+j*v = m*P+(u+j*v)+1 := by omega
    rw [he]
    exact hmem
  have hVden : exp (-p) ≤ 𝔼 i : Fin P, (if i.val ∈ V then (1:ℝ) else 0) := by
    simpa only [V,Finset.mem_filter,Finset.mem_range,Fin.is_lt,true_and] using hden
  obtain ⟨d,M,u,v,g,hpat,hv,hi,hM,hd,hs⟩ := cert P V hP hPx hV hVden
  let U := (2+x)^2
  have hcost : x ≤ U := by dsimp [U]; nlinarith [sq_nonneg x]
  obtain ⟨w,Q,φ,L,hw,hiw,hQ,hφ,hsup,hLip,hL,hg⟩ := hpat
  refine ⟨d,M,m*P+u,v,U,g,⟨w,Q,φ,L,hw,hiw,hQ,hφ,hsup,hLip,hL.trans (exp_le_exp.mpr hcost),hg⟩,hv,?_,?_,?_,hd,hlog,?_⟩
  · intro i hiM
    simpa only [Nat.add_assoc] using hm _ (hi i hiM)
  · dsimp [U]; nlinarith [sq_nonneg x]
  · have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h := log_le_log (mul_pos (exp_pos _) hN') (hlen.trans hM)
    rw [log_mul (exp_pos _).ne' hN'.ne',log_exp] at h
    linarith only [h]
  · apply (exp_le_exp.mpr (neg_le_neg hcost)).trans (hs.trans ?_)
    apply Finset.expect_le_expect
    intro i _
    have hmem : u+v*i.val ∈ V ↔ m*P+u+v*i.val+1 ∈ S := by
      simp only [V,Finset.mem_filter,Finset.mem_range,hi i.val i.isLt,true_and,Nat.add_assoc]
    rw [if_congr hmem rfl rfl,hid]
    apply le_of_eq
    ring

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R1
