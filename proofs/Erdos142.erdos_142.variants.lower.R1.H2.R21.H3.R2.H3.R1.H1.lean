import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1
import Mathlib

namespace AgE

open Real

lemma gstep {α β : Type*} (S : Finset β) (hS : S.Nonempty) (U : Finset α) (cov : β → α → Prop)
    [∀ b, DecidablePred (cov b)] [∀ u, DecidablePred (fun b => cov b u)] (m : ℕ)
    (h : ∀ u ∈ U, m ≤ (S.filter (fun b => cov b u)).card) :
    ∃ s ∈ S, U.card * m ≤ S.card * (U.filter (cov s)).card := by
  have hsum : U.card * m ≤ ∑ s ∈ S, (U.filter (cov s)).card := by
    have e : ∑ s ∈ S, (U.filter (cov s)).card = ∑ u ∈ U, (S.filter (fun b => cov b u)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [e]
    have := Finset.card_nsmul_le_sum U _ m h
    simpa [smul_eq_mul] using this
  by_contra hne
  push Not at hne
  have hlt : ∑ s ∈ S, S.card * (U.filter (cov s)).card < ∑ s ∈ S, U.card * m :=
    Finset.sum_lt_sum_of_nonempty hS hne
  rw [Finset.sum_const, ← Finset.mul_sum, smul_eq_mul] at hlt
  have := Nat.mul_le_mul_left S.card hsum
  omega

open Classical in
lemma greedy {α β : Type*} (S : Finset β) (hS : S.Nonempty) (U : Finset α)
    (cov : β → α → Prop) (m : ℕ) (hm : m ≤ S.card)
    (h : ∀ u ∈ U, m ≤ (S.filter (fun b => cov b u)).card) (r : ℕ) :
    ∃ b : Fin r → β, ∀ V : Finset α, (∀ u, u ∈ V ↔ u ∈ U ∧ ¬ ∃ j, cov (b j) u) →
      (V.card : ℝ) ≤ U.card * (1 - m / S.card) ^ r := by
  classical
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hρ : (m : ℝ) / S.card ≤ 1 := by
    rw [div_le_one hSpos]; exact_mod_cast hm
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun V hV => ?_⟩
    simp only [pow_zero, mul_one]
    exact_mod_cast Finset.card_le_card (fun u hu => ((hV u).mp hu).1)
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih
    set W := U.filter (fun u => ¬ ∃ j, cov (b j) u) with hW
    have hWb := hb W (fun u => by simp [W])
    obtain ⟨s, -, hs⟩ := gstep S hS W cov m
      (fun u hu => h u (Finset.filter_subset _ _ hu))
    refine ⟨Fin.cons s b, fun V hV => ?_⟩
    have key : V = W.filter (fun u => ¬ cov s u) := by
      ext u
      rw [hV u]
      simp only [W, Finset.mem_filter, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [key]
    have hsplit := Finset.card_filter_add_card_filter_not (s := W) (cov s)
    set c := (W.filter (cov s)).card
    set c' := (W.filter (fun u => ¬ cov s u)).card
    have h1 : (W.card : ℝ) * m ≤ S.card * c := by exact_mod_cast hs
    have h2 : (c : ℝ) + c' = W.card := by exact_mod_cast hsplit
    have h3 : (W.card : ℝ) * (m / S.card) ≤ c := by
      rw [← mul_div_assoc, div_le_iff₀ hSpos]; linarith
    calc (c' : ℝ) ≤ W.card * (1 - m / S.card) := by linarith
      _ ≤ U.card * (1 - m / S.card) ^ r * (1 - m / S.card) :=
          mul_le_mul_of_nonneg_right hWb (by linarith)
      _ = _ := by ring

lemma ebound (N ρ : ℝ) (r : ℕ) (hN : 0 ≤ N) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    N * (1 - ρ) ^ r ≤ N * Real.exp (-(ρ * r)) := by
  apply mul_le_mul_of_nonneg_left _ hN
  calc (1 - ρ) ^ r ≤ (Real.exp (-ρ)) ^ r :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-ρ)]) r
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

lemma emptyof {α : Type*} (V : Finset α) (h : (V.card : ℝ) < 1) : V = ∅ := by
  have : V.card < 1 := by exact_mod_cast h
  exact Finset.card_eq_zero.mp (by omega)

lemma solA : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1.H1 := by
  intro P r _ A hPA
  classical
  have hP : 0 < P := (Fact.out : P.Prime).pos
  have : NeZero P := ⟨hP.ne'⟩
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hcard : (Finset.univ : Finset (ZMod P)).card = P := by
    rw [Finset.card_univ, ZMod.card]
  obtain ⟨b, hb⟩ := greedy (Finset.univ : Finset (ZMod P)) Finset.univ_nonempty Finset.univ
    (fun s x => x + s ∈ A) A.card (by rw [hcard]; simpa [ZMod.card] using A.card_le_univ)
    (fun u _ => by
      have hinj : Function.Injective (fun a : ZMod P => a - u) := sub_left_injective
      rw [← Finset.card_image_of_injective A hinj]
      apply Finset.card_le_card
      intro s hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      simpa using ha) r
  refine ⟨b, fun x => ?_⟩
  by_contra hx
  set V := (Finset.univ : Finset (ZMod P)).filter (fun u => ¬ ∃ j, u + b j ∈ A)
  have hV := hb V (fun u => by simp [V])
  rw [hcard] at hV
  have hA : (A.card : ℝ) ≤ P := by
    have := A.card_le_univ; rw [ZMod.card] at this; exact_mod_cast this
  have hb2 := ebound (P : ℝ) (A.card / P) r hPr.le (by positivity)
    (by rw [div_le_one hPr]; exact hA)
  have hlt : (P : ℝ) * Real.exp (-((A.card / P : ℝ) * r)) < 1 := by
    have hlog : Real.log P < (A.card / P : ℝ) * r := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hPr]; linarith
    calc (P : ℝ) * Real.exp (-((A.card / P : ℝ) * r)) < P * Real.exp (-Real.log P) := by
          gcongr
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hPr]; field_simp
  have h0 := emptyof V (by linarith)
  have : x ∈ V := by simp [V]; simpa using hx
  simp [h0] at this

end AgE

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1.H1 := AgE.solA
