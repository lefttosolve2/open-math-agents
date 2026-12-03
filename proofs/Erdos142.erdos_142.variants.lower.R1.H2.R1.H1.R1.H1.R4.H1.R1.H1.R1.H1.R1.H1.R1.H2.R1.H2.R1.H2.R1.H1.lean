import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Fin


namespace GridTransfer19

lemma power_chord (k : ℕ) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) :
    (1 + e) ^ k ≤ 1 + ((2 : ℝ) ^ k - 1) * e := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htwo : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hquad : e ^ 2 ≤ e := by nlinarith
    have hprod := mul_nonneg (sub_nonneg.mpr htwo) (sub_nonneg.mpr hquad)
    calc
      (1 + e) ^ (k + 1) = (1 + e) ^ k * (1 + e) := pow_succ _ _
      _ ≤ (1 + ((2 : ℝ) ^ k - 1) * e) * (1 + e) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ 1 + ((2 : ℝ) ^ (k + 1) - 1) * e := by
        rw [pow_succ]
        nlinarith only [hprod]

lemma power_gap {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    ∀ m : ℕ, 1 ≤ m → x ^ m + (y - x) ≤ y ^ m := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro hm
    cases m with
    | zero => simp
    | succ m =>
      have hi := ih (by omega)
      have hxp : 1 ≤ x ^ (m + 1) := one_le_pow₀ hx
      have hy : 1 ≤ y := hx.trans hxy
      have hmul := mul_le_mul_of_nonneg_right hi (show 0 ≤ y by linarith)
      have hnon := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxp)
      change x ^ (m + 1) * x + (y - x) ≤ y ^ (m + 1) * y
      nlinarith

lemma uniform_constants (k : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ (e : ℝ) (L : ℕ), 0 < e ∧ e < 1 ∧ 2 ≤ L ∧
      ∀ m : ℕ, 1 ≤ m → ((1 + e) ^ k) ^ m + Real.exp (-(L : ℝ)) ≤
        (1 + d) ^ m := by
  let u : ℝ := 2 ^ k
  have hu : 0 < u := by dsimp [u]; positivity
  let e := min (1 / 2 : ℝ) (d / (4 * u))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have heu : u * e ≤ d / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * u by positivity)).mp (min_le_right (1/2 : ℝ) (d/(4*u)))
    change e * (4 * u) ≤ d at h
    nlinarith
  have hb : (1 + e) ^ k ≤ 1 + d / 4 := by
    have h := power_chord k he.le he1.le
    change (1 + e) ^ k ≤ 1 + (u - 1) * e at h
    nlinarith
  obtain ⟨L, hL⟩ := exists_nat_gt (max (2 : ℝ) (-Real.log (d / 4)))
  have hLn : 2 ≤ L := by
    have h : (2 : ℝ) < L := lt_of_le_of_lt (le_max_left _ _) hL
    exact_mod_cast h.le
  have herr : Real.exp (-(L : ℝ)) ≤ d / 4 := by
    rw [← Real.exp_log (show 0 < d / 4 by positivity)]
    apply Real.exp_le_exp.mpr
    have h := lt_of_le_of_lt (le_max_right _ _) hL
    linarith
  refine ⟨e, L, he, he1, hLn, ?_⟩
  intro m hm
  have hbase : 1 ≤ (1 + e) ^ k := one_le_pow₀ (by linarith)
  have hle : (1 + e) ^ k ≤ 1 + d := by linarith
  have hgap := power_gap hbase hle m hm
  linarith

end GridTransfer19



/-! Reuses u1's independently written rectangular-grid proof from the identical sibling step.
Parent port: @LordMike; original registry specialization and R3: @mucoucah.
See the PR body for exact canonical source credits. -/

open scoped BigOperators
open Finset

namespace GridTransfer19

def axisWidths (l q r : ℕ) : Fin (l + 1) → ℕ := Fin.cons r (fun _ => q)

lemma expect_product_type {A B : Type*} [Fintype A] [Fintype B]
    (f : A × B → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, f (a, b) := by
  classical
  simpa only [univ_product_univ] using (Finset.expect_product univ univ f)

lemma expect_cons {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, Fintype (A i)]
    (f : (∀ i, A i) → ℝ) :
    (𝔼 z, f z) = 𝔼 u : A 0, 𝔼 v : (∀ i : Fin n, A i.succ), f (Fin.cons u v) := by
  classical
  calc
    (𝔼 z, f z) = 𝔼 p : A 0 × (∀ i : Fin n, A i.succ), f (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv A) _ _ (fun _ => rfl)).symm
    _ = _ := expect_product_type (fun p => f (Fin.cons p.1 p.2))

lemma prod_cons {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, Fintype (A i)]
    (f : (∀ i, A i) → ℝ) :
    (∏ z, f z) = ∏ u : A 0, ∏ v : (∀ i : Fin n, A i.succ), f (Fin.cons u v) := by
  classical
  calc
    (∏ z, f z) = ∏ p : A 0 × (∀ i : Fin n, A i.succ), f (Fin.cons p.1 p.2) :=
      (Fintype.prod_equiv (Fin.consEquiv A) _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.prod_prod_type _

lemma expect_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    (𝔼 a, 𝔼 b, f a b) = 𝔼 b, 𝔼 a, f a b := by
  exact Finset.expect_comm univ univ f


lemma masked_grid_split (l q r : ℕ) (G : Type*) [AddCommMonoid G] [Fintype G]
    (F : G → ℝ) (e : (Fin l → Fin q) → Bool) :
    (𝔼 z : (i : Fin (l + 1)) → Fin (axisWidths l q r i) → G,
      ∏ b : (i : Fin (l + 1)) → Fin (axisWidths l q r i),
        if e (fun i => b i.succ) then F (∑ i : Fin (l + 1), z i (b i)) else 1) =
    𝔼 z : Fin l → Fin q → G, 𝔼 u : Fin r → G,
      ∏ j : Fin r, ∏ b : Fin l → Fin q,
        if e b then F (u j + ∑ i : Fin l, z i (b i)) else 1 := by
  classical
  rw [expect_cons]
  change (𝔼 u : Fin r → G, 𝔼 z : Fin l → Fin q → G, _) = _
  rw [expect_comm]
  apply Finset.expect_congr rfl
  intro z _
  apply Finset.expect_congr rfl
  intro u _
  rw [prod_cons]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro b _
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

end GridTransfer19



open scoped BigOperators

namespace GridTransfer19

lemma expect_scale (l q N : ℕ) [NeZero N] (C : Fin l → ZMod N)
    (hC : ∀ j, IsUnit (C j)) (H : (Fin l → Fin q → ZMod N) → ℝ) :
    (𝔼 z : Fin l → Fin q → ZMod N, H (fun j t => C j * z j t)) = 𝔼 z : Fin l → Fin q → ZMod N, H z := by
  classical
  let E : (Fin l → Fin q → ZMod N) ≃ (Fin l → Fin q → ZMod N) :=
    Equiv.piCongrRight fun j => Equiv.piCongrRight fun _ => (hC j).unit.mulLeft
  have hE (z : Fin l → Fin q → ZMod N) : E z = fun j t => C j * z j t := by
    funext j t
    change ((hC j).unit : ZMod N) * z j t = C j * z j t
    rw [(hC j).unit_spec]
  have h := Fintype.expect_equiv E (fun z => H (E z)) H (fun _ => rfl)
  simpa only [hE] using h

end GridTransfer19



open scoped BigOperators
open Finset

namespace GridAxes19

lemma expect_product_type {A B : Type*} [Fintype A] [Fintype B]
    (f : A × B → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, f (a, b) := by
  simpa only [univ_product_univ] using (Finset.expect_product univ univ f)

lemma expect_fun_one {G : Type*} [Fintype G] (f : G → ℝ) :
    (𝔼 u : Fin 1 → G, f (u 0)) = 𝔼 u : G, f u := by
  exact Fintype.expect_equiv (Equiv.funUnique (Fin 1) G) _ _ (fun _ => rfl)

lemma expect_fun_two {G : Type*} [Fintype G] (f : G → G → ℝ) :
    (𝔼 u : Fin 2 → G, f (u 0) (u 1)) = 𝔼 u : G, 𝔼 w : G, f u w := by
  calc
    (𝔼 u : Fin 2 → G, f (u 0) (u 1)) = 𝔼 p : G × G, f p.1 p.2 :=
      Fintype.expect_equiv (piFinTwoEquiv (fun _ : Fin 2 => G)) _ _ (fun _ => rfl)
    _ = _ := expect_product_type (fun p => f p.1 p.2)

lemma paired_product {B : Type*} [Fintype B] (e : B → Bool) (f : Fin 2 → B → ℝ) :
    (∏ j : Fin 2, ∏ b : B, if e b then f j b else 1) =
      ∏ b : B, if e b then f 0 b * f 1 b else 1 := by
  classical
  rw [Fin.prod_univ_two, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro b _
  cases h : e b <;> simp [h]

end GridAxes19


namespace GridTransfer19

lemma full_private_target : ∀ k : ℕ, 4 ≤ k → ∀ δ : ℝ, 0 < δ →
  ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ ε < 1 ∧ 2 ≤ L ∧
  ∀ (p B : ℝ), 2 ≤ p → 1 ≤ B → ∀ (N : ℕ) [NeZero N] (F : ZMod N → ℝ),
  (∀ j : ℕ, 1 ≤ j → j ≤ k-1 → ∀ d : Fin j → ℕ,
    (∀ i, 1 ≤ d i ∧ (d i : ℝ) ≤ B*p) →
    ∀ e : ((i : Fin j) → Fin (d i)) → Bool,
      (𝔼 z : (i : Fin j) → Fin (d i) → ZMod N,
        ∏ b : (i : Fin j) → Fin (d i), if e b then F (∑ i, z i (b i)) else 1)
      ≤ ((1+ε)^k)^(∏ i, d i) + Real.exp (-(L:ℝ))) →
  ∀ l ≤ k-2, ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ B*p →
  ∀ (v : Fin l → ZMod N) (a : ZMod N), (∀ j, IsUnit (a-v j)) →
    let zsum := fun (z : Fin l → Fin q → ZMod N) (b : Fin l → Fin q) =>
      ∑ j, (a-v j)*z j (b j)
    (𝔼 z, 𝔼 u, ∏ b, F (u + zsum z b)) ≤ (1+δ)^(q^l) ∧
    ∀ e : (Fin l → Fin q) → Bool,
      (𝔼 z, 𝔼 u, 𝔼 w, ∏ b,
        if e b then F (u+zsum z b)*F (w+zsum z b) else 1)
        ≤ (1+δ)^(2*q^l) := by
  classical
  intro k hk δ hδ
  obtain ⟨ε, L, hε, hε1, hL, hconst⟩ := uniform_constants k δ hδ
  refine ⟨ε, L, hε, hε1, hL, ?_⟩
  intro p B hp hB N _ F hgrid l hl q hq hqB v a hv
  let C : Fin l → ZMod N := fun j => a - v j
  have hBp : (2 : ℝ) ≤ B * p := by
    have h := mul_le_mul_of_nonneg_right hB (show 0 ≤ p by linarith)
    linarith
  have lifted (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2)
      (mask : (Fin l → Fin q) → Bool) :
      (𝔼 z : Fin l → Fin q → ZMod N, 𝔼 u : Fin r → ZMod N,
        ∏ j : Fin r, ∏ b : Fin l → Fin q,
          if mask b then F (u j + ∑ i, C i * z i (b i)) else 1) ≤
      ((1 + ε) ^ k) ^ (r * q ^ l) + Real.exp (-(L : ℝ)) := by
    let d : Fin (l + 1) → ℕ := axisWidths l q r
    have hd : ∀ i, 1 ≤ d i ∧ (d i : ℝ) ≤ B * p := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change 1 ≤ r ∧ (r : ℝ) ≤ B * p
        refine ⟨hr, ?_⟩
        have hreal : (r : ℝ) ≤ 2 := by exact_mod_cast hr2
        exact hreal.trans hBp
      · change 1 ≤ q ∧ (q : ℝ) ≤ B * p
        exact ⟨hq, hqB⟩
    have h := hgrid (l + 1) (by omega) (by omega) d hd
      (fun b => mask (fun i => b i.succ))
    have hsplit := masked_grid_split l q r (ZMod N) F mask
    change (𝔼 z : (i : Fin (l + 1)) → Fin (axisWidths l q r i) → ZMod N,
      ∏ b : (i : Fin (l + 1)) → Fin (axisWidths l q r i),
        if mask (fun i => b i.succ) then F (∑ i, z i (b i)) else 1) ≤ _ at h
    rw [hsplit] at h
    have hunscaled :
      (𝔼 z : Fin l → Fin q → ZMod N, 𝔼 u : Fin r → ZMod N,
        ∏ j : Fin r, ∏ b : Fin l → Fin q,
          if mask b then F (u j + ∑ i, z i (b i)) else 1) ≤
      ((1 + ε) ^ k) ^ (r * q ^ l) + Real.exp (-(L : ℝ)) := by
      simpa [d, axisWidths, Fin.prod_univ_succ] using h
    have hscale := expect_scale l q N C hv
      (fun z => 𝔼 u : Fin r → ZMod N,
        ∏ j : Fin r, ∏ b : Fin l → Fin q,
          if mask b then F (u j + ∑ i, z i (b i)) else 1)
    exact hscale.trans_le hunscaled
  have hqpow : 1 ≤ q ^ l := one_le_pow₀ hq
  constructor
  · have h := lifted 1 (by omega) (by omega) (fun _ => true)
    simp only [Fin.prod_univ_one, if_true, one_mul] at h
    have heq :
        (𝔼 z : Fin l → Fin q → ZMod N, 𝔼 u : Fin 1 → ZMod N,
          ∏ b : Fin l → Fin q, F (u 0 + ∑ i, C i * z i (b i))) =
        𝔼 z : Fin l → Fin q → ZMod N, 𝔼 u : ZMod N,
          ∏ b : Fin l → Fin q, F (u + ∑ i, C i * z i (b i)) := by
      apply Finset.expect_congr rfl
      intro z _
      exact GridAxes19.expect_fun_one
        (fun u => ∏ b : Fin l → Fin q, F (u + ∑ i, C i * z i (b i)))
    rw [heq] at h
    exact h.trans (hconst (q ^ l) hqpow)
  · intro e
    have h := lifted 2 (by omega) (by omega) e
    simp_rw [GridAxes19.paired_product] at h
    have heq :
        (𝔼 z : Fin l → Fin q → ZMod N, 𝔼 u : Fin 2 → ZMod N,
          ∏ b : Fin l → Fin q, if e b then
            F (u 0 + ∑ i, C i * z i (b i)) * F (u 1 + ∑ i, C i * z i (b i)) else 1) =
        𝔼 z : Fin l → Fin q → ZMod N, 𝔼 u : ZMod N, 𝔼 w : ZMod N,
          ∏ b : Fin l → Fin q, if e b then
            F (u + ∑ i, C i * z i (b i)) * F (w + ∑ i, C i * z i (b i)) else 1 := by
      apply Finset.expect_congr rfl
      intro z _
      exact GridAxes19.expect_fun_two
        (fun u w => ∏ b : Fin l → Fin q, if e b then
          F (u + ∑ i, C i * z i (b i)) * F (w + ∑ i, C i * z i (b i)) else 1)
    rw [heq] at h
    exact h.trans (hconst (2 * q ^ l) (by omega))

end GridTransfer19


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact GridTransfer19.full_private_target
