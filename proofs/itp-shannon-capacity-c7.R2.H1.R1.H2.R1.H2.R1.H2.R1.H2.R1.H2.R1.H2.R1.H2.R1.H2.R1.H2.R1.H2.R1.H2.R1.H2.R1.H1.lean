import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace Wave23A.Proof
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

private abbrev Word (n : ℕ) := Fin n → Fin 7

private def cosPi7 : ℝ := Real.cos (Real.pi / 7)
private def beta : ℝ := 1 / (2 * cosPi7)

private theorem cosPi7_bounds : (1 / 2 : ℝ) < cosPi7 ∧ cosPi7 < 1 ∧ 0 < cosPi7 := by
  have hpi := Real.pi_pos
  have hc_lt1 : cosPi7 < 1 := by
    unfold cosPi7
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have hc_gt_half : (1 / 2 : ℝ) < cosPi7 := by
    unfold cosPi7
    simpa [Real.cos_pi_div_three] using Real.cos_lt_cos_of_nonneg_of_le_pi
      (x := Real.pi / 7) (y := Real.pi / 3) (by linarith) (by linarith) (by linarith)
  exact ⟨hc_gt_half, hc_lt1, by linarith⟩

private theorem beta_half_lt_one : 1 / 2 < beta ∧ beta < 1 := by
  have ⟨hc_gt, hc_lt, _⟩ := cosPi7_bounds
  unfold beta
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith

private def adj1 (x y : Fin 7) : Prop := y = x ∨ y = x + 1 ∨ y = x - 1

private instance : DecidableRel adj1 := fun x y => by unfold adj1; infer_instance

private theorem adj1_symm {x y : Fin 7} (h : adj1 x y) : adj1 y x := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (by simp))
  · exact Or.inr (Or.inl (by simp))

private theorem adj1_symm_iff (x y : Fin 7) :
    (x = y ∨ x = y + 1 ∨ x = y - 1) ↔ adj1 x y :=
  ⟨adj1_symm, adj1_symm⟩

private theorem adj1_iff_eq_or_cycle7_adj (x y : Fin 7) :
    adj1 x y ↔ x = y ∨ (cycleGraph 7).Adj x y := by
  revert x y; decide

private theorem clique_cover_P3_split (a u v : Fin 7)
    (hau : adj1 a u) (hav : adj1 a v) (hbit : decide (u = a + 1) = decide (v = a + 1)) :
    adj1 u v := by
  revert a u v hau hav hbit; decide

private theorem clique_cover_K2_inter (a z u v : Fin 7) (hne : z ≠ a)
    (hau : adj1 a u) (huz : adj1 u z) (hav : adj1 a v) (hvz : adj1 v z) :
    adj1 u v := by
  revert a z u v hne hau huz hav hvz; decide

private def fiber {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n) : Finset (Word n) :=
  Finset.univ.filter (fun a : Word n => ∀ i ∈ F, a i = x₀ i)

private def boxCount {n : ℕ} (M : Finset (Word n)) (z : Word n) : ℕ :=
  (M.filter (fun u => ∀ i, adj1 (u i) (z i))).card

private def dH_notF {n : ℕ} (F : Finset (Fin n)) (a z : Word n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i ∉ F ∧ z i ≠ a i)).card

private def eq_notF {n : ℕ} (F : Finset (Fin n)) (a z : Word n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i ∉ F ∧ z i = a i)).card

private theorem eq_notF_add_dH_notF {n : ℕ} (F : Finset (Fin n)) (a z : Word n) :
    eq_notF F a z + dH_notF F a z = n - F.card := by
  classical
  let offF := Finset.univ.filter (fun i : Fin n => i ∉ F)
  have hoff_card : offF.card = n - F.card := by
    have h1 : offF = Finset.univ \ F := by ext i; simp [offF]
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
  have hpart : eq_notF F a z + dH_notF F a z = offF.card := by
    have heq : Finset.univ.filter (fun i : Fin n => i ∉ F ∧ z i = a i) =
        offF.filter (fun i => z i = a i) := by ext i; simp [offF]
    have hne : Finset.univ.filter (fun i : Fin n => i ∉ F ∧ z i ≠ a i) =
        offF.filter (fun i => ¬ (z i = a i)) := by ext i; simp [offF]
    unfold eq_notF dH_notF
    rw [heq, hne]
    exact Finset.card_filter_add_card_filter_not (s := offF) (p := fun i => z i = a i)
  rw [hpart, hoff_card]

private theorem eq_notF_eq_sub_dH_notF {n : ℕ} (F : Finset (Fin n)) (a z : Word n) :
    eq_notF F a z = n - F.card - dH_notF F a z := by
  have h := eq_notF_add_dH_notF F a z
  omega

private theorem boxCount_le_two_pow_eq {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n)
    (S : Finset (Word n))
    (hInd : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (hFrozen : ∀ y ∈ S, ∀ i ∈ F, x₀ i = y i)
    (a z : Word n) :
    boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z ≤ 2 ^ eq_notF F a z := by
  classical
  let A := Finset.univ.filter (fun i : Fin n => i ∉ F ∧ z i = a i)
  let Sz := (S.filter (fun u => ∀ i, adj1 (a i) (u i))).filter (fun u => ∀ i, adj1 (u i) (z i))
  change Sz.card ≤ 2 ^ A.card
  let tag : Word n → (A → Bool) := fun u i => decide (u i.1 = a i.1 + 1)
  have hinj : Set.InjOn tag (Sz : Set (Word n)) := by
    intro u hu v hv htag
    by_contra huv
    have huS : u ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
    have hvS : v ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
    have hna : ¬ (strongPow (cycleGraph 7) n).Adj u v := hInd huS hvS huv
    apply hna
    refine ⟨huv, fun i => ?_⟩
    rw [← adj1_iff_eq_or_cycle7_adj]
    by_cases hiF : i ∈ F
    · rw [← hFrozen u huS i hiF, ← hFrozen v hvS i hiF]; exact Or.inl rfl
    · have hau : adj1 (a i) (u i) := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2 i
      have huz : adj1 (u i) (z i) := (Finset.mem_filter.mp hu).2 i
      have hav : adj1 (a i) (v i) := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2 i
      have hvz : adj1 (v i) (z i) := (Finset.mem_filter.mp hv).2 i
      by_cases hza : z i = a i
      · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiF, hza⟩
        have hbit : decide (u i = a i + 1) = decide (v i = a i + 1) :=
          congr_fun htag ⟨i, hiA⟩
        exact clique_cover_P3_split (a i) (u i) (v i) hau hav hbit
      · exact clique_cover_K2_inter (a i) (z i) (u i) (v i) hza hau huz hav hvz
  calc
    Sz.card = (Sz.image tag).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (A → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ A.card := by simp [Fintype.card_bool]

private theorem boxCount_le_two_pow_sub_dH {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n)
    (S : Finset (Word n))
    (hInd : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (hFrozen : ∀ y ∈ S, ∀ i ∈ F, x₀ i = y i)
    (a z : Word n) :
    boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z ≤ 2 ^ (n - F.card - dH_notF F a z) := by
  rw [← eq_notF_eq_sub_dH_notF]
  exact boxCount_le_two_pow_eq F x₀ S hInd hFrozen a z

private def nu1 (w0 w1 : ℝ) (x z : Fin 7) : ℝ :=
  if z = x then w0 else if z = x + 1 ∨ z = x - 1 then w1 else 0

private def mu1 (x z : Fin 7) : ℝ := nu1 (2 * beta - 1) (1 - beta) x z

private def nuFiber (w0 w1 : ℝ) {n : ℕ} (F : Finset (Fin n)) (a z : Word n) : ℝ :=
  ∏ i : Fin n, if i ∈ F then (if z i = a i then 1 else 0) else nu1 w0 w1 (a i) (z i)

private def muFiber {n : ℕ} (F : Finset (Fin n)) (a z : Word n) : ℝ :=
  nuFiber (2 * beta - 1) (1 - beta) F a z

private theorem nu1_nonneg {w0 w1 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (x z : Fin 7) :
    0 ≤ nu1 w0 w1 x z := by
  unfold nu1; split_ifs <;> linarith

private theorem nuFiber_nonneg {w0 w1 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    {n : ℕ} (F : Finset (Fin n)) (a z : Word n) :
    0 ≤ nuFiber w0 w1 F a z := by
  apply Finset.prod_nonneg; intro i _; split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact nu1_nonneg hw0 hw1 _ _

private theorem muFiber_nonneg {n : ℕ} (F : Finset (Fin n)) (a z : Word n) :
    0 ≤ muFiber F a z := by
  have ⟨hb1, hb2⟩ := beta_half_lt_one
  exact nuFiber_nonneg (by linarith) (by linarith) F a z

private def PhiNu (w0 w1 : ℝ) (d : Fin 7) : ℝ :=
  if d = 0 then 3 * w0 + 4 * w1
  else if d = 1 ∨ d = 6 then 2 * w0 + 2 * w1
  else if d = 2 ∨ d = 5 then w0
  else 0

private def Phi1 (d : Fin 7) : ℝ :=
  if d = 0 then 1 + 2 * beta
  else if d = 1 ∨ d = 6 then 2 * beta
  else if d = 2 ∨ d = 5 then 2 * beta - 1
  else 0

private theorem PhiNu_mu1 (d : Fin 7) : PhiNu (2 * beta - 1) (1 - beta) d = Phi1 d := by
  unfold PhiNu Phi1; split_ifs <;> ring

private theorem fin7_cases (d : Fin 7) :
    d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by
  revert d; decide

private theorem nu1_eq_decomp (w0 w1 : ℝ) (x z : Fin 7) :
    nu1 w0 w1 x z = (if z = x then (1 : ℝ) else 0) * w0 +
      (if z = x + 1 ∨ z = x - 1 then (1 : ℝ) else 0) * w1 := by
  have hne : x ≠ x + 1 ∧ x ≠ x - 1 := by revert x; decide
  unfold nu1
  rcases eq_or_ne z x with rfl | h0
  · simp [hne.1, hne.2]
  · rcases eq_or_ne z (x + 1) with rfl | h1
    · simp [h0]
    · rcases eq_or_ne z (x - 1) with rfl | h2
      · simp [h0]
      · simp [h0, h1, h2]

private theorem sum_nu1_pair_at_zero (w0 w1 : ℝ) (d : Fin 7) :
    ∑ a : Fin 7, ∑ z : Fin 7,
      (if adj1 a 0 ∧ adj1 (d + a) 0 ∧ adj1 0 z ∧ adj1 0 (d + z) then nu1 w0 w1 a z else 0) =
      PhiNu w0 w1 d := by
  have hsplit : ∀ d' : Fin 7,
      (∑ a : Fin 7, ∑ z : Fin 7,
        (if adj1 a 0 ∧ adj1 (d' + a) 0 ∧ adj1 0 z ∧ adj1 0 (d' + z) then nu1 w0 w1 a z else 0)) =
      ((((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
          adj1 p.1 0 ∧ adj1 (d' + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 (d' + p.2) ∧ p.2 = p.1)).card : ℕ) : ℝ) * w0 +
      ((((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
          adj1 p.1 0 ∧ adj1 (d' + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 (d' + p.2) ∧
            (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card : ℕ) : ℝ) * w1 := by
    intro d'
    have hpt : ∀ a z : Fin 7,
        (if adj1 a 0 ∧ adj1 (d' + a) 0 ∧ adj1 0 z ∧ adj1 0 (d' + z) then nu1 w0 w1 a z else 0) =
        (if adj1 a 0 ∧ adj1 (d' + a) 0 ∧ adj1 0 z ∧ adj1 0 (d' + z) ∧ z = a then (1 : ℝ) else 0) * w0 +
        (if adj1 a 0 ∧ adj1 (d' + a) 0 ∧ adj1 0 z ∧ adj1 0 (d' + z) ∧ (z = a + 1 ∨ z = a - 1) then (1 : ℝ) else 0) * w1 := by
      intro a z
      have hne_a : a ≠ a + 1 ∧ a ≠ a - 1 := by revert a; decide
      by_cases hcond : adj1 a 0 ∧ adj1 (d' + a) 0 ∧ adj1 0 z ∧ adj1 0 (d' + z)
      · rw [if_pos hcond, nu1_eq_decomp]
        rcases eq_or_ne z a with rfl | hza
        · simp [hne_a.1, hne_a.2, hcond]
        · rcases eq_or_ne z (a + 1) with rfl | hza1
          · simp [hne_a.1.symm, hcond]
          · rcases eq_or_ne z (a - 1) with rfl | hza6
            · simp [hne_a.2.symm, hcond]
            · simp [hza, hza1, hza6]
      · rw [if_neg hcond,
          if_neg (fun x => hcond ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩),
          if_neg (fun x => hcond ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩)]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_product']
    congr 1 <;> rw [← Finset.sum_mul, Finset.sum_boole]
  rw [hsplit d]
  rcases fin7_cases d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((0 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((0 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 3 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((0 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((0 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 4 := by decide
    rw [hc0, hc1]; simp [PhiNu]; try ring
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((1 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((1 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 2 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((1 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((1 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 2 := by decide
    rw [hc0, hc1]; simp [PhiNu]; try ring
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((2 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((2 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 1 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((2 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((2 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 0 := by decide
    rw [hc0, hc1]; simp [PhiNu]
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((3 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((3 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 0 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((3 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((3 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 0 := by decide
    rw [hc0, hc1]; simp [PhiNu]
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((4 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((4 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 0 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((4 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((4 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 0 := by decide
    rw [hc0, hc1]; simp [PhiNu]
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((5 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((5 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 1 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((5 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((5 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 0 := by decide
    rw [hc0, hc1]; simp [PhiNu]
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((6 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((6 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 2 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((6 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((6 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 2 := by decide
    rw [hc0, hc1]; simp [PhiNu]; try ring

private theorem fin7_adj1_shift_l (u a : Fin 7) : adj1 (u + a) u ↔ adj1 a 0 := by revert u a; decide
private theorem fin7_adj1_shift_v (u v a : Fin 7) : adj1 (u + a) v ↔ adj1 (u - v + a) 0 := by revert u v a; decide
private theorem fin7_adj1_shift_r (u z : Fin 7) : adj1 u (u + z) ↔ adj1 0 z := by revert u z; decide
private theorem fin7_adj1_shift_rv (u v z : Fin 7) : adj1 v (u + z) ↔ adj1 0 (u - v + z) := by revert u v z; decide
private theorem fin7_add_cancel_eq (u a z : Fin 7) : u + z = u + a ↔ z = a := by revert u a z; decide
private theorem fin7_add_adj_pair (u a z : Fin 7) :
    (u + z = u + a + 1 ∨ u + z = u + a - 1 ↔ z = a + 1 ∨ z = a - 1) := by revert u a z; decide

private theorem sum_nu1_pair_eq_PhiNu (w0 w1 : ℝ) (u v : Fin 7) :
    ∑ a : Fin 7, ∑ z : Fin 7,
      (if adj1 a u ∧ adj1 a v ∧ adj1 u z ∧ adj1 v z then nu1 w0 w1 a z else 0) =
      PhiNu w0 w1 (u - v) := by
  have hshift_a : ∀ f : Fin 7 → ℝ, ∑ a : Fin 7, f a = ∑ a : Fin 7, f (u + a) :=
    fun f => (Equiv.sum_comp (Equiv.addLeft u) f).symm
  rw [hshift_a]
  have hshift_z : ∀ a : Fin 7,
      (∑ z : Fin 7, if adj1 (u + a) u ∧ adj1 (u + a) v ∧ adj1 u z ∧ adj1 v z then nu1 w0 w1 (u + a) z else 0) =
      ∑ z : Fin 7, if adj1 (u + a) u ∧ adj1 (u + a) v ∧ adj1 u (u + z) ∧ adj1 v (u + z)
        then nu1 w0 w1 (u + a) (u + z) else 0 :=
    fun a => (Equiv.sum_comp (Equiv.addLeft u) _).symm
  simp_rw [hshift_z]
  have hrewrite :
      ∑ a : Fin 7, ∑ z : Fin 7,
        (if adj1 (u + a) u ∧ adj1 (u + a) v ∧ adj1 u (u + z) ∧ adj1 v (u + z)
          then nu1 w0 w1 (u + a) (u + z) else 0) =
      ∑ a : Fin 7, ∑ z : Fin 7,
        (if adj1 a 0 ∧ adj1 (u - v + a) 0 ∧ adj1 0 z ∧ adj1 0 (u - v + z)
          then nu1 w0 w1 a z else 0) := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro z _
    have hnu : nu1 w0 w1 (u + a) (u + z) = nu1 w0 w1 a z := by
      unfold nu1; simp only [fin7_add_cancel_eq u a z, fin7_add_adj_pair u a z]
    simp only [fin7_adj1_shift_l u a, fin7_adj1_shift_v u v a,
      fin7_adj1_shift_r u z, fin7_adj1_shift_rv u v z, hnu]
  rw [hrewrite]
  exact sum_nu1_pair_at_zero w0 w1 (u - v)

private theorem sum_fiber_nu_sq_eq_PhiNu (w0 w1 : ℝ) {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n)
    (S : Finset (Word n)) (hS_frozen : ∀ y ∈ S, ∀ i ∈ F, x₀ i = y i) :
    ∑ a ∈ fiber F x₀, ∑ z : Word n,
        nuFiber w0 w1 F a z * (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, ∏ i : Fin n, (if i ∈ F then 1 else PhiNu w0 w1 (u i - v i)) := by
  classical
  have hsq : ∀ a z : Word n,
      nuFiber w0 w1 F a z * (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S,
        if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧
           (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
        then nuFiber w0 w1 F a z else 0 := by
    intro a z
    let Saz := S.filter (fun u => (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)))
    have hcard : boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z = Saz.card := by
      unfold boxCount Saz; congr 1; ext u; simp [Finset.mem_filter, and_assoc]
    rw [hcard]
    have hsum1 : (Saz.card : ℝ) ^ 2 = ∑ u ∈ Saz, ∑ v ∈ Saz, (1 : ℝ) := by simp [sq]
    rw [hsum1, Finset.mul_sum]
    have hSaz_sub : ∑ u ∈ Saz, nuFiber w0 w1 F a z * ∑ v ∈ Saz, (1 : ℝ) =
        ∑ u ∈ S, if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then
          ∑ v ∈ S, if (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (v i) (z i)) then nuFiber w0 w1 F a z else 0
        else 0 := by
      rw [show Saz = S.filter (fun u => (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i))) from rfl]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro u _
      split_ifs with hu
      · rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro v _
        split_ifs <;> simp
      · rfl
    rw [hSaz_sub]
    apply Finset.sum_congr rfl; intro u _
    by_cases hu : (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i))
    · rw [if_pos hu]; apply Finset.sum_congr rfl; intro v _
      by_cases hv : (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (v i) (z i))
      · rw [if_pos hv, if_pos ⟨hu.1, hv.1, hu.2, hv.2⟩]
      · rw [if_neg hv, if_neg (fun h => hv ⟨h.2.1, h.2.2.2⟩)]
    · rw [if_neg hu]; symm; apply Finset.sum_eq_zero; intro v _
      rw [if_neg (fun h => hu ⟨h.1, h.2.2.1⟩)]
  simp_rw [hsq]
  have hswap_z : ∀ x : Word n,
      (∑ y : Word n, ∑ u ∈ S, ∑ v ∈ S,
        if (∀ i, adj1 (x i) (u i)) ∧ (∀ i, adj1 (x i) (v i)) ∧
           (∀ i, adj1 (u i) (y i)) ∧ (∀ i, adj1 (v i) (y i))
        then nuFiber w0 w1 F x y else 0) =
      ∑ u ∈ S, ∑ v ∈ S, ∑ y : Word n,
        if (∀ i, adj1 (x i) (u i)) ∧ (∀ i, adj1 (x i) (v i)) ∧
           (∀ i, adj1 (u i) (y i)) ∧ (∀ i, adj1 (v i) (y i))
        then nuFiber w0 w1 F x y else 0 := by
    intro x; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
  simp_rw [hswap_z]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u huS
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v hvS
  rw [Finset.sum_comm]
  have huF : ∀ i ∈ F, u i = x₀ i := fun i hi => (hS_frozen u huS i hi).symm
  have hvF : ∀ i ∈ F, v i = x₀ i := fun i hi => (hS_frozen v hvS i hi).symm
  let g : Fin n → Fin 7 → Fin 7 → ℝ := fun i a_i z_i =>
    if i ∈ F then (if a_i = x₀ i ∧ z_i = x₀ i then 1 else 0)
    else (if adj1 a_i (u i) ∧ adj1 a_i (v i) ∧ adj1 (u i) z_i ∧ adj1 (v i) z_i
      then nu1 w0 w1 a_i z_i else 0)
  have hprod_eq : ∀ a z : Word n,
      (if a ∈ fiber F x₀ then
        (if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧
            (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
          then nuFiber w0 w1 F a z else 0)
      else 0) = ∏ i : Fin n, g i (a i) (z i) := by
    intro a z
    by_cases ha : a ∈ fiber F x₀
    · have haF : ∀ i ∈ F, a i = x₀ i := (Finset.mem_filter.mp ha).2
      rw [if_pos ha]
      by_cases hc : (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧
          (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
      · rw [if_pos hc]; unfold nuFiber; apply Finset.prod_congr rfl; intro i _
        by_cases hi : i ∈ F
        · have hz_eq : z i = a i ↔ (a i = x₀ i ∧ z i = x₀ i) := by
            rw [haF i hi]; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
          simp [g, hi, hz_eq]
        · simp [g, hi, hc.1 i, hc.2.1 i, hc.2.2.1 i, hc.2.2.2 i]
      · rw [if_neg hc]; symm
        by_cases hz : ∀ i ∈ F, z i = x₀ i
        · have hc_not : ∃ i0 : Fin n, ¬ (adj1 (a i0) (u i0) ∧ adj1 (a i0) (v i0) ∧
              adj1 (u i0) (z i0) ∧ adj1 (v i0) (z i0)) :=
            not_forall.mp (fun hall => hc ⟨fun i => (hall i).1, fun i => (hall i).2.1,
              fun i => (hall i).2.2.1, fun i => (hall i).2.2.2⟩)
          rcases hc_not with ⟨i0, hi0⟩
          refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
          by_cases hi0F : i0 ∈ F
          · exfalso
            have e1 : a i0 = x₀ i0 := haF i0 hi0F
            have e2 : u i0 = x₀ i0 := huF i0 hi0F
            have e3 : v i0 = x₀ i0 := hvF i0 hi0F
            have e4 : z i0 = x₀ i0 := hz i0 hi0F
            exact absurd ⟨by rw [e1, e2]; exact Or.inl rfl, by rw [e1, e3]; exact Or.inl rfl,
              by rw [e2, e4]; exact Or.inl rfl, by rw [e3, e4]; exact Or.inl rfl⟩ hi0
          · by_cases hcond : adj1 (a i0) (u i0) ∧ adj1 (a i0) (v i0) ∧ adj1 (u i0) (z i0) ∧ adj1 (v i0) (z i0)
            · exact absurd hcond hi0
            · simp [g, hi0F, hcond]
        · have hz_not : ∃ i0, ¬ (i0 ∈ F → z i0 = x₀ i0) := not_forall.mp hz
          rcases hz_not with ⟨i0, hi0⟩
          have hi0F : i0 ∈ F := by by_contra h; exact hi0 (fun hf => absurd hf h)
          have hne : z i0 ≠ x₀ i0 := fun h => hi0 (fun _ => h)
          exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [g, hi0F, hne])
    · rw [if_neg ha]
      have ha_not : ∃ i0, ¬ (i0 ∈ F → a i0 = x₀ i0) :=
        not_forall.mp (fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rcases ha_not with ⟨i0, hi0⟩
      have hi0F : i0 ∈ F := by by_contra h; exact hi0 (fun hf => absurd hf h)
      have hne : a i0 ≠ x₀ i0 := fun h => hi0 (fun _ => h)
      exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [g, hi0F, hne])).symm
  have hsum_all :
      (∑ z : Word n, ∑ a ∈ fiber F x₀,
        (if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧
            (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
          then nuFiber w0 w1 F a z else 0)) =
      ∑ a : Word n, ∑ z : Word n, ∏ i : Fin n, g i (a i) (z i) := by
    rw [Finset.sum_comm]
    have hf : Finset.univ.filter (fun a : Word n => a ∈ fiber F x₀) = fiber F x₀ := by ext a; simp
    rw [← hf, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    by_cases ha : a ∈ fiber F x₀
    · simp only [ha, ↓reduceIte]; apply Finset.sum_congr rfl; intro z _; simpa [ha] using hprod_eq a z
    · simp only [ha, ↓reduceIte]; symm; apply Finset.sum_eq_zero; intro z _; simpa [ha] using (hprod_eq a z).symm
  rw [hsum_all]
  have hinner : ∀ a : Word n, (∑ z : Word n, ∏ i : Fin n, g i (a i) (z i)) =
      ∏ i : Fin n, ∑ z_i : Fin 7, g i (a i) z_i :=
    fun a => (Fintype.prod_sum (fun i z_i => g i (a i) z_i)).symm
  simp_rw [hinner]
  rw [← Fintype.prod_sum (fun i a_i => ∑ z_i : Fin 7, g i a_i z_i)]
  apply Finset.prod_congr rfl; intro i _
  by_cases hi : i ∈ F
  · rw [if_pos hi]
    have hgi : ∀ a_i z_i : Fin 7, g i a_i z_i = if a_i = x₀ i ∧ z_i = x₀ i then (1 : ℝ) else 0 := by
      intro a_i z_i; simp [g, hi]
    simp_rw [hgi]
    rw [Finset.sum_eq_single (x₀ i)]
    · rw [Finset.sum_eq_single (x₀ i)] <;> [simp; (intro z_i _ hz; simp [hz]); (intro hx; exact absurd (Finset.mem_univ (x₀ i)) hx)]
    · intro a_i _ ha; apply Finset.sum_eq_zero; intro z_i _; simp [ha]
    · intro hx; exact absurd (Finset.mem_univ (x₀ i)) hx
  · rw [if_neg hi]
    have hgi : ∀ a_i z_i : Fin 7, g i a_i z_i =
        (if adj1 a_i (u i) ∧ adj1 a_i (v i) ∧ adj1 (u i) z_i ∧ adj1 (v i) z_i
          then nu1 w0 w1 a_i z_i else 0) := by
      intro a_i z_i; simp [g, hi]
    simp_rw [hgi]
    exact sum_nu1_pair_eq_PhiNu w0 w1 (u i) (v i)

private theorem sum_nu1_single_cap_factor (w0 w1 : ℝ) (r : ℕ) (u_i : Fin 7) :
    ∑ a_i : Fin 7, ∑ z_i : Fin 7,
      (if adj1 a_i u_i ∧ adj1 u_i z_i then
        nu1 w0 w1 a_i z_i * ((2 : ℝ) ^ (r - 1)) ^ (if z_i = a_i then 1 else 0)
      else 0) = 3 * w0 * (2 : ℝ) ^ (r - 1) + 4 * w1 := by
  have hshift_a : ∀ f : Fin 7 → ℝ, ∑ a_i : Fin 7, f a_i = ∑ d : Fin 7, f (u_i + d) :=
    fun f => (Equiv.sum_comp (Equiv.addLeft u_i) f).symm
  rw [hshift_a]
  have hshift_z : ∀ d : Fin 7,
      (∑ z_i : Fin 7, if adj1 (u_i + d) u_i ∧ adj1 u_i z_i then
        nu1 w0 w1 (u_i + d) z_i * ((2 : ℝ) ^ (r - 1)) ^ (if z_i = u_i + d then 1 else 0) else 0) =
      ∑ e : Fin 7, if adj1 (u_i + d) u_i ∧ adj1 u_i (u_i + e) then
        nu1 w0 w1 (u_i + d) (u_i + e) * ((2 : ℝ) ^ (r - 1)) ^ (if u_i + e = u_i + d then 1 else 0) else 0 :=
    fun d => (Equiv.sum_comp (Equiv.addLeft u_i) _).symm
  simp_rw [hshift_z]
  have hrewrite :
      ∑ d : Fin 7, ∑ e : Fin 7,
        (if adj1 (u_i + d) u_i ∧ adj1 u_i (u_i + e) then
          nu1 w0 w1 (u_i + d) (u_i + e) * ((2 : ℝ) ^ (r - 1)) ^ (if u_i + e = u_i + d then 1 else 0)
        else 0) =
      ∑ d : Fin 7, ∑ e : Fin 7,
        (if adj1 d 0 ∧ adj1 0 e then
          nu1 w0 w1 d e * ((2 : ℝ) ^ (r - 1)) ^ (if e = d then 1 else 0)
        else 0) := by
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro e _
    have hnu : nu1 w0 w1 (u_i + d) (u_i + e) = nu1 w0 w1 d e := by
      unfold nu1; simp only [fin7_add_cancel_eq u_i d e, fin7_add_adj_pair u_i d e]
    simp only [fin7_adj1_shift_l u_i d, fin7_adj1_shift_r u_i e, fin7_add_cancel_eq u_i d e, hnu]
  rw [hrewrite]
  have hpt : ∀ d e : Fin 7,
      (if adj1 d 0 ∧ adj1 0 e then nu1 w0 w1 d e * ((2 : ℝ) ^ (r - 1)) ^ (if e = d then 1 else 0) else 0) =
      (if adj1 d 0 ∧ adj1 0 e ∧ e = d then (1 : ℝ) else 0) * (w0 * (2 : ℝ) ^ (r - 1)) +
      (if adj1 d 0 ∧ adj1 0 e ∧ (e = d + 1 ∨ e = d - 1) then (1 : ℝ) else 0) * w1 := by
    intro d e
    have hne : d ≠ d + 1 ∧ d ≠ d - 1 := by revert d; decide
    by_cases hcond : adj1 d 0 ∧ adj1 0 e
    · rw [if_pos hcond, nu1_eq_decomp]
      rcases eq_or_ne e d with rfl | hed
      · simp [hne.1, hne.2, hcond]; try ring
      · rcases eq_or_ne e (d + 1) with rfl | hed1
        · simp [hed, hcond]
        · rcases eq_or_ne e (d - 1) with rfl | hed6
          · simp [hed, hcond]
          · simp [hed, hed1, hed6]
    · rw [if_neg hcond, if_neg (fun x => hcond ⟨x.1, x.2.1⟩), if_neg (fun x => hcond ⟨x.1, x.2.1⟩)]; ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_product']
  have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
      adj1 p.1 0 ∧ adj1 0 p.2 ∧ p.2 = p.1)).card = 3 := by decide
  have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
      adj1 p.1 0 ∧ adj1 0 p.2 ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 4 := by decide
  congr 1 <;> rw [← Finset.sum_mul, Finset.sum_boole]
  · rw [hc0]; norm_num; ring
  · rw [hc1]; norm_num

private theorem sum_fiber_nu_r_pow_le {w0 w1 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    (r : ℕ) (hr : 1 ≤ r) {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n)
    (S : Finset (Word n))
    (hInd : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (hFrozen : ∀ y ∈ S, ∀ i ∈ F, x₀ i = y i) :
    ∑ a ∈ fiber F x₀, ∑ z : Word n,
        nuFiber w0 w1 F a z * (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) ^ r ≤
      (3 * w0 * (2 : ℝ) ^ (r - 1) + 4 * w1) ^ (n - F.card) * (S.card : ℝ) := by
  classical
  have hpt_le : ∀ a z : Word n,
      nuFiber w0 w1 F a z * (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) ^ r ≤
      nuFiber w0 w1 F a z * (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) *
        ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z := by
    intro a z
    have hc_le : (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) ≤ (2 : ℝ) ^ eq_notF F a z := by
      exact_mod_cast boxCount_le_two_pow_eq F x₀ S hInd hFrozen a z
    have hpow_le : (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) ^ (r - 1) ≤
        ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z := by
      calc
        (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) ^ (r - 1)
          ≤ ((2 : ℝ) ^ eq_notF F a z) ^ (r - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hc_le (r - 1)
        _ = ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z := by rw [← pow_mul, mul_comm, pow_mul]
    have hmul : (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) ^ r =
        (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) *
          (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
    rw [hmul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow_le
      (mul_nonneg (nuFiber_nonneg hw0 hw1 F a z) (Nat.cast_nonneg _))
  have hsum_le :
      (∑ a ∈ fiber F x₀, ∑ z : Word n,
        nuFiber w0 w1 F a z * (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) ^ r) ≤
      ∑ a ∈ fiber F x₀, ∑ z : Word n,
        nuFiber w0 w1 F a z * (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) *
          ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun z _ => hpt_le a z
  refine hsum_le.trans_eq ?_
  have hexp : ∀ a z : Word n,
      nuFiber w0 w1 F a z * (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) *
        ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z =
      ∑ u ∈ S, if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then
        nuFiber w0 w1 F a z * ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z else 0 := by
    intro a z
    have hc : (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) =
        ∑ u ∈ S, if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then (1 : ℝ) else 0 := by
      unfold boxCount
      rw [show (S.filter (fun u => ∀ i, adj1 (a i) (u i))).filter (fun u => ∀ i, adj1 (u i) (z i)) =
          S.filter (fun u => (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i))) by
        ext u; simp [Finset.mem_filter, and_assoc]]
      rw [Finset.card_filter]; push_cast; rfl
    rw [mul_right_comm, hc, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
  simp_rw [hexp]
  have hswap1 : ∀ a : Word n,
      (∑ z : Word n, ∑ u ∈ S,
        if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then
          nuFiber w0 w1 F a z * ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z else 0) =
      ∑ u ∈ S, ∑ z : Word n,
        if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then
          nuFiber w0 w1 F a z * ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z else 0 :=
    fun _ => Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  have hper_u : ∀ u ∈ S,
      (∑ a ∈ fiber F x₀, ∑ z : Word n,
        if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then
          nuFiber w0 w1 F a z * ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z else 0) =
      (3 * w0 * (2 : ℝ) ^ (r - 1) + 4 * w1) ^ (n - F.card) := by
    intro u huS
    have huF : ∀ i ∈ F, u i = x₀ i := fun i hi => (hFrozen u huS i hi).symm
    let g : Fin n → Fin 7 → Fin 7 → ℝ := fun i a_i z_i =>
      if i ∈ F then (if a_i = x₀ i ∧ z_i = x₀ i then 1 else 0)
      else (if adj1 a_i (u i) ∧ adj1 (u i) z_i then
        nu1 w0 w1 a_i z_i * ((2 : ℝ) ^ (r - 1)) ^ (if z_i = a_i then 1 else 0) else 0)
    have hpow_prod : ∀ a z : Word n,
        ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z =
        ∏ i : Fin n, if i ∈ F then 1 else ((2 : ℝ) ^ (r - 1)) ^ (if z i = a i then 1 else 0) := by
      intro a z
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ F)]
      have hF1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F),
          (if i ∈ F then (1 : ℝ) else ((2 : ℝ) ^ (r - 1)) ^ (if z i = a i then 1 else 0)) = 1 := by
        apply Finset.prod_eq_one; intro i hi; simp [(Finset.mem_filter.mp hi).2]
      rw [hF1, one_mul]
      have hnotF : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F),
          (if i ∈ F then (1 : ℝ) else ((2 : ℝ) ^ (r - 1)) ^ (if z i = a i then 1 else 0)) =
          ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z := by
        have hpt : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F),
            (if i ∈ F then (1 : ℝ) else ((2 : ℝ) ^ (r - 1)) ^ (if z i = a i then 1 else 0)) =
            (if z i = a i then (2 : ℝ) ^ (r - 1) else 1) := by
          intro i hi; simp [(Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl hpt]
        have hsplit : (Finset.univ.filter (fun i : Fin n => ¬ i ∈ F)) =
            (Finset.univ.filter (fun i : Fin n => ¬ i ∈ F ∧ z i = a i)) ∪
            (Finset.univ.filter (fun i : Fin n => ¬ i ∈ F ∧ ¬ z i = a i)) := by
          ext i; simp; tauto
        rw [hsplit, Finset.prod_union (by rw [Finset.disjoint_left]; intro i h1 h2; simp_all)]
        have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F ∧ z i = a i),
            (if z i = a i then (2 : ℝ) ^ (r - 1) else 1) = ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z := by
          have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F ∧ z i = a i),
              (if z i = a i then (2 : ℝ) ^ (r - 1) else 1) = (2 : ℝ) ^ (r - 1) := by
            intro i hi; simp [(Finset.mem_filter.mp hi).2.2]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const]; rfl
        have hp2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F ∧ ¬ z i = a i),
            (if z i = a i then (2 : ℝ) ^ (r - 1) else 1) = 1 := by
          apply Finset.prod_eq_one; intro i hi; simp [(Finset.mem_filter.mp hi).2.2]
        rw [hp1, hp2, mul_one]
      exact hnotF.symm
    have hprod_eq : ∀ a z : Word n,
        (if a ∈ fiber F x₀ then
          (if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then
            nuFiber w0 w1 F a z * ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z else 0)
        else 0) = ∏ i : Fin n, g i (a i) (z i) := by
      intro a z
      by_cases ha : a ∈ fiber F x₀
      · have haF : ∀ i ∈ F, a i = x₀ i := (Finset.mem_filter.mp ha).2
        rw [if_pos ha]
        by_cases hc : (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i))
        · rw [if_pos hc, hpow_prod a z]; unfold nuFiber; rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro i _
          by_cases hi : i ∈ F
          · have hz_eq : z i = a i ↔ (a i = x₀ i ∧ z i = x₀ i) := by
              rw [haF i hi]; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
            simp [g, hi, hz_eq]
          · simp [g, hi, hc.1 i, hc.2 i]
        · rw [if_neg hc]; symm
          by_cases hz : ∀ i ∈ F, z i = x₀ i
          · have hc_not : ∃ i0 : Fin n, ¬ (adj1 (a i0) (u i0) ∧ adj1 (u i0) (z i0)) :=
              not_forall.mp (fun hall => hc ⟨fun i => (hall i).1, fun i => (hall i).2⟩)
            rcases hc_not with ⟨i0, hi0⟩
            refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
            by_cases hi0F : i0 ∈ F
            · exfalso
              have e1 : a i0 = x₀ i0 := haF i0 hi0F
              have e2 : u i0 = x₀ i0 := huF i0 hi0F
              have e3 : z i0 = x₀ i0 := hz i0 hi0F
              exact absurd ⟨by rw [e1, e2]; exact Or.inl rfl, by rw [e2, e3]; exact Or.inl rfl⟩ hi0
            · by_cases hcond : adj1 (a i0) (u i0) ∧ adj1 (u i0) (z i0)
              · exact absurd hcond hi0
              · simp [g, hi0F, hcond]
          · have hz_not : ∃ i0, ¬ (i0 ∈ F → z i0 = x₀ i0) := not_forall.mp hz
            rcases hz_not with ⟨i0, hi0⟩
            have hi0F : i0 ∈ F := by by_contra h; exact hi0 (fun hf => absurd hf h)
            have hne : z i0 ≠ x₀ i0 := fun h => hi0 (fun _ => h)
            exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [g, hi0F, hne])
      · rw [if_neg ha]
        have ha_not : ∃ i0, ¬ (i0 ∈ F → a i0 = x₀ i0) :=
          not_forall.mp (fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        rcases ha_not with ⟨i0, hi0⟩
        have hi0F : i0 ∈ F := by by_contra h; exact hi0 (fun hf => absurd hf h)
        have hne : a i0 ≠ x₀ i0 := fun h => hi0 (fun _ => h)
        exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [g, hi0F, hne])).symm
    have hsum_all :
        (∑ a ∈ fiber F x₀, ∑ z : Word n,
          if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then
            nuFiber w0 w1 F a z * ((2 : ℝ) ^ (r - 1)) ^ eq_notF F a z else 0) =
        ∑ a : Word n, ∑ z : Word n, ∏ i : Fin n, g i (a i) (z i) := by
      have hf : Finset.univ.filter (fun a : Word n => a ∈ fiber F x₀) = fiber F x₀ := by ext a; simp
      rw [← hf, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro a _
      by_cases ha : a ∈ fiber F x₀
      · simp only [ha, ↓reduceIte]; apply Finset.sum_congr rfl; intro z _; simpa [ha] using hprod_eq a z
      · simp only [ha, ↓reduceIte]; symm; apply Finset.sum_eq_zero; intro z _; simpa [ha] using (hprod_eq a z).symm
    rw [hsum_all]
    have hinner : ∀ a : Word n, (∑ z : Word n, ∏ i : Fin n, g i (a i) (z i)) =
        ∏ i : Fin n, ∑ z_i : Fin 7, g i (a i) z_i :=
      fun a => (Fintype.prod_sum (fun i z_i => g i (a i) z_i)).symm
    simp_rw [hinner]
    rw [← Fintype.prod_sum (fun i a_i => ∑ z_i : Fin 7, g i a_i z_i)]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ F)]
    have hF1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F),
        ∑ a_i : Fin 7, ∑ z_i : Fin 7, g i a_i z_i = 1 := by
      apply Finset.prod_eq_one; intro i hi
      have hmi := (Finset.mem_filter.mp hi).2
      have hgi : ∀ a_i z_i : Fin 7, g i a_i z_i = if a_i = x₀ i ∧ z_i = x₀ i then (1 : ℝ) else 0 := by
        intro a_i z_i; simp [g, hmi]
      simp_rw [hgi]
      rw [Finset.sum_eq_single (x₀ i)]
      · rw [Finset.sum_eq_single (x₀ i)] <;> [simp; (intro z_i _ hz; simp [hz]); (intro hx; exact absurd (Finset.mem_univ _) hx)]
      · intro a_i _ ha; apply Finset.sum_eq_zero; intro z_i _; simp [ha]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    have hnotF : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F),
        ∑ a_i : Fin 7, ∑ z_i : Fin 7, g i a_i z_i =
        (3 * w0 * (2 : ℝ) ^ (r - 1) + 4 * w1) ^ (n - F.card) := by
      have hval : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F),
          ∑ a_i : Fin 7, ∑ z_i : Fin 7, g i a_i z_i = 3 * w0 * (2 : ℝ) ^ (r - 1) + 4 * w1 := by
        intro i hi
        have hmi := (Finset.mem_filter.mp hi).2
        have hgi : ∀ a_i z_i : Fin 7, g i a_i z_i =
            (if adj1 a_i (u i) ∧ adj1 (u i) z_i then
              nu1 w0 w1 a_i z_i * ((2 : ℝ) ^ (r - 1)) ^ (if z_i = a_i then 1 else 0) else 0) := by
          intro a_i z_i; simp [g, hmi]
        simp_rw [hgi]
        exact sum_nu1_single_cap_factor w0 w1 r (u i)
      rw [Finset.prod_congr rfl hval, Finset.prod_const]
      have hcard_not : (Finset.univ.filter (fun i : Fin n => ¬ i ∈ F)).card = n - F.card := by
        have hsdiff : Finset.univ.filter (fun i : Fin n => ¬ i ∈ F) = Finset.univ \ F := by ext i; simp
        rw [hsdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
      rw [hcard_not]
    rw [hF1, one_mul, hnotF]
  rw [Finset.sum_congr rfl hper_u, Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem sum_PhiNu_pair_le {w0 w1 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n) (S : Finset (Word n))
    (hInd : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (hFrozen : ∀ y ∈ S, ∀ i ∈ F, x₀ i = y i) :
    ∑ u ∈ S, ∑ v ∈ S, ∏ i : Fin n, (if i ∈ F then 1 else PhiNu w0 w1 (u i - v i)) ≤
      (6 * w0 + 4 * w1) ^ (n - F.card) * (S.card : ℝ) := by
  rw [← sum_fiber_nu_sq_eq_PhiNu w0 w1 F x₀ S hFrozen]
  have h2 := sum_fiber_nu_r_pow_le hw0 hw1 2 (by norm_num) F x₀ S hInd hFrozen
  simpa [show (6 * w0 + 4 * w1 : ℝ) = 3 * w0 * (2 : ℝ) ^ (2 - 1) + 4 * w1 by norm_num; ring] using h2

private theorem sum_Phi1_pair_le {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n) (S : Finset (Word n))
    (hInd : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (hFrozen : ∀ y ∈ S, ∀ i ∈ F, x₀ i = y i) :
    ∑ u ∈ S, ∑ v ∈ S, ∏ i : Fin n, (if i ∈ F then 1 else Phi1 (u i - v i)) ≤
      (8 * beta - 2) ^ (n - F.card) * (S.card : ℝ) := by
  have ⟨hb1, hb2⟩ := beta_half_lt_one
  have h := sum_PhiNu_pair_le (w0 := 2 * beta - 1) (w1 := 1 - beta) (by linarith) (by linarith)
    F x₀ S hInd hFrozen
  simp_rw [PhiNu_mu1] at h
  simpa [show 6 * (2 * beta - 1) + 4 * (1 - beta) = 8 * beta - 2 by ring] using h

private def K2 (s : ℝ) {n : ℕ} (x a : Word n) : ℝ :=
  ∏ i, if a i = x i then 1 - 2 * s else if a i = x i + 1 ∨ a i = x i - 1 then s else 0

private theorem muFiber_eq_K2_div {n : ℕ} (F : Finset (Fin n)) (a z : Word n) :
    muFiber F a z = if ∀ i ∈ F, z i = a i then K2 (1 - beta) a z / (2 * beta - 1) ^ F.card else 0 := by
  classical
  have hK1 : ∀ x y : Fin 7,
      (if y = x then 1 - 2 * (1 - beta) else if y = x + 1 ∨ y = x - 1 then 1 - beta else 0) =
      mu1 x y := by
    intro x y; unfold mu1 nu1; rcases eq_or_ne y x with rfl | h0
    · simp; ring
    · simp [h0]
  by_cases hz : ∀ i ∈ F, z i = a i
  · rw [if_pos hz]
    have h2b : (2 * beta - 1 : ℝ) ≠ 0 := by linarith [beta_half_lt_one.1]
    have hKeq : K2 (1 - beta) a z = ∏ i : Fin n, mu1 (a i) (z i) := by
      unfold K2; exact Finset.prod_congr rfl (fun i _ => hK1 (a i) (z i))
    rw [hKeq, eq_div_iff (pow_ne_zero F.card h2b)]; unfold muFiber nuFiber
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ F)]
    conv_rhs => rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ F)]
    have hF1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F),
        (if i ∈ F then (if z i = a i then (1 : ℝ) else 0) else nu1 (2 * beta - 1) (1 - beta) (a i) (z i)) = 1 := by
      apply Finset.prod_eq_one; intro i hi; have hmi := (Finset.mem_filter.mp hi).2; simp [hmi, hz i hmi]
    have hF2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F), mu1 (a i) (z i) =
        (2 * beta - 1) ^ F.card := by
      have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F), mu1 (a i) (z i) = 2 * beta - 1 := by
        intro i hi; have hmi := (Finset.mem_filter.mp hi).2; simp [mu1, nu1, hz i hmi]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hnotF : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F),
        (if i ∈ F then (if z i = a i then (1 : ℝ) else 0) else nu1 (2 * beta - 1) (1 - beta) (a i) (z i)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F), mu1 (a i) (z i) := by
      apply Finset.prod_congr rfl; intro i hi; simp [mu1, (Finset.mem_filter.mp hi).2]
    rw [hF1, one_mul, hnotF, hF2, mul_comm]
  · rw [if_neg hz]; push Not at hz; rcases hz with ⟨i0, hi0, hne⟩
    unfold muFiber nuFiber; refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_; simp [hi0, hne]

private def overlapMass {n : ℕ} (F : Finset (Fin n)) (a : Word n) (M : Finset (Word n)) : ℝ :=
  ∑ z : Word n, muFiber F a z * ((boxCount M z - 1 : ℕ) : ℝ)

private def pairFactMass {n : ℕ} (F : Finset (Fin n)) (a : Word n) (M : Finset (Word n)) : ℝ :=
  ∑ z : Word n, muFiber F a z * ((boxCount M z).choose 2 : ℝ)

private def tripleFactMass {n : ℕ} (F : Finset (Fin n)) (a : Word n) (M : Finset (Word n)) : ℝ :=
  ∑ z : Word n, muFiber F a z * ((boxCount M z).choose 3 : ℝ)

private theorem two_mul_choose_two_real (m : ℕ) :
    2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  have h : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, mul_comm]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
  cases m with
  | zero => simp
  | succ k =>
    have h' : (2 * (k + 1).choose 2 : ℝ) = ((k + 1) * k : ℕ) := by exact_mod_cast h
    push_cast at h' ⊢; linarith

private theorem six_mul_choose_three_real (m : ℕ) :
    6 * (m.choose 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases k with _ | _ | k
    · norm_num [Nat.choose]
    · norm_num [Nat.choose]
    · have h2 := two_mul_choose_two_real (k + 2)
      have hrec : ((k + 3).choose 3 : ℝ) = ((k + 2).choose 2 : ℝ) + ((k + 2).choose 3 : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ (k + 2) 2
      have hcast2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
      have hcast3 : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by push_cast; ring
      change 6 * ((k + 3).choose 3 : ℝ) =
        ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) * (((k + 3 : ℕ) : ℝ) - 2)
      rw [hrec]
      linarith only [h2, ih,
        show 3 * (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) +
            ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * (((k + 2 : ℕ) : ℝ) - 2) =
            ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) * (((k + 3 : ℕ) : ℝ) - 2) by
          rw [hcast2, hcast3]; ring]

private theorem nat_bonferroni_three (m : ℕ) :
    (m.choose 2 : ℝ) - (m.choose 3 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) ∧
      ((m - 1 : ℕ) : ℝ) ≤ (m.choose 2 : ℝ) := by
  rcases m with _ | _ | _ | k
  · simp
  · simp
  · norm_num [Nat.choose]
  · have h2 := two_mul_choose_two_real (k + 3)
    have h3 := six_mul_choose_three_real (k + 3)
    have hcast : (((k + 3 - 1 : ℕ)) : ℝ) = (k : ℝ) + 2 := by
      have : k + 3 - 1 = k + 2 := by omega
      rw [this]; push_cast; ring
    have hcast3 : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by push_cast; ring
    rw [hcast3] at h2 h3
    rw [hcast]
    constructor
    · have hid23 : 3 * (((k : ℝ) + 3) * ((k : ℝ) + 3 - 1)) -
          ((k : ℝ) + 3) * ((k : ℝ) + 3 - 1) * ((k : ℝ) + 3 - 2) - 6 * ((k : ℝ) + 2) =
          -((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by ring
      have hprod : 6 * (((k + 3).choose 2 : ℝ) - ((k + 3).choose 3 : ℝ) - ((k : ℝ) + 2)) =
          -((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        linarith only [h2, h3, hid23]
      have hnonneg : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
      linarith
    · have hid2 : (((k : ℝ) + 3) * ((k : ℝ) + 3 - 1)) - 2 * ((k : ℝ) + 2) =
          ((k : ℝ) + 1) * ((k : ℝ) + 2) := by ring
      have hprod : 2 * (((k + 3).choose 2 : ℝ) - ((k : ℝ) + 2)) =
          ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
        linarith only [h2, hid2]
      have hnonneg : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
      linarith

private theorem pairFactMass_sub_tripleFactMass_le_overlapMass {n : ℕ} (F : Finset (Fin n)) (a : Word n)
    (M : Finset (Word n)) :
    pairFactMass F a M - tripleFactMass F a M ≤ overlapMass F a M := by
  unfold pairFactMass tripleFactMass overlapMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro z _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (nat_bonferroni_three (boxCount M z)).1 (muFiber_nonneg F a z)

private theorem overlapMass_le_pairFactMass {n : ℕ} (F : Finset (Fin n)) (a : Word n)
    (M : Finset (Word n)) :
    overlapMass F a M ≤ pairFactMass F a M := by
  unfold overlapMass pairFactMass
  apply Finset.sum_le_sum; intro z _
  exact mul_le_mul_of_nonneg_left (nat_bonferroni_three (boxCount M z)).2 (muFiber_nonneg F a z)

private def Psi1 (x y z : Fin 7) : ℝ :=
  ∑ a : Fin 7, ∑ c : Fin 7,
    if adj1 a x ∧ adj1 a y ∧ adj1 a z ∧ adj1 x c ∧ adj1 y c ∧ adj1 z c then mu1 a c else 0

private def Psi1_closed (x y z : Fin 7) : ℝ :=
  let k := (Finset.univ.filter (fun a : Fin 7 => adj1 a x ∧ adj1 a y ∧ adj1 a z)).card
  if k = 3 then 1 + 2 * beta
  else if k = 2 then 2 * beta
  else if k = 1 then 2 * beta - 1
  else 0

private theorem mu1_eq_decomp (x z : Fin 7) :
    mu1 x z = (if z = x then (1 : ℝ) else 0) * (2 * beta - 1) +
      (if z = x + 1 ∨ z = x - 1 then (1 : ℝ) else 0) * (1 - beta) := by
  unfold mu1; exact nu1_eq_decomp (2 * beta - 1) (1 - beta) x z

private theorem Psi1_eq_closed (x y z : Fin 7) : Psi1 x y z = Psi1_closed x y z := by
  have hsplit : ∀ x' y' z' : Fin 7,
      Psi1 x' y' z' =
      ((((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
          adj1 p.1 x' ∧ adj1 p.1 y' ∧ adj1 p.1 z' ∧ adj1 x' p.2 ∧ adj1 y' p.2 ∧ adj1 z' p.2 ∧ p.2 = p.1)).card : ℕ) : ℝ) * (2 * beta - 1) +
      ((((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
          adj1 p.1 x' ∧ adj1 p.1 y' ∧ adj1 p.1 z' ∧ adj1 x' p.2 ∧ adj1 y' p.2 ∧ adj1 z' p.2 ∧
            (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card : ℕ) : ℝ) * (1 - beta) := by
    intro x' y' z'
    unfold Psi1
    have hpt : ∀ a c : Fin 7,
        (if adj1 a x' ∧ adj1 a y' ∧ adj1 a z' ∧ adj1 x' c ∧ adj1 y' c ∧ adj1 z' c then mu1 a c else 0) =
        (if adj1 a x' ∧ adj1 a y' ∧ adj1 a z' ∧ adj1 x' c ∧ adj1 y' c ∧ adj1 z' c ∧ c = a then (1 : ℝ) else 0) * (2 * beta - 1) +
        (if adj1 a x' ∧ adj1 a y' ∧ adj1 a z' ∧ adj1 x' c ∧ adj1 y' c ∧ adj1 z' c ∧ (c = a + 1 ∨ c = a - 1) then (1 : ℝ) else 0) * (1 - beta) := by
      intro a c
      have hne_a : a ≠ a + 1 ∧ a ≠ a - 1 := by revert a; decide
      by_cases hcond : adj1 a x' ∧ adj1 a y' ∧ adj1 a z' ∧ adj1 x' c ∧ adj1 y' c ∧ adj1 z' c
      · rw [if_pos hcond, mu1_eq_decomp]
        rcases eq_or_ne c a with rfl | hca
        · simp [hne_a.1, hne_a.2, hcond]
        · rcases eq_or_ne c (a + 1) with rfl | hca1
          · simp [hne_a.1.symm, hcond]
          · rcases eq_or_ne c (a - 1) with rfl | hca6
            · simp [hne_a.2.symm, hcond]
            · simp [hca, hca1, hca6]
      · rw [if_neg hcond,
          if_neg (fun p => hcond ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1⟩),
          if_neg (fun p => hcond ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1⟩)]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_product']
    congr 1 <;> rw [← Finset.sum_mul, Finset.sum_boole]
  rw [hsplit x y z]
  have hc_table : ∀ x' y' z' : Fin 7,
      let k := (Finset.univ.filter (fun a : Fin 7 => adj1 a x' ∧ adj1 a y' ∧ adj1 a z')).card
      let c0 := ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
          adj1 p.1 x' ∧ adj1 p.1 y' ∧ adj1 p.1 z' ∧ adj1 x' p.2 ∧ adj1 y' p.2 ∧ adj1 z' p.2 ∧ p.2 = p.1)).card
      let c1 := ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
          adj1 p.1 x' ∧ adj1 p.1 y' ∧ adj1 p.1 z' ∧ adj1 x' p.2 ∧ adj1 y' p.2 ∧ adj1 z' p.2 ∧
            (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card
      (k = 3 ∧ c0 = 3 ∧ c1 = 4) ∨
      (k = 2 ∧ c0 = 2 ∧ c1 = 2) ∨
      (k = 1 ∧ c0 = 1 ∧ c1 = 0) ∨
      (k = 0 ∧ c0 = 0 ∧ c1 = 0) := by
    decide
  rcases hc_table x y z with ⟨hk, hc0, hc1⟩ | ⟨hk, hc0, hc1⟩ | ⟨hk, hc0, hc1⟩ | ⟨hk, hc0, hc1⟩ <;>
    · unfold Psi1_closed; simp only [hk]; rw [hc0, hc1]; norm_num; try ring

private theorem six_mul_choose_three_nat (c : ℕ) : 6 * c.choose 3 = c * (c - 1) * (c - 2) := by
  have h := six_mul_choose_three_real c
  cases c with
  | zero => simp
  | succ k =>
    cases k with
    | zero => norm_num [Nat.choose]
    | succ k' =>
      change 6 * ((k' + 2).choose 3 : ℝ) =
        ((k' + 2 : ℕ) : ℝ) * (((k' + 2 : ℕ) : ℝ) - 1) * (((k' + 2 : ℕ) : ℝ) - 2) at h
      have hc1 : ((k' + 2 : ℕ) : ℝ) - 1 = ((k' + 1 : ℕ) : ℝ) := by push_cast; ring
      have hc2 : ((k' + 2 : ℕ) : ℝ) - 2 = (k' : ℝ) := by push_cast; ring
      rw [hc1, hc2] at h
      have h' : ((6 * (k' + 2).choose 3 : ℕ) : ℝ) = (((k' + 2) * (k' + 1) * k' : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        exact h
      exact_mod_cast h'

private theorem six_mul_tripleFactMass_eq_tripleCov {n : ℕ} (F : Finset (Fin n)) (a : Word n)
    (M : Finset (Word n)) :
    6 * tripleFactMass F a M =
      ∑ u ∈ M, ∑ v ∈ M.erase u, ∑ w ∈ (M.erase u).erase v, ∑ z : Word n,
        if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) ∧ (∀ i, adj1 (w i) (z i))
        then muFiber F a z else 0 := by
  unfold tripleFactMass
  rw [Finset.mul_sum]
  have hterm : ∀ z : Word n,
      6 * (muFiber F a z * ((boxCount M z).choose 3 : ℝ)) =
      ∑ u ∈ M, ∑ v ∈ M.erase u, ∑ w ∈ (M.erase u).erase v,
        if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) ∧ (∀ i, adj1 (w i) (z i))
        then muFiber F a z else 0 := by
    intro z
    let Mz := M.filter (fun u => ∀ i, adj1 (u i) (z i))
    have hcnt : (6 * ((boxCount M z).choose 3 : ℝ)) =
        ((Mz.card * (Mz.card - 1) * (Mz.card - 2) : ℕ) : ℝ) := by
      unfold boxCount; change (6 * ((Mz.card).choose 3 : ℝ)) = _
      exact_mod_cast six_mul_choose_three_nat Mz.card
    rw [mul_left_comm, hcnt]
    have hsum_nat : Mz.card * (Mz.card - 1) * (Mz.card - 2) =
        ∑ u ∈ Mz, ∑ v ∈ Mz.erase u, ((Mz.erase u).erase v).card := by
      have h1 : ∀ u ∈ Mz, ∀ v ∈ Mz.erase u, ((Mz.erase u).erase v).card = Mz.card - 2 := by
        intro u hu v hv; rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
      have h2 : ∀ u ∈ Mz, ∑ v ∈ Mz.erase u, ((Mz.erase u).erase v).card =
          (Mz.card - 1) * (Mz.card - 2) := by
        intro u hu; rw [Finset.sum_congr rfl (h1 u hu), Finset.sum_const, Finset.card_erase_of_mem hu, smul_eq_mul]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_assoc]
    have hsum_ind : ((Mz.card * (Mz.card - 1) * (Mz.card - 2) : ℕ) : ℝ) =
        ∑ u ∈ M, ∑ v ∈ M.erase u, ∑ w ∈ (M.erase u).erase v,
          if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) ∧ (∀ i, adj1 (w i) (z i))
          then (1 : ℝ) else 0 := by
      rw [hsum_nat]
      have h1 : ((∑ u ∈ Mz, ∑ v ∈ Mz.erase u, ((Mz.erase u).erase v).card : ℕ) : ℝ) =
          ∑ u ∈ Mz, ∑ v ∈ Mz.erase u, ∑ w ∈ (Mz.erase u).erase v, (1 : ℝ) := by
        push_cast; apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; simp
      rw [h1]
      have h2 : ∑ u ∈ Mz, ∑ v ∈ Mz.erase u, ∑ w ∈ (Mz.erase u).erase v, (1 : ℝ) =
          ∑ u ∈ M, (if ∀ i, adj1 (u i) (z i) then ∑ v ∈ M.erase u,
            (if ∀ i, adj1 (v i) (z i) then ∑ w ∈ (M.erase u).erase v,
              (if ∀ i, adj1 (w i) (z i) then (1 : ℝ) else 0) else 0) else 0) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        split_ifs with hu
        · have hf1 : Mz.erase u = (M.erase u).filter (fun v => ∀ i, adj1 (v i) (z i)) := by
            ext v; simp [Mz, Finset.mem_erase, Finset.mem_filter]; tauto
          rw [hf1, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro v _
          split_ifs with hv
          · have hf2 : ((M.erase u).filter (fun v => ∀ i, adj1 (v i) (z i))).erase v =
                ((M.erase u).erase v).filter (fun w => ∀ i, adj1 (w i) (z i)) := by
              ext w; simp [Finset.mem_erase, Finset.mem_filter]; tauto
            rw [hf2, Finset.sum_filter]
          · rfl
        · rfl
      rw [h2]
      apply Finset.sum_congr rfl; intro u _
      by_cases hu : ∀ i, adj1 (u i) (z i)
      · rw [if_pos hu]; apply Finset.sum_congr rfl; intro v _
        by_cases hv : ∀ i, adj1 (v i) (z i)
        · rw [if_pos hv]; apply Finset.sum_congr rfl; intro w _; simp [hu, hv]
        · rw [if_neg hv]; symm; apply Finset.sum_eq_zero; intro w _; simp [hv]
      · rw [if_neg hu]; symm; apply Finset.sum_eq_zero; intro v _
        apply Finset.sum_eq_zero; intro w _; simp [hu]
    rw [hsum_ind, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v _
  exact Finset.sum_comm

private theorem sum_fiber_tripleFactMass_eq_Psi {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n)
    (S : Finset (Word n)) (hS_frozen : ∀ y ∈ S, ∀ i ∈ F, x₀ i = y i) :
    6 * ∑ a ∈ fiber F x₀, tripleFactMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) =
      ∑ u ∈ S, ∑ v ∈ S.erase u, ∑ w ∈ (S.erase u).erase v,
        ∏ i : Fin n, (if i ∈ F then 1 else Psi1 (u i) (v i) (w i)) := by
  classical
  have hsum_a : ∀ a ∈ fiber F x₀,
      6 * tripleFactMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) =
      ∑ u ∈ S, ∑ v ∈ S.erase u, ∑ w ∈ (S.erase u).erase v, ∑ z : Word n,
        if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (a i) (w i)) ∧
           (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) ∧ (∀ i, adj1 (w i) (z i))
        then muFiber F a z else 0 := by
    intro a _
    rw [six_mul_tripleFactMass_eq_tripleCov]
    let Sa := S.filter (fun u => ∀ i, adj1 (a i) (u i))
    change ∑ u ∈ Sa, ∑ v ∈ Sa.erase u, ∑ w ∈ (Sa.erase u).erase v, ∑ z : Word n,
        (if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) ∧ (∀ i, adj1 (w i) (z i))
         then muFiber F a z else 0) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro u _
    by_cases hu : ∀ i, adj1 (a i) (u i)
    · rw [if_pos hu]
      have her1 : Sa.erase u = (S.erase u).filter (fun v => ∀ i, adj1 (a i) (v i)) := by
        ext v; simp [Sa, Finset.mem_erase, Finset.mem_filter]; tauto
      rw [her1, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro v _
      by_cases hv : ∀ i, adj1 (a i) (v i)
      · rw [if_pos hv]
        have her2 : ((S.erase u).filter (fun v => ∀ i, adj1 (a i) (v i))).erase v =
            ((S.erase u).erase v).filter (fun w => ∀ i, adj1 (a i) (w i)) := by
          ext w; simp [Finset.mem_erase, Finset.mem_filter]; tauto
        rw [her2, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro w _
        by_cases hw : ∀ i, adj1 (a i) (w i)
        · rw [if_pos hw]; apply Finset.sum_congr rfl; intro z _; simp [hu, hv, hw]
        · rw [if_neg hw]; symm; apply Finset.sum_eq_zero; intro z _; simp [hw]
      · rw [if_neg hv]; symm; apply Finset.sum_eq_zero; intro w _
        apply Finset.sum_eq_zero; intro z _; simp [hv]
    · rw [if_neg hu]; symm; apply Finset.sum_eq_zero; intro v _
      apply Finset.sum_eq_zero; intro w _; apply Finset.sum_eq_zero; intro z _; simp [hu]
  rw [Finset.mul_sum, Finset.sum_congr rfl hsum_a]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u huS
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v hvS
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w hwS
  have huF : ∀ i ∈ F, u i = x₀ i := fun i hi => (hS_frozen u huS i hi).symm
  have hvF : ∀ i ∈ F, v i = x₀ i := fun i hi => (hS_frozen v (Finset.mem_erase.mp hvS).2 i hi).symm
  have hwF : ∀ i ∈ F, w i = x₀ i := fun i hi =>
    (hS_frozen w (Finset.mem_erase.mp (Finset.mem_erase.mp hwS).2).2 i hi).symm
  let g : Fin n → Fin 7 → Fin 7 → ℝ := fun i a_i z_i =>
    if i ∈ F then (if a_i = x₀ i ∧ z_i = x₀ i then 1 else 0)
    else (if adj1 a_i (u i) ∧ adj1 a_i (v i) ∧ adj1 a_i (w i) ∧
        adj1 (u i) z_i ∧ adj1 (v i) z_i ∧ adj1 (w i) z_i then mu1 a_i z_i else 0)
  have hprod_eq : ∀ a z : Word n,
      (if a ∈ fiber F x₀ then
        (if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (a i) (w i)) ∧
            (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) ∧ (∀ i, adj1 (w i) (z i))
          then muFiber F a z else 0)
      else 0) = ∏ i : Fin n, g i (a i) (z i) := by
    intro a z
    by_cases ha : a ∈ fiber F x₀
    · have haF : ∀ i ∈ F, a i = x₀ i := (Finset.mem_filter.mp ha).2
      rw [if_pos ha]
      by_cases hc : (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (a i) (w i)) ∧
          (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) ∧ (∀ i, adj1 (w i) (z i))
      · rw [if_pos hc]; unfold muFiber nuFiber; apply Finset.prod_congr rfl; intro i _
        by_cases hi : i ∈ F
        · have hz_eq : z i = a i ↔ (a i = x₀ i ∧ z i = x₀ i) := by
            rw [haF i hi]; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
          simp [g, hi, hz_eq]
        · simp [g, hi, mu1, hc.1 i, hc.2.1 i, hc.2.2.1 i, hc.2.2.2.1 i, hc.2.2.2.2.1 i, hc.2.2.2.2.2 i]
      · rw [if_neg hc]; symm
        by_cases hz : ∀ i ∈ F, z i = x₀ i
        · have hc_not : ∃ i, ¬ (adj1 (a i) (u i) ∧ adj1 (a i) (v i) ∧ adj1 (a i) (w i) ∧
              adj1 (u i) (z i) ∧ adj1 (v i) (z i) ∧ adj1 (w i) (z i)) :=
            not_forall.mp fun hall => hc
              ⟨fun i => (hall i).1, fun i => (hall i).2.1, fun i => (hall i).2.2.1,
               fun i => (hall i).2.2.2.1, fun i => (hall i).2.2.2.2.1, fun i => (hall i).2.2.2.2.2⟩
          rcases hc_not with ⟨i0, hi0⟩
          refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
          by_cases hi0F : i0 ∈ F
          · exfalso
            have e1 : a i0 = x₀ i0 := haF i0 hi0F
            have e2 : u i0 = x₀ i0 := huF i0 hi0F
            have e3 : v i0 = x₀ i0 := hvF i0 hi0F
            have e4 : w i0 = x₀ i0 := hwF i0 hi0F
            have e5 : z i0 = x₀ i0 := hz i0 hi0F
            exact hi0 ⟨by rw [e1, e2]; exact Or.inl rfl,
              by rw [e1, e3]; exact Or.inl rfl,
              by rw [e1, e4]; exact Or.inl rfl,
              by rw [e2, e5]; exact Or.inl rfl,
              by rw [e3, e5]; exact Or.inl rfl,
              by rw [e4, e5]; exact Or.inl rfl⟩
          · by_cases hcond : adj1 (a i0) (u i0) ∧ adj1 (a i0) (v i0) ∧ adj1 (a i0) (w i0) ∧
                adj1 (u i0) (z i0) ∧ adj1 (v i0) (z i0) ∧ adj1 (w i0) (z i0)
            · exact absurd hcond hi0
            · simp [g, hi0F, hcond]
        · have hz_not : ∃ i0, ¬ (i0 ∈ F → z i0 = x₀ i0) := not_forall.mp hz
          rcases hz_not with ⟨i0, hi0⟩
          have hi0F : i0 ∈ F := by by_contra h; exact hi0 (fun hf => absurd hf h)
          have hne : z i0 ≠ x₀ i0 := fun h => hi0 (fun _ => h)
          exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [g, hi0F, hne])
    · rw [if_neg ha]
      have ha_not : ∃ i0, ¬ (i0 ∈ F → a i0 = x₀ i0) :=
        not_forall.mp (fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rcases ha_not with ⟨i0, hi0⟩
      have hi0F : i0 ∈ F := by by_contra h; exact hi0 (fun hf => absurd hf h)
      have hne : a i0 ≠ x₀ i0 := fun h => hi0 (fun _ => h)
      exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [g, hi0F, hne])).symm
  have hsum_all :
      (∑ a ∈ fiber F x₀, ∑ z : Word n,
        if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (a i) (w i)) ∧
           (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) ∧ (∀ i, adj1 (w i) (z i))
        then muFiber F a z else 0) =
      ∑ a : Word n, ∑ z : Word n, ∏ i : Fin n, g i (a i) (z i) := by
    have hf : Finset.univ.filter (fun a : Word n => a ∈ fiber F x₀) = fiber F x₀ := by ext a; simp
    rw [← hf, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    by_cases ha : a ∈ fiber F x₀
    · simp only [ha, ↓reduceIte]; apply Finset.sum_congr rfl; intro z _; simpa [ha] using hprod_eq a z
    · simp only [ha, ↓reduceIte]; symm; apply Finset.sum_eq_zero; intro z _; simpa [ha] using (hprod_eq a z).symm
  rw [hsum_all]
  have hinner : ∀ a : Word n, (∑ z : Word n, ∏ i : Fin n, g i (a i) (z i)) =
      ∏ i : Fin n, ∑ z_i : Fin 7, g i (a i) z_i :=
    fun a => (Fintype.prod_sum (fun i z_i => g i (a i) z_i)).symm
  simp_rw [hinner]
  rw [← Fintype.prod_sum (fun i a_i => ∑ z_i : Fin 7, g i a_i z_i)]
  apply Finset.prod_congr rfl; intro i _
  by_cases hi : i ∈ F
  · rw [if_pos hi]
    have hgi : ∀ a_i z_i : Fin 7, g i a_i z_i = if a_i = x₀ i ∧ z_i = x₀ i then (1 : ℝ) else 0 := by
      intro a_i z_i; simp [g, hi]
    simp_rw [hgi]
    rw [Finset.sum_eq_single (x₀ i)]
    · rw [Finset.sum_eq_single (x₀ i)] <;> [simp; (intro z_i _ hz; simp [hz]); (intro hx; exact absurd (Finset.mem_univ _) hx)]
    · intro a_i _ ha; apply Finset.sum_eq_zero; intro z_i _; simp [ha]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  · rw [if_neg hi]
    have hgi : ∀ a_i z_i : Fin 7, g i a_i z_i =
        (if adj1 a_i (u i) ∧ adj1 a_i (v i) ∧ adj1 a_i (w i) ∧
            adj1 (u i) z_i ∧ adj1 (v i) z_i ∧ adj1 (w i) z_i then mu1 a_i z_i else 0) := by
      intro a_i z_i; simp [g, hi]
    simp_rw [hgi]; rfl

private theorem sum_shift_fin7 (x : Fin 7) (f : Fin 7 → ℝ) :
    ∑ z : Fin 7, f z = ∑ d : Fin 7, f (x + d) :=
  (Equiv.sum_comp (Equiv.addLeft x) f).symm

private theorem fin7_eq_add_iff :
    ∀ x d : Fin 7, (x + d = x ↔ d = 0) ∧ (x + d = x + 1 ↔ d = 1) ∧ (x + d = x - 1 ↔ d = 6) := by
  decide

private theorem Klov1_sum_eq :
    ∀ x : Fin 7, ∑ a : Fin 7, (if a = x then (1 : ℝ) else if a = x + 1 ∨ a = x - 1 then beta else 0) =
      1 + 2 * beta := by
  intro x
  rw [sum_shift_fin7 x, Fin.sum_univ_seven]
  have hc := fin7_eq_add_iff x
  simp [hc]; ring

private theorem sum_mu1_adj1_eq (x u : Fin 7) (h : adj1 x u) :
    ∑ z : Fin 7, (if adj1 u z then mu1 x z else 0) =
      (if x = u then (1 : ℝ) else if x = u + 1 ∨ x = u - 1 then beta else 0) := by
  rw [sum_shift_fin7 x, Fin.sum_univ_seven]
  have hc := fin7_eq_add_iff x
  rcases h with rfl | rfl | rfl
  · have hm : ∀ d : Fin 7, adj1 u (u + d) ↔ d = 0 ∨ d = 1 ∨ d = 6 := by revert u; decide
    simp_rw [hm]; simp [mu1, nu1, hc]; ring
  · have hm : ∀ d : Fin 7, adj1 (x + 1) (x + d) ↔ d = 0 ∨ d = 1 ∨ d = 2 := by revert x; decide
    have hne : x ≠ x + 1 := by revert x; decide
    have heq : x = x + 1 - 1 := by simp
    simp_rw [hm]; simp [mu1, nu1, hc, hne, heq.symm]; ring
  · have hm : ∀ d : Fin 7, adj1 (x - 1) (x + d) ↔ d = 0 ∨ d = 5 ∨ d = 6 := by revert x; decide
    have hne : x ≠ x - 1 := by revert x; decide
    have heq : x = x - 1 + 1 := by simp
    simp_rw [hm]; simp [mu1, nu1, hc, hne, heq.symm]; ring

private theorem overlapMass_le_expected_boxCount {n : ℕ} (F : Finset (Fin n)) (a : Word n)
    (M : Finset (Word n)) :
    overlapMass F a M ≤ ∑ z : Word n, muFiber F a z * (boxCount M z : ℝ) := by
  unfold overlapMass
  apply Finset.sum_le_sum; intro z _
  refine mul_le_mul_of_nonneg_left ?_ (muFiber_nonneg F a z)
  exact_mod_cast Nat.sub_le (boxCount M z) 1

private theorem sum_fiber_overlapMass_le_z_pow_card {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n)
    (S : Finset (Word n)) (hS_frozen : ∀ y ∈ S, ∀ i ∈ F, x₀ i = y i) :
    ∑ a ∈ fiber F x₀, overlapMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) ≤
      (1 + 2 * beta) ^ (n - F.card) * (S.card : ℝ) := by
  classical
  have hle : ∀ a ∈ fiber F x₀,
      overlapMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) ≤
      ∑ u ∈ S, ∑ z : Word n,
        if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then muFiber F a z else 0 := by
    intro a _
    refine (overlapMass_le_expected_boxCount F a _).trans_eq ?_
    have hexp : ∀ z : Word n,
        muFiber F a z * (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) =
        ∑ u ∈ S, if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then muFiber F a z else 0 := by
      intro z
      have hc : (boxCount (S.filter (fun u => ∀ i, adj1 (a i) (u i))) z : ℝ) =
          ∑ u ∈ S, if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then (1 : ℝ) else 0 := by
        unfold boxCount
        rw [show (S.filter (fun u => ∀ i, adj1 (a i) (u i))).filter (fun u => ∀ i, adj1 (u i) (z i)) =
            S.filter (fun u => (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i))) by
          ext u; simp [Finset.mem_filter, and_assoc]]
        rw [Finset.card_filter]; push_cast; rfl
      rw [hc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
    simp_rw [hexp]; exact Finset.sum_comm
  refine (Finset.sum_le_sum hle).trans_eq ?_
  rw [Finset.sum_comm]
  have hper_u : ∀ u ∈ S,
      (∑ a ∈ fiber F x₀, ∑ z : Word n,
        if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then muFiber F a z else 0) =
      (1 + 2 * beta) ^ (n - F.card) := by
    intro u huS
    have huF : ∀ i ∈ F, u i = x₀ i := fun i hi => (hS_frozen u huS i hi).symm
    let g : Fin n → Fin 7 → Fin 7 → ℝ := fun i a_i z_i =>
      if i ∈ F then (if a_i = x₀ i ∧ z_i = x₀ i then 1 else 0)
      else (if adj1 a_i (u i) ∧ adj1 (u i) z_i then mu1 a_i z_i else 0)
    have hprod_eq : ∀ a z : Word n,
        (if a ∈ fiber F x₀ then
          (if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then muFiber F a z else 0)
        else 0) = ∏ i : Fin n, g i (a i) (z i) := by
      intro a z
      by_cases ha : a ∈ fiber F x₀
      · have haF : ∀ i ∈ F, a i = x₀ i := (Finset.mem_filter.mp ha).2
        rw [if_pos ha]
        by_cases hc : (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i))
        · rw [if_pos hc]; unfold muFiber nuFiber; apply Finset.prod_congr rfl; intro i _
          by_cases hi : i ∈ F
          · have hz_eq : z i = a i ↔ (a i = x₀ i ∧ z i = x₀ i) := by
              rw [haF i hi]; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
            simp [g, hi, hz_eq]
          · simp [g, hi, mu1, hc.1 i, hc.2 i]
        · rw [if_neg hc]; symm
          by_cases hz : ∀ i ∈ F, z i = x₀ i
          · have hc_not : ∃ i, ¬ (adj1 (a i) (u i) ∧ adj1 (u i) (z i)) :=
              not_forall.mp fun hall => hc ⟨fun i => (hall i).1, fun i => (hall i).2⟩
            rcases hc_not with ⟨i0, hi0⟩
            refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
            by_cases hi0F : i0 ∈ F
            · exfalso
              have e1 : a i0 = x₀ i0 := haF i0 hi0F
              have e2 : u i0 = x₀ i0 := huF i0 hi0F
              have e3 : z i0 = x₀ i0 := hz i0 hi0F
              exact hi0 ⟨by rw [e1, e2]; exact Or.inl rfl, by rw [e2, e3]; exact Or.inl rfl⟩
            · by_cases hcond : adj1 (a i0) (u i0) ∧ adj1 (u i0) (z i0)
              · exact absurd hcond hi0
              · simp [g, hi0F, hcond]
          · have hz_not : ∃ i0, ¬ (i0 ∈ F → z i0 = x₀ i0) := not_forall.mp hz
            rcases hz_not with ⟨i0, hi0⟩
            have hi0F : i0 ∈ F := by by_contra h; exact hi0 (fun hf => absurd hf h)
            have hne : z i0 ≠ x₀ i0 := fun h => hi0 (fun _ => h)
            exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [g, hi0F, hne])
      · rw [if_neg ha]
        have ha_not : ∃ i0, ¬ (i0 ∈ F → a i0 = x₀ i0) :=
          not_forall.mp (fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        rcases ha_not with ⟨i0, hi0⟩
        have hi0F : i0 ∈ F := by by_contra h; exact hi0 (fun hf => absurd hf h)
        have hne : a i0 ≠ x₀ i0 := fun h => hi0 (fun _ => h)
        exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [g, hi0F, hne])).symm
    have hsum_all :
        (∑ a ∈ fiber F x₀, ∑ z : Word n,
          if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (u i) (z i)) then muFiber F a z else 0) =
        ∑ a : Word n, ∑ z : Word n, ∏ i : Fin n, g i (a i) (z i) := by
      have hf : Finset.univ.filter (fun a : Word n => a ∈ fiber F x₀) = fiber F x₀ := by ext a; simp
      rw [← hf, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro a _
      by_cases ha : a ∈ fiber F x₀
      · simp only [ha, ↓reduceIte]; apply Finset.sum_congr rfl; intro z _; simpa [ha] using hprod_eq a z
      · simp only [ha, ↓reduceIte]; symm; apply Finset.sum_eq_zero; intro z _; simpa [ha] using (hprod_eq a z).symm
    rw [hsum_all]
    have hinner : ∀ a : Word n, (∑ z : Word n, ∏ i : Fin n, g i (a i) (z i)) =
        ∏ i : Fin n, ∑ z_i : Fin 7, g i (a i) z_i :=
      fun a => (Fintype.prod_sum (fun i z_i => g i (a i) z_i)).symm
    simp_rw [hinner]
    rw [← Fintype.prod_sum (fun i a_i => ∑ z_i : Fin 7, g i a_i z_i)]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ F)]
    have hF1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F),
        ∑ a_i : Fin 7, ∑ z_i : Fin 7, g i a_i z_i = 1 := by
      apply Finset.prod_eq_one; intro i hi
      have hmi := (Finset.mem_filter.mp hi).2
      have hgi : ∀ a_i z_i : Fin 7, g i a_i z_i = if a_i = x₀ i ∧ z_i = x₀ i then (1 : ℝ) else 0 := by
        intro a_i z_i; simp [g, hmi]
      simp_rw [hgi]
      rw [Finset.sum_eq_single (x₀ i)]
      · rw [Finset.sum_eq_single (x₀ i)] <;> [simp; (intro z_i _ hz; simp [hz]); (intro hx; exact absurd (Finset.mem_univ _) hx)]
      · intro a_i _ ha; apply Finset.sum_eq_zero; intro z_i _; simp [ha]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    have hnotF : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F),
        ∑ a_i : Fin 7, ∑ z_i : Fin 7, g i a_i z_i = (1 + 2 * beta) ^ (n - F.card) := by
      have hval : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F),
          ∑ a_i : Fin 7, ∑ z_i : Fin 7, g i a_i z_i = 1 + 2 * beta := by
        intro i hi
        have hmi := (Finset.mem_filter.mp hi).2
        have hgi : ∀ a_i z_i : Fin 7, g i a_i z_i =
            if adj1 a_i (u i) ∧ adj1 (u i) z_i then mu1 a_i z_i else 0 := by
          intro a_i z_i; simp [g, hmi]
        simp_rw [hgi]
        have hinner_a : ∀ a_i : Fin 7,
            (∑ z_i : Fin 7, if adj1 a_i (u i) ∧ adj1 (u i) z_i then mu1 a_i z_i else 0) =
            if a_i = u i then 1 else if a_i = u i + 1 ∨ a_i = u i - 1 then beta else 0 := by
          intro a_i
          by_cases ha : adj1 a_i (u i)
          · have heq : ∀ z_i, (if adj1 a_i (u i) ∧ adj1 (u i) z_i then mu1 a_i z_i else 0) =
                if adj1 (u i) z_i then mu1 a_i z_i else 0 := fun z_i => by simp [ha]
            simp_rw [heq]; exact sum_mu1_adj1_eq a_i (u i) ha
          · have hnot : ¬ (a_i = u i ∨ a_i = u i + 1 ∨ a_i = u i - 1) := by
              intro h1; exact ha (adj1_symm h1)
            push Not at hnot
            simp [ha, hnot.1, hnot.2.1, hnot.2.2]
        simp_rw [hinner_a]; exact Klov1_sum_eq (u i)
      rw [Finset.prod_congr rfl hval, Finset.prod_const]
      have hcard_not : (Finset.univ.filter (fun i : Fin n => ¬ i ∈ F)).card = n - F.card := by
        have hsdiff : Finset.univ.filter (fun i : Fin n => ¬ i ∈ F) = Finset.univ \ F := by ext i; simp
        rw [hsdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
      rw [hcard_not]
    rw [hF1, one_mul, hnotF]
  rw [Finset.sum_congr rfl hper_u, Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem sum_fiber_pairFactMass_le_tripleFactMass_add_z_pow_card {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n)
    (S : Finset (Word n)) (hS_frozen : ∀ y ∈ S, ∀ i ∈ F, x₀ i = y i) :
    ∑ a ∈ fiber F x₀, pairFactMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) ≤
      ∑ a ∈ fiber F x₀, tripleFactMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) +
      (1 + 2 * beta) ^ (n - F.card) * (S.card : ℝ) := by
  have h1 :
      ∑ a ∈ fiber F x₀, pairFactMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) ≤
      ∑ a ∈ fiber F x₀, tripleFactMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) +
      ∑ a ∈ fiber F x₀, overlapMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro a _
    linarith [pairFactMass_sub_tripleFactMass_le_overlapMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i)))]
  have h2 := sum_fiber_overlapMass_le_z_pow_card F x₀ S hS_frozen
  linarith

private theorem H1_proved :
    OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1]
  intro n F x₀ S hInd hFrozen
  have hq_iff : ∀ a y : Word n,
      (∀ i, a i = y i ∨ a i = y i + 1 ∨ a i = y i - 1) ↔ (∀ i, adj1 (a i) (y i)) := by
    intro a y; exact forall_congr' (fun i => adj1_symm_iff (a i) (y i))
  let Ma0 : Word n → Finset (Word n) := fun a => S.filter (fun u => ∀ i, adj1 (a i) (u i))
  have hC_eq : ∀ (a y : Word n) {inst : DecidablePred (fun u : Word n => (∀ i, a i = u i ∨ a i = u i + 1 ∨ a i = u i - 1) ∧ (∀ i, u i = y i ∨ u i = y i + 1 ∨ u i = y i - 1))},
      (@Finset.filter (Word n) _ inst S).card = boxCount (Ma0 a) y := by
    intro a y inst; unfold boxCount Ma0; congr 1; ext u; simp only [Finset.mem_filter, hq_iff]; tauto
  have hmu_eq : ∀ (a y : Word n) {inst : Decidable (∀ i ∈ F, y i = a i)},
      (@ite ℝ (∀ i ∈ F, y i = a i) inst (K2 (1 - beta) a y / (2 * beta - 1) ^ F.card) 0) =
        muFiber F a y := by
    intro a y inst; rw [muFiber_eq_K2_div]
    by_cases h : ∀ i ∈ F, y i = a i <;> simp [h]
  have hO_eq : ∀ (a : Word n) {inst1 : ∀ y, Decidable (∀ i ∈ F, y i = a i)}
      {inst2 : ∀ y, DecidablePred (fun u : Word n => (∀ i, a i = u i ∨ a i = u i + 1 ∨ a i = u i - 1) ∧ (∀ i, u i = y i ∨ u i = y i + 1 ∨ u i = y i - 1))},
      (∑ y : Word n,
        (@ite ℝ (∀ i ∈ F, y i = a i) (inst1 y) (K2 (1 - beta) a y / (2 * beta - 1) ^ F.card) 0) *
          (((@Finset.filter (Word n) _ (inst2 y) S).card - 1 : ℕ) : ℝ)) =
        overlapMass F a (Ma0 a) := by
    intro a inst1 inst2; unfold overlapMass; apply Finset.sum_congr rfl; intro y _; rw [hmu_eq a y, hC_eq a y]
  have hP2_eq : ∀ (a : Word n) {inst1 : ∀ y, Decidable (∀ i ∈ F, y i = a i)}
      {inst2 : ∀ y, DecidablePred (fun u : Word n => (∀ i, a i = u i ∨ a i = u i + 1 ∨ a i = u i - 1) ∧ (∀ i, u i = y i ∨ u i = y i + 1 ∨ u i = y i - 1))},
      (∑ y : Word n,
        (@ite ℝ (∀ i ∈ F, y i = a i) (inst1 y) (K2 (1 - beta) a y / (2 * beta - 1) ^ F.card) 0) *
          (((@Finset.filter (Word n) _ (inst2 y) S).card).choose 2 : ℝ)) =
        pairFactMass F a (Ma0 a) := by
    intro a inst1 inst2; unfold pairFactMass; apply Finset.sum_congr rfl; intro y _; rw [hmu_eq a y, hC_eq a y]
  have hP3_eq : ∀ (a : Word n) {inst1 : ∀ y, Decidable (∀ i ∈ F, y i = a i)}
      {inst2 : ∀ y, DecidablePred (fun u : Word n => (∀ i, a i = u i ∨ a i = u i + 1 ∨ a i = u i - 1) ∧ (∀ i, u i = y i ∨ u i = y i + 1 ∨ u i = y i - 1))},
      (∑ y : Word n,
        (@ite ℝ (∀ i ∈ F, y i = a i) (inst1 y) (K2 (1 - beta) a y / (2 * beta - 1) ^ F.card) 0) *
          (((@Finset.filter (Word n) _ (inst2 y) S).card).choose 3 : ℝ)) =
        tripleFactMass F a (Ma0 a) := by
    intro a inst1 inst2; unfold tripleFactMass; apply Finset.sum_congr rfl; intro y _; rw [hmu_eq a y, hC_eq a y]
  dsimp only [K2, beta, cosPi7] at hO_eq hP2_eq hP3_eq
  have hfold_fiber : ∀ {inst : DecidablePred (fun a : Word n => ∀ i ∈ F, a i = x₀ i)} (f : Word n → ℝ),
      (∑ a : Word n, @ite ℝ (∀ i ∈ F, a i = x₀ i) (inst a) (f a) 0) = ∑ a ∈ fiber F x₀, f a := by
    intro inst f
    have hf : @Finset.filter (Word n) (fun a => ∀ i ∈ F, a i = x₀ i) inst Finset.univ = fiber F x₀ := by
      ext a; simp [fiber]
    rw [← hf, @Finset.sum_filter (Word n) ℝ _ _ (fun a => ∀ i ∈ F, a i = x₀ i) inst]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a y
    have hcap := boxCount_le_two_pow_sub_dH F x₀ S hInd hFrozen a y
    rw [hC_eq a y]
    convert hcap using 3
    congr 1; ext i; simp
  · have hphi := sum_Phi1_pair_le F x₀ S hInd hFrozen
    dsimp only [Phi1, beta, cosPi7] at hphi ⊢
    exact hphi
  · intro a
    rw [hP2_eq a, hP3_eq a, hO_eq a]
    exact ⟨pairFactMass_sub_tripleFactMass_le_overlapMass F a (Ma0 a), overlapMass_le_pairFactMass F a (Ma0 a)⟩
  · simp_rw [hP3_eq, hfold_fiber]
    have hpsi := sum_fiber_tripleFactMass_eq_Psi F x₀ S hFrozen
    simp_rw [Psi1_eq_closed] at hpsi
    dsimp only [Psi1_closed, beta, cosPi7] at hpsi ⊢
    refine hpsi.trans (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun i _ => ?_)
    by_cases hi : i ∈ F
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      have hcard : ∀ (p q : Fin 7 → Prop) (inst1 : DecidablePred p) (inst2 : DecidablePred q),
          (∀ a, p a ↔ q a) → (@Finset.filter (Fin 7) p inst1 Finset.univ).card =
            (@Finset.filter (Fin 7) q inst2 Finset.univ).card := by
        intro p q _ _ hpq; rw [Finset.card_filter, Finset.card_filter]
        exact Finset.sum_congr rfl fun a _ => if_congr (hpq a) rfl rfl
      have hc : (@Finset.filter (Fin 7) (fun a : Fin 7 => adj1 a (u i) ∧ adj1 a (v i) ∧ adj1 a (w i)) _ Finset.univ).card =
          (@Finset.filter (Fin 7) (fun a : Fin 7 =>
            (u i = a ∨ u i = a + 1 ∨ u i = a - 1) ∧
            (v i = a ∨ v i = a + 1 ∨ v i = a - 1) ∧
            (w i = a ∨ w i = a + 1 ∨ w i = a - 1)) _ Finset.univ).card :=
        hcard _ _ _ _ fun _ => Iff.rfl
      exact if_congr (iff_of_eq (congrArg (· = 3) hc)) rfl
        (if_congr (iff_of_eq (congrArg (· = 2) hc)) rfl
          (if_congr (iff_of_eq (congrArg (· = 1) hc)) rfl rfl))
  · simp_rw [hP2_eq, hP3_eq, hfold_fiber]
    have hg := sum_fiber_pairFactMass_le_tripleFactMass_add_z_pow_card F x₀ S hFrozen
    dsimp only [beta, cosPi7] at hg ⊢
    exact hg

end
end Wave23A.Proof

theorem OMA.solution :
    OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  Wave23A.Proof.H1_proved
