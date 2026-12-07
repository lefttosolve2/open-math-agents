import OMAReductions.R_mo_506044_R1

/-!
# The fourth-moment upper bound and the sharp six-vertex case

For seven or more vertices, transport a coordinate bound on the score space
by vertex permutations and average over an orthonormal basis. At six vertices,
pair complementary triples and bound their odd parts by the centered degree
sums. The final two-class weights attain equality.
-/

namespace FourthMomentSlice

open scoped BigOperators
open OMA.S_mo_506044

theorem sum_squares_bound_of_coordinate_bound {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hmax : ∀ i, x i ≤ (3 / 5 : ℝ) * ∑ j, x j) :
    (∑ i, x i ^ 2) ≤ (13 / 25 : ℝ) * (∑ i, x i) ^ 2 := by
  classical
  let S := ∑ i, x i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hx i
  by_cases h : ∀ i, x i ≤ S / 2
  · calc
      (∑ i, x i ^ 2) ≤ ∑ i, (S / 2) * x i := by
        exact Finset.sum_le_sum fun i _ => by nlinarith [mul_nonneg (hx i) (sub_nonneg.mpr (h i))]
      _ = (S / 2) * S := by rw [Finset.mul_sum]
      _ ≤ (13 / 25 : ℝ) * S ^ 2 := by nlinarith
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hxS : x j ≤ (3 / 5 : ℝ) * S := hmax j
    have split₁ : (∑ i ∈ Finset.univ.erase j, x i) + x j = S :=
      Finset.sum_erase_add _ _ (Finset.mem_univ j)
    have split₂ : (∑ i ∈ Finset.univ.erase j, x i ^ 2) + x j ^ 2 =
        ∑ i, x i ^ 2 := Finset.sum_erase_add _ _ (Finset.mem_univ j)
    have ht : (∑ i ∈ Finset.univ.erase j, x i ^ 2) ≤
        (∑ i ∈ Finset.univ.erase j, x i) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hx i
    have hp := mul_nonneg (sub_nonneg.mpr hxS)
      (show 0 ≤ x j - (2 / 5 : ℝ) * S by linarith)
    rw [show (∑ i ∈ Finset.univ.erase j, x i) = S - x j by linarith] at ht
    change _ ≤ (13 / 25 : ℝ) * S ^ 2
    nlinarith only [ht, hp, split₂]

private theorem some_small_diagonal {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : Submodule ℝ (EuclideanSpace ℝ ι)) :
    ∃ i : ι, ∀ y : U,
      (y.val i) ^ 2 ≤ ((Module.finrank ℝ U : ℕ) : ℝ) / Fintype.card ι * ‖y‖ ^ 2 := by
  classical
  let d := Module.finrank ℝ U
  let b : OrthonormalBasis (Fin d) ℝ U := stdOrthonormalBasis ℝ U
  let q (i : ι) : ℝ := ∑ j, (b j).val i ^ 2
  have hq : (∑ i, q i) = d := by
    unfold q
    rw [Finset.sum_comm]
    simp only [← EuclideanSpace.real_norm_sq_eq]
    have hb (j : Fin d) : ‖(b j).val‖ = 1 := b.orthonormal.norm_eq_one j
    simp [hb]
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha : ∃ i, q i ≤ (d : ℝ) / Fintype.card ι := by
    by_contra! h
    have hp := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset ι))
      Finset.univ_nonempty (fun i _ => h i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq] at hp
    rw [← mul_div_assoc, mul_comm (Fintype.card ι : ℝ), mul_div_cancel_right₀ _ hcard.ne'] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨i, hi⟩ := ha
  refine ⟨i, fun y => ?_⟩
  have hc : (∑ j, b.repr y j * (b j).val i) = y.val i := by
    have := congrArg (fun w : U => w.val i) (b.sum_repr y)
    change WithLp.ofLp (↑(∑ j, b.repr y j • b j) : EuclideanSpace ℝ ι) i = _ at this
    simpa [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply] using this
  have hr : (∑ j, (b.repr y j) ^ 2) = ‖y‖ ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, LinearIsometryEquiv.norm_map]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => b.repr y j) (fun j => (b j).val i)
  rw [hc, hr] at hcs
  exact hcs.trans (by simpa [q, mul_comm] using mul_le_mul_of_nonneg_left hi (sq_nonneg ‖y‖))

private abbrev Slice (v k : ℕ) := {W : Finset (Fin v) // W.card = k}

private theorem card_slice (v k : ℕ) : Fintype.card (Slice v k) = v.choose k := by
  classical
  rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin v)).powersetCard k)
    (fun W => by simp), Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def permSlice {v k : ℕ} (σ : Equiv.Perm (Fin v)) : Equiv.Perm (Slice v k) :=
  σ.finsetCongr.subtypeEquiv fun W => by simp [Equiv.finsetCongr_apply]

private noncomputable def scoreMap (v k : ℕ) :
    (Slice v 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Slice v k) where
  toFun w := WithLp.toLp 2 (fun W => ∑ e : Slice v 2, if e.val ⊆ W.val then w e else 0)
  map_add' w₁ w₂ := by
    ext W
    simp only [PiLp.add_apply, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  map_smul' r w := by
    ext W
    simp [Finset.mul_sum, mul_ite]

private theorem scoreMap_apply {v k : ℕ} (w : Slice v 2 → ℝ) (W : Slice v k) :
    (scoreMap v k w) W = ∑ e : Slice v 2, if e.val ⊆ W.val then w e else 0 := rfl

private theorem scoreMap_perm {v k : ℕ} (σ : Equiv.Perm (Fin v)) (w : Slice v 2 → ℝ)
    (W : Slice v k) :
    (scoreMap v k (w ∘ permSlice σ)) W = (scoreMap v k w) (permSlice σ W) := by
  rw [scoreMap_apply, scoreMap_apply]
  refine Fintype.sum_equiv (permSlice (k := 2) σ) _ _ fun e => ?_
  simp [permSlice, Equiv.finsetCongr_apply]

private theorem scoreMap_restrict {v k : ℕ} (w : Finset (Fin v) → ℝ) (W : Slice v k) :
    (scoreMap v k (w ∘ Subtype.val)) W = ∑ e ∈ W.val.powersetCard 2, w e := by
  rw [scoreMap_apply]
  let E := (Finset.univ : Finset (Fin v)).powersetCard 2
  have hm : ∀ e : Finset (Fin v), e ∈ E ↔ e.card = 2 := fun e => by simp [E]
  have ef : E.filter (· ⊆ W.val) = W.val.powersetCard 2 := by
    ext e
    simp [E, and_comm]
  change (∑ e : Slice v 2, if e.val ⊆ W.val then w e.val else 0) = _
  rw [← Finset.sum_subtype E hm (fun e => if e ⊆ W.val then w e else 0),
    ← Finset.sum_filter, ef]

private theorem moment_eq_sum {v : ℕ} (k p : ℕ) (w : Finset (Fin v) → ℝ) :
    moment k p w = ∑ W : Slice v k, (scoreMap v k (w ∘ Subtype.val) W) ^ p := by
  rw [moment]
  simp_rw [scoreMap_restrict]
  exact Finset.sum_subtype ((Finset.univ : Finset (Fin v)).powersetCard k)
    (fun e => by simp) (fun W => (∑ e ∈ W.powersetCard 2, w e) ^ p)

private theorem choose_three_le_choose {v k : ℕ} (h₃ : 3 ≤ k) (hk : k + 3 ≤ v) :
    v.choose 3 ≤ v.choose k := by
  have mono : ∀ r : ℕ, 3 ≤ r → r ≤ v / 2 → v.choose 3 ≤ v.choose r := by
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
      intro h₁ h₂
      by_cases hr : 3 ≤ r
      · exact (ih hr (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
      · have : r + 1 = 3 := by omega
        simp [this]
  by_cases h : k ≤ v / 2
  · exact mono _ h₃ h
  · rw [← Nat.choose_symm (by omega : k ≤ v)]
    exact mono _ (by omega) (by omega)

private theorem choose_two_le_three_fifths {v k : ℕ}
    (hv : 7 ≤ v) (hk : 3 ≤ k) (hkv : k + 3 ≤ v) :
    (v.choose 2 : ℝ) ≤ (3 / 5 : ℝ) * (v.choose k : ℝ) := by
  have hc : 5 * v.choose 2 ≤ 3 * v.choose k := by
    have ht := Nat.choose_succ_right_eq v 2
    calc
      5 * v.choose 2 ≤ (v - 2) * v.choose 2 := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * v.choose 3 := by simpa [Nat.mul_comm] using ht.symm
      _ ≤ 3 * v.choose k := Nat.mul_le_mul_left _ (choose_three_le_choose hk hkv)
  have hr : (5 : ℝ) * (v.choose 2 : ℝ) ≤ 3 * (v.choose k : ℝ) := by exact_mod_cast hc
  linarith

theorem admissible_seven_le (v k : ℕ) (hv : 7 ≤ v) (hk : 3 ≤ k) (hkv : k + 3 ≤ v) :
    (13 / 25 : ℝ) ∈ admissible v k := by
  classical
  intro w
  let F := scoreMap v k
  let U := LinearMap.range F
  let a : Slice v 2 → ℝ := w ∘ Subtype.val
  let y := F a
  have hcard : 0 < Fintype.card (Slice v k) := by
    rw [card_slice]
    exact Nat.choose_pos (by omega)
  let _ : Nonempty (Slice v k) := Fintype.card_pos_iff.mp hcard
  obtain ⟨W, hW⟩ := some_small_diagonal U
  have hd : Module.finrank ℝ U ≤ v.choose 2 := by
    have h := LinearMap.finrank_range_le F
    rwa [Module.finrank_pi, card_slice] at h
  have hratio : (Module.finrank ℝ U : ℝ) / Fintype.card (Slice v k) ≤ (3 / 5 : ℝ) := by
    have hp : 0 < (Fintype.card (Slice v k) : ℝ) := by exact_mod_cast hcard
    rw [div_le_iff₀ hp, card_slice]
    exact (by exact_mod_cast hd : (Module.finrank ℝ U : ℝ) ≤ (v.choose 2 : ℝ)).trans
      (choose_two_le_three_fifths hv hk hkv)
  have hbound : ∀ V : Slice v k, y V ^ 2 ≤ (3 / 5 : ℝ) * ∑ J, y J ^ 2 := by
    intro V
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq W.val V.val (W.property.trans V.property.symm)
    let z := F (a ∘ permSlice σ)
    let Z : U := ⟨z, ⟨a ∘ permSlice σ, rfl⟩⟩
    have hperm (J : Slice v k) : z J = y (permSlice σ J) := scoreMap_perm σ a J
    have hσ' : permSlice σ W = V := Subtype.ext hσ
    have ht := hW Z
    change z W ^ 2 ≤ _ * ‖z‖ ^ 2 at ht
    rw [hperm, hσ', EuclideanSpace.real_norm_sq_eq] at ht
    have hs : (∑ i, z i ^ 2) = ∑ i, y i ^ 2 := by
      simp_rw [hperm]
      exact Equiv.sum_comp (permSlice σ) (fun i => y i ^ 2)
    rw [hs] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hratio (Finset.sum_nonneg fun i _ => sq_nonneg _))
  rw [moment_eq_sum, moment_eq_sum]
  simpa only [← pow_mul, Nat.reduceMul] using
    sum_squares_bound_of_coordinate_bound (fun i => y i ^ 2) (fun i => sq_nonneg _) hbound


end FourthMomentSlice

namespace FourthMomentSix

open Finset OMA.S_mo_506044
open scoped BigOperators

private def triangles : Finset (Finset (Fin 6)) := univ.powersetCard 3
private def edges : Finset (Finset (Fin 6)) := univ.powersetCard 2

private def side : Fin 10 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3},
    {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}]

private theorem card_side (i : Fin 10) : (side i).card = 3 := by decide +revert
private theorem card_compl_side (i : Fin 10) : (side i)ᶜ.card = 3 := by decide +revert

private theorem triangles_eq :
    triangles = univ.image side ∪ univ.image (fun i => (side i)ᶜ) := by decide

private theorem side_injective : Function.Injective side := by decide
private theorem compl_side_injective : Function.Injective fun i => (side i)ᶜ := by decide

private theorem side_disjoint :
    Disjoint (univ.image side) (univ.image fun i => (side i)ᶜ) := by decide

private noncomputable def score (w : Finset (Fin 6) → ℝ) (W : Finset (Fin 6)) : ℝ :=
  ∑ e ∈ W.powersetCard 2, w e

private noncomputable def evenScore (w : Finset (Fin 6) → ℝ) (i : Fin 10) : ℝ :=
  (score w (side i) + score w (side i)ᶜ) / 2

private noncomputable def oddScore (w : Finset (Fin 6) → ℝ) (i : Fin 10) : ℝ :=
  (score w (side i) - score w (side i)ᶜ) / 2

private theorem paired_moment (p : ℕ) (w : Finset (Fin 6) → ℝ) :
    moment 3 p w = ∑ i : Fin 10,
      ((evenScore w i + oddScore w i) ^ p + (evenScore w i - oddScore w i) ^ p) := by
  change (∑ t ∈ triangles, score w t ^ p) = _
  rw [triangles_eq, Finset.sum_union side_disjoint,
    Finset.sum_image (fun _ _ _ _ eq => side_injective eq),
    Finset.sum_image (fun _ _ _ _ eq => compl_side_injective eq), Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    congr 1 <;> unfold evenScore oddScore <;> ring

private theorem score_filter (w : Finset (Fin 6) → ℝ) (W : Finset (Fin 6)) :
    score w W = ∑ e ∈ edges, if e ⊆ W then w e else 0 := by
  unfold score
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp [edges, Finset.mem_powersetCard, and_comm]

private noncomputable def centeredDegree (w : Finset (Fin 6) → ℝ) (j : Fin 6) : ℝ :=
  ∑ e ∈ edges, ((if j ∈ e then 1 else 0) / 2 - 1 / 6) * w e

private theorem centeredDegree_sum (w : Finset (Fin 6) → ℝ) :
    (∑ j, centeredDegree w j) = 0 := by
  unfold centeredDegree
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e he
  rw [← Finset.sum_mul]
  have he2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
  have h : (∑ j : Fin 6, (if j ∈ e then (1 : ℝ) else 0)) = 2 := by
    simp [he2]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, h]
  norm_num

private theorem oddScore_centeredDegree (w : Finset (Fin 6) → ℝ) (i : Fin 10) :
    oddScore w i = ∑ j ∈ side i, centeredDegree w j := by
  unfold oddScore centeredDegree
  rw [score_filter, score_filter, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.sum_mul]
  have disc : ∀ (i : Fin 10) (e : ↥edges),
      ((side i).filter (· ∈ e.val)).card =
        (if e.val ⊆ side i then 2 else if e.val ⊆ (side i)ᶜ then 0 else 1) := by decide
  have hcard := disc i ⟨e, he⟩
  change ((side i).filter (· ∈ e)).card =
    (if e ⊆ side i then 2 else if e ⊆ (side i)ᶜ then 0 else 1) at hcard
  have h : (∑ j ∈ side i, ((if j ∈ e then (1 : ℝ) else 0) / 2 - 1 / 6)) =
        ((if e ⊆ side i then (1 : ℝ) else 0) -
          (if e ⊆ (side i)ᶜ then (1 : ℝ) else 0)) / 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, card_side]
    rw [show (∑ j ∈ side i, if j ∈ e then (1 : ℝ) else 0) =
      (((side i).filter (· ∈ e)).card : ℝ) by simp [Finset.filter_mem_eq_inter], hcard]
    have notBoth : ¬(e ⊆ side i ∧ e ⊆ (side i)ᶜ) := by
      rintro ⟨a, b⟩
      have ne : e.Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp he).2]; decide)
      obtain ⟨j, hj⟩ := ne
      exact (Finset.mem_compl.mp (b hj)) (a hj)
    by_cases hi : e ⊆ side i <;> by_cases hj : e ⊆ (side i)ᶜ
    · exact (notBoth ⟨hi, hj⟩).elim
    · norm_num [hi, hj]
    · norm_num [hi, hj]
    · norm_num [hi, hj]
  rw [h]
  split <;> split <;> ring

private theorem power_sums (u : Fin 6 → ℝ) (hu : ∑ j, u j = 0) :
    (∑ i : Fin 10, (∑ j ∈ side i, u j) ^ 2) = 3 * ∑ j, u j ^ 2 ∧
    (∑ i : Fin 10, (∑ j ∈ side i, u j) ^ 4) =
      3 * ((∑ j, u j ^ 2) ^ 2 - ∑ j, u j ^ 4) := by
  have hu0 : u 0 = -(u 1 + u 2 + u 3 + u 4 + u 5) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hu
    change u 0 + (u 1 + (u 2 + (u 3 + (u 4 + u 5)))) = 0 at hu
    linarith
  constructor <;>
    simp [Fin.sum_univ_succ, side, Finset.sum_insert, hu0] <;> ring

private theorem odd_estimates (w : Finset (Fin 6) → ℝ) :
    (∀ i, (oddScore w i) ^ 2 ≤ (∑ j, (oddScore w j) ^ 2) / 2) ∧
    (∑ i, (oddScore w i) ^ 4) ≤ (5 / 18 : ℝ) * (∑ j, (oddScore w j) ^ 2) ^ 2 := by
  let u := centeredDegree w
  have hu : ∑ j, u j = 0 := centeredDegree_sum w
  have eq := power_sums u hu
  simp_rw [oddScore_centeredDegree w]
  change (∀ i, (∑ j ∈ side i, u j) ^ 2 ≤ (∑ l : Fin 10, (∑ j ∈ side l, u j) ^ 2) / 2) ∧ _
  rw [eq.1, eq.2]
  constructor
  · intro i
    have a := sq_sum_le_card_mul_sum_sq (s := side i) (f := u)
    have b := sq_sum_le_card_mul_sum_sq (s := (side i)ᶜ) (f := u)
    rw [card_side] at a
    rw [card_compl_side] at b
    have sumZero : (∑ j ∈ side i, u j) + (∑ j ∈ (side i)ᶜ, u j) = 0 :=
      (Finset.sum_add_sum_compl (side i) u).trans hu
    have sumSq := Finset.sum_add_sum_compl (side i) (fun j => u j ^ 2)
    have neg : (∑ j ∈ (side i)ᶜ, u j) = -(∑ j ∈ side i, u j) := by linarith
    rw [neg, neg_sq] at b
    norm_num at a b
    linarith
  · have c := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 6)))
      (f := fun j => u j ^ 2)
    norm_num [← pow_mul] at c
    linarith

theorem admissible_six : (71 / 124 : ℝ) ∈ admissible 6 3 := by
  intro w
  let P := ∑ i, (evenScore w i) ^ 2
  let Q := ∑ i, (oddScore w i) ^ 2
  obtain ⟨hpoint, hminor⟩ := odd_estimates w
  have hp : (∑ i, (evenScore w i) ^ 4) ≤ P ^ 2 := by
    simpa only [← pow_mul, Nat.reduceMul] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := (univ : Finset (Fin 10)))
        (f := fun i => (evenScore w i) ^ 2) (fun i _ => sq_nonneg _))
  have hcross : (∑ i, (evenScore w i) ^ 2 * (oddScore w i) ^ 2) ≤ P * Q / 2 := by
    rw [mul_div_assoc, show P = ∑ i, (evenScore w i) ^ 2 by rfl, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (sq_nonneg _)
  have e2 : moment 3 2 w = 2 * (P + Q) := by
    rw [paired_moment]
    simp_rw [show ∀ a b : ℝ, (a + b) ^ 2 + (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) by
      intros; ring, ← Finset.mul_sum, Finset.sum_add_distrib]
    rfl
  have e4 : moment 3 4 w = 2 * ((∑ i, (evenScore w i) ^ 4) +
      6 * (∑ i, (evenScore w i) ^ 2 * (oddScore w i) ^ 2) + ∑ i, (oddScore w i) ^ 4) := by
    rw [paired_moment]
    simp_rw [show ∀ a b : ℝ, (a + b) ^ 4 + (a - b) ^ 4 =
      2 * (a ^ 4 + 6 * (a ^ 2 * b ^ 2) + b ^ 4) by intros; ring,
      ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
  have upper : moment 3 4 w ≤ 2 * (P ^ 2 + 3 * P * Q + (5 / 18 : ℝ) * Q ^ 2) := by
    change (∑ i, (oddScore w i) ^ 4) ≤ (5 / 18 : ℝ) * Q ^ 2 at hminor
    rw [e4]
    linarith
  show moment 3 4 w ≤ (71 / 124 : ℝ) * moment 3 2 w ^ 2
  rw [e2]
  refine upper.trans ?_
  nlinarith only [sq_nonneg (9 * P - 22 * Q)]

private def extremalBlock : Finset (Fin 6) := side 0

private def slope (e : Finset (Fin 6)) : ℤ :=
  if e ⊆ extremalBlock ∨ Disjoint e extremalBlock then 2 else -1

private def shift (e : Finset (Fin 6)) : ℤ :=
  if e ⊆ extremalBlock then 6 else if Disjoint e extremalBlock then -6 else 0

private noncomputable def rawWeight (s : ℝ) (e : Finset (Fin 6)) : ℝ :=
  s * (slope e : ℝ) + shift e

private def smallSideSign (i : Fin 10) : ℤ :=
  if 2 ≤ (side i ∩ extremalBlock).card then 6 else -6

private theorem extremal_coeffs (i : Fin 10) :
    (∑ e ∈ (side i).powersetCard 2, slope e) = (if i = 0 then 6 else 0) ∧
    (∑ e ∈ (side i).powersetCard 2, shift e) = (if i = 0 then 18 else smallSideSign i) ∧
    (∑ e ∈ ((side i)ᶜ).powersetCard 2, slope e) = (if i = 0 then 6 else 0) ∧
    (∑ e ∈ ((side i)ᶜ).powersetCard 2, shift e) = (if i = 0 then -18 else -smallSideSign i) := by
  decide +revert

private theorem raw_score (s : ℝ) (W : Finset (Fin 6)) :
    score (rawWeight s) W = s * (↑(∑ e ∈ W.powersetCard 2, slope e : ℤ) : ℝ) +
      (↑(∑ e ∈ W.powersetCard 2, shift e : ℤ) : ℝ) := by
  simp only [score, rawWeight, Finset.sum_add_distrib, Int.cast_sum, Finset.mul_sum]

private theorem raw_moment (s : ℝ) (p : ℕ) (hp : Even p) :
    moment 3 p (rawWeight s) = (6 * s + 18) ^ p + (6 * s - 18) ^ p + 18 * (6 : ℝ) ^ p := by
  change (∑ t ∈ triangles, score (rawWeight s) t ^ p) = _
  rw [triangles_eq, Finset.sum_union side_disjoint,
    Finset.sum_image (fun _ _ _ _ eq => side_injective eq),
    Finset.sum_image (fun _ _ _ _ eq => compl_side_injective eq), ← Finset.sum_add_distrib]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 10))]
  have atZero :
      score (rawWeight s) (side 0) ^ p + score (rawWeight s) (side 0)ᶜ ^ p =
        (6 * s + 18) ^ p + (6 * s - 18) ^ p := by
    obtain ⟨as, bs, ac, bc⟩ := extremal_coeffs 0
    rw [raw_score, raw_score, as, bs, ac, bc]
    norm_num
    ring
  have atOther (i : Fin 10) (h : i ∈ univ.erase 0) :
      score (rawWeight s) (side i) ^ p + score (rawWeight s) (side i)ᶜ ^ p = 2 * (6 : ℝ) ^ p := by
    have ne := (Finset.mem_erase.mp h).1
    obtain ⟨as, bs, ac, bc⟩ := extremal_coeffs i
    rw [raw_score, raw_score, as, bs, ac, bc]
    by_cases hs : 2 ≤ (side i ∩ extremalBlock).card <;>
      norm_num [ne, smallSideSign, hs, hp.neg_pow] <;> ring
  rw [atZero, Finset.sum_congr rfl atOther, Finset.sum_const]
  norm_num
  ring

private theorem moment_scale (k p : ℕ) {n : ℕ} (c : ℝ) (w : Finset (Fin n) → ℝ) :
    moment k p (fun e => c * w e) = c ^ p * moment k p w := by
  simp only [moment, ← Finset.mul_sum, mul_pow]

theorem witness_six :
    ∃ (A : Finset (Fin 6)) (α β : ℝ), 0 < moment 3 2 (twoClass A α β) ∧
      moment 3 4 (twoClass A α β) = (71/124 : ℝ) * (moment 3 2 (twoClass A α β)) ^ 2 := by
  let s := Real.sqrt 44
  have hs : s ^ 2 = 44 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ s := Real.sqrt_nonneg _
  let c := 2 * s + 6
  have hc : 0 < c := by dsimp [c]; linarith
  let w := twoClass extremalBlock (-s / c) ((2 * s - 6) / c)
  have scaled : (fun e => c * w e) = rawWeight s := by
    funext e
    by_cases a : e ⊆ extremalBlock <;> by_cases b : Disjoint e extremalBlock <;>
      simp [w, twoClass, rawWeight, slope, shift, a, b, c] <;>
      field_simp [show 2 * s + 6 ≠ 0 from hc.ne'] <;> ring
  have p2 := (moment_scale 3 2 c w).symm.trans
    (congrArg (moment 3 2) scaled)
  have p4 := (moment_scale 3 4 c w).symm.trans
    (congrArg (moment 3 4) scaled)
  rw [raw_moment s 2 (by decide)] at p2
  rw [raw_moment s 4 (by decide)] at p4
  have a2 : (6 * s + 18) ^ 2 + (6 * s - 18) ^ 2 + 18 * (6 : ℝ) ^ 2 = 4464 := by
    nlinarith only [hs]
  have a4 : (6 * s + 18) ^ 4 + (6 * s - 18) ^ 4 + 18 * (6 : ℝ) ^ 4 =
      (71 / 124 : ℝ) * 4464 ^ 2 := by
    calc
      _ = 2592 * (s ^ 2)^2 + 139968 * s ^ 2 + 233280 := by ring
      _ = _ := by rw [hs]; norm_num
  rw [a2] at p2
  rw [a4] at p4
  refine ⟨extremalBlock, -s / c, (2 * s - 6) / c, ?_, ?_⟩
  · change 0 < moment 3 2 w
    by_contra! h
    have bad := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) h
    linarith only [p2, bad]
  · change moment 3 4 w = (71/124 : ℝ) * (moment 3 2 w) ^ 2
    apply mul_left_cancel₀ (pow_ne_zero 4 hc.ne')
    rw [p4, show c ^ 4 * ((71 / 124 : ℝ) * moment 3 2 w ^ 2) =
      (71 / 124 : ℝ) * (c ^ 2 * moment 3 2 w) ^ 2 by ring, p2]


end FourthMomentSix

theorem OMA.solution : OMA.R_mo_506044_R1.H2 := by
  refine ⟨?_, FourthMomentSix.witness_six⟩
  intro v k hk hkv
  by_cases hv : v = 6
  · subst v
    have h : k = 3 := by omega
    subst k
    simpa using FourthMomentSix.admissible_six
  · simpa [hv] using FourthMomentSlice.admissible_seven_le v k (by omega) hk hkv
