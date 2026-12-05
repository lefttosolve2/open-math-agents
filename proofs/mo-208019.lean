import OMAStatements.S_mo_208019
open OMA.S_mo_208019
open scoped BigOperators
namespace OMAAux_S_mo_208019

theorem main_aux : ∀ {n : ℕ} (a b : Fin (n + 1) → ℝ),
    ((∀ z > max (edge a) (edge b), cauchy a z = cauchy b z) → edge a = edge b) ∧
    ∀ e > 0, (∃! z, IsLevel a e z) ∧
      ∀ x y, IsLevel a e x → IsLevel b e y →
        |(y - x) - (edge b - edge a)| ≤ (n : ℝ) / e  := by
  intro n a b
  have hle : ∀ (a : Fin (n+1) → ℝ) i, a i ≤ edge a := fun a i =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hmem : ∀ (a : Fin (n+1) → ℝ), ∃ i, a i = edge a := by
    intro a
    have := Finset.max'_mem (Finset.univ.image a) ⟨a 0, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this
    exact ⟨i, hi⟩
  have hpos : ∀ (a : Fin (n+1) → ℝ) z, edge a < z → ∀ i, 0 < z - a i :=
    fun a z hz i => sub_pos.mpr (lt_of_le_of_lt (hle a i) hz)
  have hlow : ∀ (a : Fin (n+1) → ℝ) z, edge a < z → 1 / (z - edge a) ≤ cauchy a z := by
    intro a z hz
    obtain ⟨i, hi⟩ := hmem a
    rw [← hi]
    exact Finset.single_le_sum (f := fun i => 1 / (z - a i))
      (fun j _ => (one_div_pos.mpr (hpos a z hz j)).le) (Finset.mem_univ i)
  have hup : ∀ (a : Fin (n+1) → ℝ) z, edge a < z → cauchy a z ≤ (n+1) / (z - edge a) := by
    intro a z hz
    have : cauchy a z ≤ ∑ _i : Fin (n+1), 1 / (z - edge a) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact one_div_le_one_div_of_le (sub_pos.mpr hz) (by linarith [hle a i])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at this
    exact_mod_cast this
  have hcont : ∀ (a : Fin (n+1) → ℝ), ContinuousOn (cauchy a) (Set.Ioi (edge a)) := by
    intro a
    unfold cauchy
    refine continuousOn_finsetSum _ (fun i _ => ?_)
    exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => (hpos a z hz i).ne')
  have hanti : ∀ (a : Fin (n+1) → ℝ), StrictAntiOn (cauchy a) (Set.Ioi (edge a)) := by
    intro a x hx y _ hxy
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => ?_)
    exact one_div_lt_one_div_of_lt (hpos a x hx i) (by linarith)
  have heq : ∀ (a b : Fin (n+1) → ℝ), (∀ z > max (edge a) (edge b), cauchy a z = cauchy b z) →
      ¬ edge b < edge a := by
    intro a b h hlt
    have hc : ContinuousAt (cauchy b) (edge a) :=
      (hcont b).continuousAt (Ioi_mem_nhds hlt)
    set M := cauchy b (edge a) + 1 with hM
    have hbpos : 0 ≤ cauchy b (edge a) :=
      Finset.sum_nonneg (fun i _ => (one_div_pos.mpr (hpos b _ hlt i)).le)
    have hM0 : 0 < M := by linarith
    have h1 : ∀ᶠ z in nhdsWithin (edge a) (Set.Ioi (edge a)), cauchy b z < M :=
      nhdsWithin_le_nhds (hc.eventually_lt_const (by linarith))
    have h2 : ∀ᶠ z in nhdsWithin (edge a) (Set.Ioi (edge a)), z ∈ Set.Ioo (edge a) (edge a + 1 / M) :=
      Ioo_mem_nhdsGT (by have := one_div_pos.mpr hM0; linarith)
    obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
    have h3 := hlow a z hz2.1
    rw [h z (by rw [max_eq_left hlt.le]; exact hz2.1)] at h3
    have h4 : M < 1 / (z - edge a) := by
      rw [lt_one_div hM0 (sub_pos.mpr hz2.1)]
      linarith [hz2.2]
    linarith
  refine ⟨fun h => ?_, fun e he => ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · exact not_lt.mp (heq a b h)
    · refine not_lt.mp (heq b a (fun z hz => ?_))
      rw [max_comm] at hz
      exact (h z hz).symm
  · have h1 : edge a < edge a + 1 / e := by
      have := one_div_pos.mpr he; linarith
    have h2 : edge a + 1 / e ≤ edge a + (n+1) / e := by
      have : 1 / e ≤ ((n:ℝ)+1) / e :=
        div_le_div_of_nonneg_right (by have := Nat.cast_nonneg (α := ℝ) n; linarith) he.le
      linarith
    have v1 : e ≤ cauchy a (edge a + 1 / e) := by
      have := hlow a _ h1
      rwa [add_sub_cancel_left, one_div_one_div] at this
    have v2 : cauchy a (edge a + (n+1) / e) ≤ e := by
      have := hup a _ (lt_of_lt_of_le h1 h2)
      rw [add_sub_cancel_left, div_div_cancel₀] at this
      · exact this
      · positivity
    have hsub : Set.Icc (edge a + 1 / e) (edge a + (n+1) / e) ⊆ Set.Ioi (edge a) :=
      fun z hz => lt_of_lt_of_le h1 hz.1
    obtain ⟨z, hz, hzv⟩ := intermediate_value_Icc' h2 ((hcont a).mono hsub) ⟨v2, v1⟩
    refine ⟨z, ⟨hsub hz, hzv⟩, fun w hw => ?_⟩
    exact (hanti a).injOn hw.1 (hsub hz) (hw.2.trans hzv.symm)
  · intro x y hx hy
    have key : ∀ (a : Fin (n+1) → ℝ) x, IsLevel a e x →
        1 / e ≤ x - edge a ∧ x - edge a ≤ (n+1) / e := by
      intro a x hx
      have p := sub_pos.mpr hx.1
      have l := hlow a x hx.1
      have u := hup a x hx.1
      rw [hx.2] at l u
      constructor
      · rw [div_le_iff₀ p] at l
        rw [div_le_iff₀ he]
        linarith
      · rw [le_div_iff₀ p] at u
        rw [le_div_iff₀ he]
        linarith
    have k1 := key a x hx
    have k2 := key b y hy
    have e1 : ((n:ℝ)+1) / e = n / e + 1 / e := add_div _ _ _
    rw [abs_le]
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
end OMAAux_S_mo_208019

theorem OMA.solution : type_of% @OMA.S_mo_208019.main := by exact @OMAAux_S_mo_208019.main_aux
