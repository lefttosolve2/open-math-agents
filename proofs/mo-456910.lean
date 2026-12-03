import OMAStatements.S_mo_456910
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_456910

open Set

private theorem collinear_coords (p q r : ℝ × ℝ) (hpq : p.1 ≠ q.1) :
    Collinear ℝ ({p, q, r} : Set (ℝ × ℝ)) ↔
      (q.1 - p.1) * (r.2 - p.2) = (r.1 - p.1) * (q.2 - p.2) := by
  have h : r ∈ line[ℝ, p, q] ↔ Collinear ℝ ({p, q, r} : Set (ℝ × ℝ)) := by
    constructor
    · intro hr
      exact collinear_triple_of_mem_affineSpan_pair
        (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q) hr
    · intro hc
      exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
        (fun he => hpq (congrArg Prod.fst he))
  rw [← h, ← vsub_vadd r p, vadd_left_mem_affineSpan_pair]
  simp only [vsub_vadd]
  have hn : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq.symm
  constructor
  · rintro ⟨v, hv⟩
    have h₁ := congrArg Prod.fst hv
    have h₂ := congrArg Prod.snd hv
    change v * (q.1 - p.1) = r.1 - p.1 at h₁
    change v * (q.2 - p.2) = r.2 - p.2 at h₂
    rw [← h₁, ← h₂]
    ring
  · intro hc
    refine ⟨(r.1 - p.1) / (q.1 - p.1), Prod.ext ?_ ?_⟩
    · change (r.1 - p.1) / (q.1 - p.1) * (q.1 - p.1) = r.1 - p.1
      exact div_mul_cancel₀ _ hn
    · change (r.1 - p.1) / (q.1 - p.1) * (q.2 - p.2) = r.2 - p.2
      rw [← mul_div_right_comm]
      exact (div_eq_iff hn).mpr (hc.symm.trans (mul_comm _ _))

end OMA.S_mo_456910

open Set OMA.S_mo_456910

theorem OMA.solution : type_of% @OMA.S_mo_456910.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k a x
    constructor
    · rintro rfl
      simp
    · intro ha
      classical
      let L : (Fin k → ℝ) →ₗ[ℝ] ℝ := ∑ j : Fin k, a j • LinearMap.proj j
      have hL (y : Fin k → ℝ) : L y = ∑ j, a j * y j := by
        simp [L, LinearMap.sum_apply, smul_eq_mul]
      have ha' : ∃ i, a i ≠ 0 := by
        contrapose! ha
        exact funext ha
      obtain ⟨i, hi⟩ := ha'
      have hsur : Function.Surjective L := by
        intro z
        refine ⟨fun j => if j = i then z / a i else 0, ?_⟩
        rw [hL, Finset.sum_eq_single i]
        · simp [hi, mul_comm (a i)]
        · intro j _ hji
          simp [hji]
        · simp
      refine ⟨L, hL, ?_, ?_⟩
      · simpa using (L.quotKerEquivOfSurjective hsur).finrank_eq
      · simp only [LinearMap.mem_ker, hL]
  · intro s t u
    rw [collinear_coords _ _ _ (by norm_num)]
    simp [mul_comm]
  · rintro ⟨ι, a, b, c, d, h⟩
    obtain ⟨i, hi⟩ := (h 0 0 0).mp (by norm_num)
    have hd : d i = 0 := by simpa using hi
    have hc : c i ≠ 0 := by
      intro hci
      have he := (h 0 0 1).mpr ⟨i, by simp [hci, hd]⟩
      norm_num at he
    have ha : a i = 0 := by
      have he := (h 1 0 (-a i / c i)).mpr ⟨i, by
        simp only [mul_one, mul_zero, add_zero, hd]
        field_simp
        ring⟩
      have hz : -a i / c i = 0 := by simpa using he
      rcases (div_eq_zero_iff.mp hz) with ha | hc'
      · exact neg_eq_zero.mp ha
      · exact (hc hc').elim
    have hb : b i = 0 := by
      have he := (h 0 1 (-b i / c i)).mpr ⟨i, by
        simp only [mul_one, mul_zero, zero_add, add_zero, hd]
        field_simp
        ring⟩
      have hz : -b i / c i = 0 := by simpa using he
      rcases (div_eq_zero_iff.mp hz) with hb | hc'
      · exact neg_eq_zero.mp hb
      · exact (hc hc').elim
    have hfalse := (h 1 1 0).mpr ⟨i, by simp [ha, hb, hd]⟩
    norm_num at hfalse
  · intro a b c hab hac hbc
    rw [collinear_coords _ _ _ hab]
    change (b-a) * (c^3-a^3) = (c-a) * (b^3-a^3) ↔ a+b+c = 0
    rw [← sub_eq_zero]
    have hf : (b-a) * (c^3-a^3) - (c-a) * (b^3-a^3) =
        ((b-a) * (c-a) * (c-b)) * (a+b+c) := by ring
    rw [hf, mul_eq_zero]
    simp [sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hbc.symm]
