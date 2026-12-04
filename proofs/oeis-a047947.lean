import OMAStatements.S_oeis_a047947
import Mathlib

namespace OMA.X_oeis_a047947
open OMA.S_oeis_a047947 Finset

lemma adm (m : ℕ) : IsAdmissible ((range m).image (fun i => i * m.factorial)) := by
  intro p hp
  by_cases hpm : p ≤ m
  · refine ⟨1, hp.one_lt, ?_⟩
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    have hd : p ∣ i * m.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpm) _
    rw [Nat.mod_eq_zero_of_dvd hd]
    norm_num
  · push_neg at hpm
    have hcard : (((range m).image (fun i => i * m.factorial)).image (· % p)).card <
        (range p).card := by
      calc _ ≤ ((range m).image (fun i => i * m.factorial)).card := card_image_le
        _ ≤ (range m).card := card_image_le
        _ < (range p).card := by simpa using hpm
    obtain ⟨r, hr, hr'⟩ := exists_mem_notMem_of_card_lt_card hcard
    exact ⟨r, mem_range.1 hr, fun a ha h => hr' (mem_image.2 ⟨a, ha, h⟩)⟩

lemma big (k m : ℕ) (hm : 0 < m) (hk : m * m.factorial < k) : m ≤ widthMaximum k := by
  classical
  have hcard : ((range m).image (fun i => i * m.factorial)).card = m := by
    rw [card_image_of_injective _ (fun i j h => Nat.eq_of_mul_eq_mul_right
      (Nat.factorial_pos m) h)]
    simp
  have hmem : (range m).image (fun i => i * m.factorial) ∈
      (range k).powerset.filter (fun offsets => 0 ∈ offsets ∧ IsAdmissible offsets) := by
    simp only [mem_filter, mem_powerset]
    refine ⟨?_, mem_image.2 ⟨0, mem_range.2 hm, by simp⟩, adm m⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have hi' := mem_range.1 hi
    have : i * m.factorial < m * m.factorial :=
      Nat.mul_lt_mul_of_pos_right hi' (Nat.factorial_pos m)
    exact mem_range.2 (by omega)
  unfold widthMaximum
  calc m = ((range m).image (fun i => i * m.factorial)).card := hcard.symm
    _ ≤ _ := by convert Finset.le_sup (f := Finset.card) hmem

lemma fin (n : ℕ) : (widthsWithMaximum n).Finite := by
  refine (Set.finite_lt_nat ((n + 1) * (n + 1).factorial + 1)).subset ?_
  intro k hk
  obtain ⟨_, hk⟩ := hk
  by_contra h
  simp only [Set.mem_setOf_eq, not_lt] at h
  have := big k (n + 1) (by omega) (by omega)
  omega

end OMA.X_oeis_a047947

open OMA.X_oeis_a047947 in
theorem OMA.solution : type_of% @OMA.S_oeis_a047947.main := by
  refine ⟨fun n => (fin n.1).toFinset.card, fun n => ⟨fin n.1, rfl⟩, fun b hb => funext fun n => ?_⟩
  obtain ⟨h, e⟩ := hb n
  exact e
