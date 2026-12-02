import OMAStatements.S_oeis_a047947
import Mathlib

theorem opus37_adm (n : ℕ) : OMA.S_oeis_a047947.IsAdmissible
    ((Finset.range (n + 1)).image (fun j => j * (n + 1).factorial)) := by
  classical
  intro p hp
  by_cases hpn : p ≤ n + 1
  · refine ⟨1, hp.one_lt, fun a ha => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
    have : p ∣ j * (n + 1).factorial := Dvd.dvd.mul_left (Nat.dvd_factorial hp.pos hpn) j
    rw [Nat.mod_eq_zero_of_dvd this]
    exact zero_ne_one
  · push_neg at hpn
    set R := ((Finset.range (n + 1)).image (fun j => j * (n + 1).factorial)).image (· % p)
    have hR : R.card < (Finset.range p).card := by
      rw [Finset.card_range]
      calc R.card ≤ ((Finset.range (n + 1)).image (fun j => j * (n + 1).factorial)).card :=
            Finset.card_image_le
        _ ≤ (Finset.range (n + 1)).card := Finset.card_image_le
        _ = n + 1 := Finset.card_range _
        _ < p := hpn
    obtain ⟨r, hr, hrR⟩ := Finset.exists_mem_notMem_of_card_lt_card hR
    refine ⟨r, Finset.mem_range.mp hr, fun a ha har => hrR ?_⟩
    exact Finset.mem_image.mpr ⟨a, ha, har⟩

theorem opus37_big (n k : ℕ) (hk : n * (n + 1).factorial < k) :
    n + 1 ≤ OMA.S_oeis_a047947.widthMaximum k := by
  classical
  have hfpos : 0 < (n + 1).factorial := Nat.factorial_pos _
  set O := (Finset.range (n + 1)).image (fun j => j * (n + 1).factorial) with hO
  have hcard : O.card = n + 1 := by
    rw [hO, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hfpos h),
      Finset.card_range]
  have hsub : O ⊆ Finset.range k := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range] at hj ⊢
    have : j * (n + 1).factorial ≤ n * (n + 1).factorial := Nat.mul_le_mul_right _ (by omega)
    omega
  have h0 : 0 ∈ O := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  rw [← hcard]
  unfold OMA.S_oeis_a047947.widthMaximum
  have hmem : O ∈ (Finset.range k).powerset.filter
      (fun offsets => 0 ∈ offsets ∧ OMA.S_oeis_a047947.IsAdmissible offsets) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, h0, opus37_adm n⟩
  convert Finset.le_sup (f := Finset.card) hmem

theorem opus37_fin (n : ℕ) : (OMA.S_oeis_a047947.widthsWithMaximum n).Finite := by
  apply (Set.finite_Iic (n * (n + 1).factorial)).subset
  intro k hk
  obtain ⟨-, hkn⟩ := hk
  by_contra hlt
  simp only [Set.mem_Iic, not_le] at hlt
  have := opus37_big n k hlt
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a047947.main := by
  refine ⟨fun n => (opus37_fin n.1).toFinset.card, fun n => ⟨opus37_fin n.1, rfl⟩, ?_⟩
  intro b hb
  funext n
  obtain ⟨h, hbn⟩ := hb n
  rw [hbn]
