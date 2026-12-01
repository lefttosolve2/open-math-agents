import OMAStatements.S_mo_358119
open OMA.S_mo_358119
def admB (S : Finset ℕ) : Bool :=
  [2, 3, 5, 7].all (fun q =>
    (List.range q).any (fun r =>
      decide (∀ h ∈ S, ¬ q ∣ r + h)))
lemma admB_eq_true_iff (S : Finset ℕ) :
    admB S = true ↔ ∀ q ∈ [2, 3, 5, 7], ∃ r ∈ List.range q, ∀ h ∈ S, ¬ q ∣ r + h := by
  simp [admB, List.all_eq_true, List.any_eq_true, decide_eq_true_iff]
lemma adm_admB {S : Finset ℕ} (h : Adm S) : admB S = true := by
  rw [admB_eq_true_iff]
  intro q hq
  rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hq
  have hqp : q.Prime := by rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨r, hr⟩ := h q hqp
  refine ⟨r % q, List.mem_range.mpr (Nat.mod_lt _ hqp.pos), ?_⟩
  intro h' hh'
  have hkey : q ∣ r + h' ↔ q ∣ r % q + h' := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    simp [Nat.add_mod]
  exact hkey.not.mp (hr h' hh')
lemma admB_adm {S : Finset ℕ} (hS : S ⊆ Finset.range 9) (h : admB S = true) : Adm S := by
  rw [admB_eq_true_iff] at h
  intro q hqp
  by_cases hq7 : q ≤ 7
  · have hset : ({2, 3, 5, 7} : Finset ℕ) = (Finset.range 8).filter Nat.Prime := by decide
    have hqmem : q ∈ ({2, 3, 5, 7} : Finset ℕ) := by
      rw [hset]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp⟩
    have hqmem' : q ∈ [2, 3, 5, 7] := by simpa using hqmem
    obtain ⟨r, hr, hhr⟩ := h q hqmem'
    rw [List.mem_range] at hr
    exact ⟨r, hhr⟩
  · have hq0 : 0 < q := hqp.pos
    have hq11 : 11 ≤ q := by
      by_contra hc
      push Not at hc
      have h8 : 8 ≤ q := by omega
      interval_cases q <;> norm_num at hqp
    by_contra hcon
    push Not at hcon
    have hsub : Finset.range q ⊆ S.image (fun h => (q - h % q) % q) := by
      intro r hr
      rw [Finset.mem_range] at hr
      obtain ⟨h', hh', hdiv⟩ := hcon r
      refine Finset.mem_image.mpr ⟨h', hh', ?_⟩
      have h0 : (r + h') % q = 0 := Nat.mod_eq_zero_of_dvd hdiv
      rw [Nat.add_mod, Nat.mod_eq_of_lt hr] at h0
      have hmod : h' % q < q := Nat.mod_lt _ hq0
      have hu_lt : r + h' % q < 2 * q := by omega
      have hdvd : q ∣ r + h' % q := Nat.dvd_iff_mod_eq_zero.mpr h0
      have hdiv2 : (r + h' % q) / q < 2 := (Nat.div_lt_iff_lt_mul hq0).mpr hu_lt
      have hle : (r + h' % q) / q ≤ 1 := Nat.le_of_lt_succ hdiv2
      have hu : r + h' % q = q * ((r + h' % q) / q) := (Nat.mul_div_cancel' hdvd).symm
      rcases Nat.eq_zero_or_pos ((r + h' % q) / q) with hc0 | hpos
      · rw [hc0, Nat.mul_zero] at hu
        have hz : h' % q = 0 := by omega
        have hr0 : r = 0 := by omega
        rw [hr0, hz, Nat.sub_zero, Nat.mod_self]
      · have hc1 : (r + h' % q) / q = 1 := Nat.le_antisymm hle hpos
        rw [hc1, Nat.mul_one] at hu
        rw [Nat.mod_eq_of_lt (by omega : q - h' % q < q)]
        omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    have hc2 : (S.image (fun h => (q - h % q) % q)).card ≤ S.card := Finset.card_image_le
    have hc3 : S.card ≤ 9 := by
      have h := Finset.card_le_card hS
      rwa [Finset.card_range] at h
    omega
theorem OMA.solution : type_of% @OMA.S_mo_358119.main := by
  classical
  have h9 : ∀ S ∈ (Finset.range 9).powerset,
      (0 ∈ S ∧ 8 ∈ S ∧ Adm S) ↔ (0 ∈ S ∧ 8 ∈ S ∧ admB S = true) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, adm_admB c⟩,
           fun ⟨a, b, c⟩ => ⟨a, b, admB_adm hS c⟩⟩
  have h7 : ∀ S ∈ (Finset.range 7).powerset,
      (0 ∈ S ∧ 6 ∈ S ∧ Adm S) ↔ (0 ∈ S ∧ 6 ∈ S ∧ admB S = true) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have hS9 : S ⊆ Finset.range 9 := by
      intro x hx
      rw [Finset.mem_range]
      have := hS hx
      rw [Finset.mem_range] at this
      omega
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, adm_admB c⟩,
           fun ⟨a, b, c⟩ => ⟨a, b, admB_adm hS9 c⟩⟩
  constructor
  · rw [Finset.filter_congr h7]
    decide
  · rw [Finset.filter_congr h9]
    decide
