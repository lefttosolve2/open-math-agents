import OMAStatements.S_mo_116789
import Mathlib

-- Problem: Erdős–Ginzburg–Ziv, f(n,1) = 2n - 1 (MathOverflow 116789)
-- Proof: Mathlib's Int.erdos_ginzburg_ziv for the upper bound; for m ≤ 2n - 2 the multiset of
-- n - 1 zeros and m - n + 1 ones has no n elements with sum divisible by n.

open OMA.S_mo_116789 in
theorem OMA.solution : type_of% @OMA.S_mo_116789.main := by
  intro n hn
  have hev : ∀ t : Multiset (Fin 1 → ℤ), t.sum 0 = (t.map (fun x => x 0)).sum := fun t =>
    map_multiset_sum (Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0) t
  constructor
  · refine ⟨by omega, ?_⟩
    intro s hs
    obtain ⟨t, hts, ht, hdvd⟩ := Int.erdos_ginzburg_ziv (n := n) (s := s.toEnumFinset) (fun p => p.1 0)
      (by simp [hs])
    refine ⟨t.1.map Prod.fst, Multiset.map_fst_le_of_subset_toEnumFinset hts, by simpa using ht, ?_⟩
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [hev, Multiset.map_map]
    exact hdvd
  · rintro m ⟨hm0, hF⟩
    by_contra hlt
    push_neg at hlt
    by_cases hmn : m < n
    · obtain ⟨t, hts, htc, -⟩ := hF (Multiset.replicate m (fun _ => 0)) (by simp)
      have := Multiset.card_le_card hts
      simp at this
      omega
    · push_neg at hmn
      let s : Multiset (Fin 1 → ℤ) := Multiset.replicate (n - 1) (fun _ => 0) +
        Multiset.replicate (m - (n - 1)) (fun _ => 1)
      obtain ⟨t, hts, htc, hdvd⟩ := hF s (by simp [s]; omega)
      have hd := hdvd 0
      rw [hev] at hd
      set t' := t.map (fun x => x 0) with ht'
      set s' := s.map (fun x => x 0) with hs'
      have hle : t' ≤ s' := Multiset.map_le_map hts
      have hs'sum : s'.sum = ((m - (n - 1) : ℕ) : ℤ) := by simp [s', s]
      have hs'mem : ∀ x ∈ s', 0 ≤ x ∧ x ≤ 1 := by
        intro x hx
        simp only [s', s, Multiset.map_add, Multiset.map_replicate, Multiset.mem_add,
          Multiset.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
      set r := s' - t' with hr
      have hsplit : s' = t' + r := (add_tsub_cancel_of_le hle).symm
      have hrle : r ≤ s' := tsub_le_self
      have hrmem : ∀ x ∈ r, 0 ≤ x ∧ x ≤ 1 := fun x hx => hs'mem x (Multiset.mem_of_le hrle hx)
      have htmem : ∀ x ∈ t', 0 ≤ x ∧ x ≤ 1 := fun x hx => hs'mem x (Multiset.mem_of_le hle hx)
      have hcard : Multiset.card s' = Multiset.card t' + Multiset.card r := by
        rw [hsplit, Multiset.card_add]
      have hcs : Multiset.card s' = m := by simp [s', s]; omega
      have hct : Multiset.card t' = n := by simp [t', htc]
      have hsum : s'.sum = t'.sum + r.sum := by rw [hsplit, Multiset.sum_add]
      have hr0 : 0 ≤ r.sum := Multiset.sum_nonneg (fun x hx => (hrmem x hx).1)
      have hr1 : r.sum ≤ (Multiset.card r : ℤ) := by
        have := Multiset.sum_le_card_nsmul r 1 (fun x hx => (hrmem x hx).2)
        simpa using this
      have hcr : (Multiset.card r : ℤ) = (m : ℤ) - n := by
        have : Multiset.card r = m - n := by omega
        rw [this]; push_cast [hmn]; ring
      have hB : ((m - (n - 1) : ℕ) : ℤ) = (m : ℤ) - n + 1 := by
        have : m - (n - 1) = m - n + 1 := by omega
        rw [this]; push_cast [hmn]; ring
      rw [hs'sum, hB] at hsum
      have hlo : 1 ≤ t'.sum := by linarith
      have hhi : t'.sum ≤ (n : ℤ) - 1 := by
        have : (m : ℤ) ≤ 2 * n - 2 := by omega
        linarith
      obtain ⟨c, hc⟩ := hd
      rcases lt_trichotomy c 0 with h | h | h
      · nlinarith
      · subst h; simp at hc; linarith
      · have : (n : ℤ) ≤ n * c := by nlinarith
        linarith
