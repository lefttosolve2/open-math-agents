import OMAStatements.S_arxiv_2511_02760
import Mathlib

namespace A251102760P

open OMA.S_arxiv_2511_02760

theorem within_some (m i : ℕ) : Within (some m) i ↔ i ≤ m :=
  ⟨fun h => h m rfl, fun h m' hm' => by cases hm'; exact h⟩

theorem within_none (i : ℕ) : Within none i := fun m h => by cases h

theorem within_mono {n : Option ℕ} {i j : ℕ} (h : Within n i) (hji : j ≤ i) : Within n j :=
  fun m hm => le_trans hji (h m hm)

theorem path_mono {V E : Type*} {r s : E → V} {H H' : Set V} {n : Option ℕ} {v : ℕ → V}
    {e : ℕ → Option E} (h : PathIn r s H n v e) (hH : H ⊆ H') : PathIn r s H' n v e :=
  ⟨fun i hi => hH (h.1 i hi), h.2⟩

theorem prop {V E : Type*} {r s : E → V} {H H' : Set V} (hher : ∀ a, r a ∈ H → s a ∈ H)
    {n : Option ℕ} {v : ℕ → V} {e : ℕ → Option E} (h : PathIn r s H' n v e) (k : ℕ)
    (hk : v k ∈ H) : ∀ j, Within n (k + j) → v (k + j) ∈ H := by
  intro j
  induction j with
  | zero => intro _; simpa using hk
  | succ j ih =>
    intro hw
    have hw' : Within n (k + j) := within_mono hw (by omega)
    obtain ⟨a, _, hra, hsa⟩ := h.2 (k + j) (by simpa [Nat.add_assoc] using hw)
    have := hher a (hra ▸ ih hw')
    rw [hsa] at this
    simpa [Nat.add_assoc] using this

end A251102760P

open OMA.S_arxiv_2511_02760 A251102760P in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02760.main := by
  intro V E r s H hher hsat
  constructor
  · intro hU
    constructor
    · intro n v e hp hinj hend
      have hend' : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ (Set.univ : Set V) := by
        intro m hm a ha
        exfalso
        have hvm : v m ∈ H := hp.1 m (by rw [hm]; exact (within_some m m).mpr le_rfl)
        exact hend m hm a ha (hher a (ha ▸ hvm))
      obtain ⟨m', w, f, hw, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, k, hk, hf⟩ :=
        hU n v e (path_mono hp (Set.subset_univ _)) hinj hend'
      refine ⟨m', w, f, ⟨fun l hl => ?_, hw.2⟩, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, k, hk, hf⟩
      have := prop hher hw 0 (by rw [hw0]; exact hp.1 i hi) l (by simpa using hl)
      simpa using this
    · intro n v e hp hinj hend
      have hend' : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ (Set.univ : Set V) := by
        intro m hm a ha
        exfalso
        have hvm : v m ∈ Hᶜ := hp.1 m (by rw [hm]; exact (within_some m m).mpr le_rfl)
        apply hvm
        apply hsat (v m) ⟨a, ha⟩
        intro b hb
        have := hend m hm b hb
        simpa using this
      obtain ⟨m', w, f, hw, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, k, hk, hf⟩ :=
        hU n v e (path_mono hp (Set.subset_univ _)) hinj hend'
      refine ⟨m', w, f, ⟨fun l hl => ?_, hw.2⟩, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, k, hk, hf⟩
      intro hwl
      have hlm : l ≤ m' := (within_some m' l).mp hl
      have := prop hher hw l hwl (m' - l) (by rw [within_some]; omega)
      rw [show l + (m' - l) = m' by omega, hwm] at this
      exact hp.1 j hj this
  · rintro ⟨hH, hHc⟩ n v e hp hinj hend
    have hnoedge : ∀ m, n = some m → ∀ a, r a ≠ v m := by
      intro m hm a ha
      exact hend m hm a ha (Set.mem_univ _)
    classical
    by_cases hex : ∃ k, Within n k ∧ v k ∈ H
    · let k := Nat.find hex
      have hk : Within n k ∧ v k ∈ H := Nat.find_spec hex
      have hmin : ∀ l < k, v l ∉ H := by
        intro l hl hvl
        exact Nat.find_min hex hl ⟨within_mono hk.1 hl.le, hvl⟩
      let n' : Option ℕ := n.map (fun m => m - k)
      have hW : ∀ i, Within n' i ↔ Within n (k + i) := by
        intro i
        cases hn : n with
        | none => simp [n', hn, within_none]
        | some m =>
          have hkm : k ≤ m := by
            have := hk.1
            rw [hn, within_some] at this
            exact this
          simp only [n', hn, Option.map_some, within_some]
          omega
      have hp' : PathIn r s H n' (fun i => v (k + i)) (fun i => e (k + i)) := by
        refine ⟨fun i hi => prop hher hp k hk.2 i ((hW i).mp hi), fun i hi => ?_⟩
        have := hp.2 (k + i) (by have := (hW (i + 1)).mp hi; simpa [Nat.add_assoc] using this)
        simpa [Nat.add_assoc] using this
      have hinj' : Set.InjOn (fun i => v (k + i)) {i | Within n' i} := by
        intro i hi j hj hij
        have := hinj ((hW i).mp hi) ((hW j).mp hj) hij
        omega
      have hend' : ∀ m, n' = some m → ∀ a, r a = v (k + m) → s a ∉ H := by
        intro m hm a ha
        exfalso
        cases hn : n with
        | none => simp [n', hn] at hm
        | some M =>
          have hkm : k ≤ M := by
            have := hk.1
            rw [hn, within_some] at this
            exact this
          simp only [n', hn, Option.map_some, Option.some.injEq] at hm
          have : k + m = M := by omega
          rw [this] at ha
          exact hnoedge M hn a ha
      obtain ⟨m', w, f, hw, ⟨i, hi, hw0⟩, ⟨j, hj, hwm⟩, k0, hk0, hf⟩ :=
        hH n' (fun i => v (k + i)) (fun i => e (k + i)) hp' hinj' hend'
      refine ⟨m', w, f, path_mono hw (Set.subset_univ _), ⟨k + i, (hW i).mp hi, hw0⟩,
        ⟨k + j, (hW j).mp hj, hwm⟩, k0, hk0, fun l hl => ?_⟩
      by_cases hlk : k ≤ l
      · obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hlk
        exact hf l' ((hW (l' + 1)).mpr (by simpa [Nat.add_assoc] using hl))
      · push Not at hlk
        intro hfe
        obtain ⟨a, ha, hra, _⟩ := hw.2 k0 ((within_some m' (k0 + 1)).mpr hk0)
        obtain ⟨b, hb, hrb, _⟩ := hp.2 l hl
        rw [ha, hb, Option.some.injEq] at hfe
        subst hfe
        have hwk : w k0 ∈ H := hw.1 k0 ((within_some m' k0).mpr hk0.le)
        rw [← hra, hrb] at hwk
        exact hmin l hlk hwk
    · push Not at hex
      have hpc : PathIn r s Hᶜ n v e := ⟨fun i hi => hex i hi, hp.2⟩
      have hend' : ∀ m, n = some m → ∀ a, r a = v m → s a ∉ Hᶜ := by
        intro m hm a ha
        exact absurd ha (hnoedge m hm a)
      obtain ⟨m', w, f, hw, hi, hj, k0, hk0, hf⟩ := hHc n v e hpc hinj hend'
      exact ⟨m', w, f, path_mono hw (Set.subset_univ _), hi, hj, k0, hk0, hf⟩
