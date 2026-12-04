import OMAStatements.S_mo_355222
import Mathlib

/-!
Proof of MathOverflow 355222 as stated: `M(κ) → BW(κ)` for every `κ`, but `M(κ) → BW_gloss(κ)`
fails.

**`M → BW`.** Let `f` be pointwise bounded and take the infinite `A` given by `M`. Along `A`
each coordinate is eventually monotone (or antitone) and bounded. So it converges to the supremum
(or infimum) of its tail along `A`.

**`¬ (M → BW_gloss)`.** Take `κ = Unit`. `M(Unit)` is the classical fact that every real
sequence has a monotone subsequence (`exists_increasing_or_nonincreasing_subseq`). The sequence
`f_n = n` has each `f_n` bounded on `κ`. It has no convergent subsequence, since it tends to
`+∞` along every infinite `A`.
-/

open OMA.S_mo_355222
open Filter Topology

namespace OMA.P355222

lemma tendsto_of_mono {u : ℕ → ℝ} {A : Set ℕ} (hA : A.Infinite) (N : ℕ) (C : ℝ)
    (hC : ∀ n, |u n| ≤ C) (hm : MonotoneOn u (A ∩ Set.Ici N)) :
    ∃ l, Tendsto u (atTop ⊓ 𝓟 A) (𝓝 l) := by
  set S := u '' (A ∩ Set.Ici N) with hS
  have hne : S.Nonempty := by
    obtain ⟨n, hnA, hnN⟩ := hA.exists_gt N
    exact ⟨u n, n, ⟨hnA, hnN.le⟩, rfl⟩
  have hbdd : BddAbove S := ⟨C, by rintro _ ⟨n, -, rfl⟩; exact (abs_le.mp (hC n)).2⟩
  refine ⟨sSup S, tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩⟩
  · obtain ⟨_, ⟨n0, hn0, rfl⟩, han0⟩ := exists_lt_of_lt_csSup hne ha
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop n0] with n hn hnA
    have hnmem : n ∈ A ∩ Set.Ici N := ⟨hnA, le_trans (Set.mem_Ici.mp hn0.2) hn⟩
    exact lt_of_lt_of_le han0 (hm hn0 hnmem hn)
  · rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop N] with n hn hnA
    exact lt_of_le_of_lt (le_csSup hbdd ⟨n, ⟨hnA, hn⟩, rfl⟩) hb

lemma tendsto_of_anti {u : ℕ → ℝ} {A : Set ℕ} (hA : A.Infinite) (N : ℕ) (C : ℝ)
    (hC : ∀ n, |u n| ≤ C) (hm : AntitoneOn u (A ∩ Set.Ici N)) :
    ∃ l, Tendsto u (atTop ⊓ 𝓟 A) (𝓝 l) := by
  obtain ⟨l, hl⟩ := tendsto_of_mono (u := fun n => -u n) hA N C
    (fun n => by simpa [abs_neg] using hC n) hm.neg
  exact ⟨-l, by simpa using hl.neg⟩

lemma M_unit : M Unit := by
  intro f
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) (fun n => f n ())
  · have hmono : MonotoneOn (fun n => f n ()) (Set.range g ∩ Set.Ici 0) := by
      rintro _ ⟨⟨m, rfl⟩, -⟩ _ ⟨⟨n, rfl⟩, -⟩ hmn
      rcases (g.le_iff_le.mp hmn).lt_or_eq with h | h
      · exact (hg m n h).le
      · rw [h]
    exact ⟨Set.range g, Set.infinite_range_of_injective g.injective,
      fun α => ⟨0, Or.inl (by cases α; exact hmono)⟩⟩
  · have hanti : AntitoneOn (fun n => f n ()) (Set.range g ∩ Set.Ici 0) := by
      rintro _ ⟨⟨m, rfl⟩, -⟩ _ ⟨⟨n, rfl⟩, -⟩ hmn
      rcases (g.le_iff_le.mp hmn).lt_or_eq with h | h
      · exact not_lt.mp (hg m n h)
      · rw [h]
    exact ⟨Set.range g, Set.infinite_range_of_injective g.injective,
      fun α => ⟨0, Or.inr (by cases α; exact hanti)⟩⟩

end OMA.P355222

open OMA.P355222 in
theorem OMA.solution : type_of% @OMA.S_mo_355222.main := by
  refine ⟨fun κ hM f hb => ?_, fun H => ?_⟩
  · obtain ⟨A, hA, hmono⟩ := hM f
    refine ⟨A, hA, fun α => ?_⟩
    obtain ⟨C, hC⟩ := hb α
    obtain ⟨N, hN | hN⟩ := hmono α
    · exact tendsto_of_mono hA N C hC hN
    · exact tendsto_of_anti hA N C hC hN
  · obtain ⟨A, hA, hconv⟩ := H Unit M_unit (fun n _ => (n : ℝ))
      (fun n => ⟨n, fun _ => by simp⟩)
    obtain ⟨l, hl⟩ := hconv ()
    have hbot : (atTop ⊓ 𝓟 A).NeBot :=
      frequently_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr hA)
    have htop : Tendsto (fun n : ℕ => (n : ℝ)) (atTop ⊓ 𝓟 A) atTop :=
      tendsto_natCast_atTop_atTop.mono_left inf_le_left
    exact not_tendsto_nhds_of_tendsto_atTop htop l hl
