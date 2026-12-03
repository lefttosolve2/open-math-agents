import OMAStatements.S_mo_98861
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic

namespace D8WeakAP
open Set Filter Topology

def HasMonoWAP (k N : ℕ) (color : ℕ → Bool) : Prop :=
  ∃ (x : Fin k → ℕ) (d : ℕ) (b : Bool),
    StrictMono x ∧ (∀ i, 1 ≤ x i ∧ x i ≤ N ∧ color (x i) = b) ∧
      ∀ i j : Fin k, j.val = i.val + 1 → x j - x i = 1 ∨ x j - x i = d

set_option maxHeartbeats 100000 in
theorem exists_wap (k : ℕ) (hk : 1 ≤ k) (color : ℕ → Bool) : ∃ N, HasMonoWAP k N color := by
  obtain ⟨a, ha, b, col, hcol⟩ :=
    Combinatorics.exists_mono_homothetic_copy (Finset.Icc 1 k) color
  let x : Fin k → ℕ := fun i => a * (i.val + 1) + b
  refine ⟨a * k + b, x, a, col, ?_, ?_, ?_⟩
  · intro i j hij
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hij) ha) b
  · intro i
    have hi : i.val + 1 ∈ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp [x]
      have hpos : 0 < a * (i.val + 1) := Nat.mul_pos ha (Nat.succ_pos _)
      exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos (Nat.le_add_right _ _))
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left a (Finset.mem_Icc.mp hi).2) b
    · simpa [x, nsmul_eq_mul] using hcol (i.val + 1) hi
  · intro i j hij
    right
    have he : x j = x i + a := by dsimp [x]; rw [hij]; ring
    rw [he, Nat.add_sub_cancel_left]

theorem wap_mono {k M N : ℕ} (hMN : M ≤ N) {color : ℕ → Bool}
    (h : HasMonoWAP k M color) : HasMonoWAP k N color := by
  rcases h with ⟨x, d, b, hx, hb, hg⟩
  exact ⟨x, d, b, hx, fun i => ⟨(hb i).1, (hb i).2.1.trans hMN, (hb i).2.2⟩, hg⟩

theorem event_open (k N : ℕ) : IsOpen {color : ℕ → Bool | HasMonoWAP k N color} := by
  rw [isOpen_iff_mem_nhds]
  rintro color ⟨x, d, b, hx, hb, hg⟩
  have hi (i : Fin k) : ∀ᶠ c : ℕ → Bool in 𝓝 color, c (x i) = b := by
    have ho : IsOpen {c : ℕ → Bool | c (x i) = b} :=
      (isOpen_discrete ({b} : Set Bool)).preimage
        (show Continuous (fun c : ℕ → Bool => c (x i)) from continuous_apply (x i))
    exact ho.mem_nhds (hb i).2.2
  filter_upwards [Filter.eventually_all.mpr hi] with c hc
  exact ⟨x, d, b, hx, fun i => ⟨(hb i).1, (hb i).2.1, hc i⟩, hg⟩

theorem uniform_bound (k : ℕ) (hk : 1 ≤ k) : ∃ B, ∀ color, HasMonoWAP k B color := by
  classical
  let U : ℕ → Set (ℕ → Bool) := fun N => {color | HasMonoWAP k N color}
  have hcover : (univ : Set (ℕ → Bool)) ⊆ ⋃ N, U N := by
    intro color _
    obtain ⟨N, hN⟩ := exists_wap k hk color
    exact mem_iUnion.mpr ⟨N, hN⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun N => event_open k N) hcover
  refine ⟨s.sup id, fun color => ?_⟩
  obtain ⟨N, hNs, hN⟩ := mem_iUnion₂.mp (hs (mem_univ color))
  exact wap_mono (Finset.le_sup hNs) hN

theorem count_bound (k t : ℕ) (hk : 1 ≤ k) : ∃ B : ℕ,
    ∀ (N : ℕ) (color : ℕ → Bool) (b : Bool), ¬ HasMonoWAP k N color →
      ((Finset.Icc 1 N).filter fun a =>
        ∀ i : Fin t, a + i.val ≤ N ∧ color (a + i.val) = b).card ≤ B := by
  obtain ⟨B, hB⟩ := uniform_bound k hk
  refine ⟨B, fun N color b hnot => ?_⟩
  have hNB : N ≤ B := by
    by_contra hn
    have hBN : B ≤ N := by omega
    exact hnot (wap_mono hBN (hB color))
  calc
    _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ ≤ N := by simp [Nat.card_Icc]
    _ ≤ B := hNB

end D8WeakAP

/-- The nonquantitative counting bound follows from a uniform Ramsey prefix bound. -/
theorem OMA.solution : type_of% @OMA.S_mo_98861.main := by
  intro k t hk ht
  exact D8WeakAP.count_bound k t hk
