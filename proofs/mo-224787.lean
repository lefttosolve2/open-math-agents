import OMAStatements.S_mo_224787
import Mathlib

/-!
# Some color is shared by at least `1 + (n - 1) / m` vertices

Fix the vertex `0`. Every vertex shares a color with it, so counting the pairs (color `c` of
vertex `0`, vertex `i` with `c ∈ f i`) in two ways gives
`∑ c ∈ f 0, d c ≥ |f 0| + (n - 1)`, where `d c` is the number of vertices having the color `c`.
For a color `c` of vertex `0` with `d c` maximal, `|f 0| * d c ≥ |f 0| + (n - 1)`, and since
`1 ≤ |f 0| ≤ m` this gives `m * d c ≥ m + (n - 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_224787.main := by
  intro n m f hn hm hint
  obtain ⟨i0, i1, h01⟩ : ∃ i0 i1 : Fin n, i0 ≠ i1 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hk : 0 < (f i0).card := by
    obtain ⟨c, hc⟩ := hint i0 i1 h01
    exact Finset.card_pos.mpr ⟨c, (Finset.mem_inter.mp hc).1⟩
  have e : ∑ c ∈ f i0, (Finset.univ.filter (fun i => c ∈ f i)).card =
      ∑ i : Fin n, ((f i0).filter (fun c => c ∈ f i)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun c i => c ∈ f i)
  have hlow : ∑ i : Fin n, (if i = i0 then (f i0).card else 1) ≤
      ∑ i : Fin n, ((f i0).filter (fun c => c ∈ f i)).card := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h
    · subst h
      rw [Finset.filter_true_of_mem (fun c hc => hc)]
    · obtain ⟨c, hc⟩ := hint i0 i (Ne.symm h)
      exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hc).1,
        (Finset.mem_inter.mp hc).2⟩⟩
  have e2 : ∑ i : Fin n, (if i = i0 then (f i0).card else 1) = (f i0).card + (n - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), if_pos rfl]
    congr 1
    rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))]
    simp
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (f i0)
    (fun c => (Finset.univ.filter (fun i => c ∈ f i)).card) (Finset.card_pos.mp hk)
  refine ⟨c, ?_⟩
  have hs : ∑ x ∈ f i0, (Finset.univ.filter (fun i => x ∈ f i)).card ≤
      (f i0).card * (Finset.univ.filter (fun i => c ∈ f i)).card := by
    calc ∑ x ∈ f i0, (Finset.univ.filter (fun i => x ∈ f i)).card
        ≤ ∑ x ∈ f i0, (Finset.univ.filter (fun i => c ∈ f i)).card := Finset.sum_le_sum hmax
      _ = (f i0).card * (Finset.univ.filter (fun i => c ∈ f i)).card := by simp
  have hkm := hm i0
  obtain ⟨D, hD⟩ : ∃ D, D = (Finset.univ.filter (fun i => c ∈ f i)).card := ⟨_, rfl⟩
  rw [← hD] at hs ⊢
  have h1 : (f i0).card + (n - 1) ≤ (f i0).card * D := by omega
  have hD1 : 1 ≤ D := by
    by_contra hcon
    have hD0 : D = 0 := by omega
    rw [hD0] at h1
    omega
  obtain ⟨t, rfl⟩ : ∃ t, D = t + 1 := ⟨D - 1, by omega⟩
  have h2 : (f i0).card * (t + 1) = (f i0).card * t + (f i0).card := by ring
  have h3 : (f i0).card * t ≤ m * t := Nat.mul_le_mul_right t hkm
  have h4 : m * (t + 1) = m * t + m := by ring
  omega
