import OMAStatements.S_mo_257153
import Mathlib

namespace OMA.S_mo_257153

private theorem prefRefl (s : BinString) : s <+: s := ⟨[], by simp⟩

private theorem sound {s : BinString} {U : Set BinString} (h : Cover s U) : DenseCover s U := by
  induction h with
  | mem h => exact fun t ht => ⟨t, prefRefl t, _, h, ht⟩
  | down hst _ ih => exact fun t ht => ih t (hst.trans ht)
  | ax f _ ih =>
    intro t ht
    obtain ⟨w, hw, u, hu, huw⟩ := ih t ht (f.val t) (prefRefl _)
    exact ⟨w, (f.property t ht).trans hw, u, hu, huw⟩

private theorem complete {s : BinString} {U : Set BinString} (h : DenseCover s U) : Cover s U := by
  classical
  let f : BinString → BinString := fun t => if ht : s <+: t then (h t ht).choose else t
  have hf (t : BinString) (ht : s <+: t) : t <+: f t ∧ ∃ u ∈ U, u <+: f t := by
    simpa [f, ht] using (h t ht).choose_spec
  apply Cover.ax ⟨f, fun t ht => (hf t ht).1⟩
  intro t ht
  obtain ⟨u, hu, hp⟩ := (hf t ht).2
  exact Cover.down hp (Cover.mem hu)

private theorem cut {s : BinString} {U V : Set BinString} (h : Cover s U)
    (hv : ∀ u ∈ U, Cover u V) : Cover s V := by
  induction h with
  | mem h => exact hv _ h
  | down hst _ ih => exact Cover.down hst (ih hv)
  | ax f _ ih => exact Cover.ax f (fun t ht => ih t ht hv)

private theorem noPoint (P : Set BinString) (h : IsPoint P) : False := by
  classical
  obtain ⟨hr, hd, hc⟩ := h
  have child (t : BinString) : ¬ (t ++ [false] ∈ P ∧ t ++ [true] ∈ P) := by
    rintro ⟨h₀, h₁⟩
    obtain ⟨w, _, hw₀, hw₁⟩ := hd _ _ h₀ h₁
    rcases hw₁ with ⟨v, hv⟩
    rw [← hv, List.append_assoc, List.prefix_append_right_inj] at hw₀
    simp at hw₀
  have hc' : DenseCover [] (Pᶜ) := by
    intro t _
    by_cases h₀ : t ++ [false] ∈ P
    · exact ⟨t ++ [true], List.prefix_append _ _, _, fun h₁ => child t ⟨h₀, h₁⟩, prefRefl _⟩
    · exact ⟨t ++ [false], List.prefix_append _ _, _, h₀, prefRefl _⟩
  obtain ⟨u, hu, hnot⟩ := hc [] (Pᶜ) hr (complete hc')
  exact hnot hu

end OMA.S_mo_257153

open OMA.S_mo_257153 in
theorem OMA.solution : type_of% @OMA.S_mo_257153.main := by
  refine ⟨fun _ _ => ⟨sound, complete⟩, fun _ _ _ => cut, ?_, ?_, ?_, ?_⟩
  · intro s t U hts h
    apply complete
    intro q hsq
    obtain ⟨w, hwq, u, hu, huw⟩ := sound h q (hts.trans hsq)
    exact ⟨w, hwq, w, ⟨u, hu, hsq.trans hwq, huw⟩, prefRefl w⟩
  · intro s h
    obtain ⟨_, _, u, hu, _⟩ := sound h s (prefRefl s)
    exact hu
  · intro s _
    exact Set.mem_univ s
  · rintro ⟨P, hp⟩
    exact noPoint P hp
