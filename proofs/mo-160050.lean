import OMAStatements.S_mo_160050
import Mathlib

open OMA.S_mo_160050 in
theorem OMA.key_lt (key : Sheet) (q : Fin 100) (v : Fin 6) (hv : v ≠ 0) :
    score key (fun _ => 0) < score key (Function.update (fun _ => 0) q v) ↔ key q = v := by
  unfold score
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  have hrest : ∑ x ∈ Finset.univ.erase q, (if Function.update (fun _ => (0 : Fin 6)) q v x = key x then 1 else 0)
      = ∑ x ∈ Finset.univ.erase q, (if (0 : Fin 6) = key x then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest]
  simp only [Function.update_self]
  by_cases h1 : key q = v
  · subst h1
    have : (0 : Fin 6) ≠ key q := fun h => hv h.symm
    simp [this]
  · have h2 : ¬ v = key q := fun h => h1 h.symm
    simp only [h2, if_false, h1, iff_false, not_lt]
    split_ifs <;> omega

open OMA.S_mo_160050 in
theorem OMA.decode_eq (key : Sheet) (j : Fin 100) (hj : j.val < 91) :
    decode (fun p => score key (probe p)) j = key j := by
  have hq : question ⟨j.val, hj⟩ = j := Fin.ext rfl
  have hfilt : (Finset.univ.filter fun c : Fin 5 => score key (probe none) < score key (probe (some (⟨j.val, hj⟩, c))))
      = Finset.univ.filter fun c : Fin 5 => key j = c.succ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, probe, hq]
    exact OMA.key_lt key j c.succ (Fin.succ_ne_zero c)
  suffices H : ∀ s : Finset (Fin 5), s = (Finset.univ.filter fun c : Fin 5 => key j = c.succ) →
      (if h : s.Nonempty then (s.min' h).succ else 0) = key j by
    unfold decode
    simp only [dif_pos hj]
    exact H _ hfilt
  intro s hs'
  subst hs'
  by_cases h0 : key j = 0
  · have he : (Finset.univ.filter fun c : Fin 5 => key j = c.succ) = ∅ := by
      ext c; simp [h0, (Fin.succ_ne_zero c).symm]
    rw [dif_neg (by rw [he]; simp), h0]
  · obtain ⟨c0, hc0⟩ := Fin.exists_succ_eq.mpr h0
    have hs : (Finset.univ.filter fun c : Fin 5 => key j = c.succ) = {c0} := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ← hc0]
      exact ⟨fun h => (Fin.succ_injective _ h).symm, fun h => h ▸ rfl⟩
    rw [dif_pos (by rw [hs]; simp)]
    simp only [hs, Finset.min'_singleton, hc0]

open OMA.S_mo_160050 in
theorem OMA.solution : type_of% @OMA.S_mo_160050.main := by
  refine ⟨by simp, fun key => ?_⟩
  have hle : (∑ i : Fin 100, if i.val < 91 then 1 else 0) ≤ score key (decode (fun p => score key (probe p))) := by
    unfold score
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.val < 91
    · have h := OMA.decode_eq key i hi
      unfold score at h
      rw [if_pos h, if_pos hi]
    · simp [hi]
  have h91 : (∑ i : Fin 100, if i.val < 91 then 1 else 0) = 91 := by decide
  omega
