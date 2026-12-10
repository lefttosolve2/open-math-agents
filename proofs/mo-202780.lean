import OMAStatements.S_mo_202780
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202780.main) := by
  intro h
  have hcont : ContinuousConstSMul (Equiv.Perm (Fin 2)) (Fin 2) := ⟨fun _ => continuous_of_discreteTopology⟩
  have hprim : OMA.S_mo_202780.TopPrimitive (Equiv.Perm (Fin 2)) (Fin 2) := by
    rintro P ⟨hP1, hdisj, hinv, hdense⟩ ⟨hcard, hnot⟩
    apply hnot
    intro U hU
    obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.1 hcard
    obtain ⟨W, hW, hWU⟩ : ∃ W ∈ P, W ≠ U := by
      by_cases haU : a = U
      · exact ⟨b, hb, fun hbU => hab (haU.trans hbU.symm)⟩
      · exact ⟨a, ha, haU⟩
    obtain ⟨x, hx⟩ := (hP1 U hU).2
    obtain ⟨w, hw⟩ := (hP1 W hW).2
    have hd : Disjoint U W := hdisj hU hW hWU.symm
    refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩⟩
    have h1 : y ≠ w := fun e => Set.disjoint_left.1 hd hy (e ▸ hw)
    have h2 : x ≠ w := fun e => Set.disjoint_left.1 hd hx (e ▸ hw)
    apply Fin.ext
    have := Fin.val_ne_of_ne h1
    have := Fin.val_ne_of_ne h2
    have := y.isLt
    have := x.isLt
    have := w.isLt
    omega
  obtain ⟨_, hU⟩ := (h (Equiv.Perm (Fin 2)) (Fin 2)).1 hprim
  obtain ⟨g, hg1, ⟨z, hz1, hz2⟩⟩ := hU {0} (isOpen_discrete _) ⟨0, rfl⟩
  rw [Set.smul_set_singleton] at hg1 hz1
  rw [Set.mem_singleton_iff] at hz1 hz2
  apply hg1
  rw [← hz1, hz2]