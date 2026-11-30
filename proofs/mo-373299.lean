import OMAStatements.S_mo_373299
import Mathlib

theorem OMA.S373299_mem (m : Fin 6 → Fin 6) (S : Finset (Fin 6)) (v : Fin 6) :
    v ∈ OMA.S_mo_373299.step m S ↔ v ∈ S ∨ m v ∈ S := by
  show v ∈ Finset.univ.filter (fun v => v ∈ S ∨ m v ∈ S) ↔ _
  simp

theorem OMA.S373299_upper (m1 m2 m3 : Fin 6 → Fin 6) (h1 : OMA.S_mo_373299.IsPM m1)
    (h2 : OMA.S_mo_373299.IsPM m2) (h3 : OMA.S_mo_373299.IsPM m3)
    (d12 : ∀ v, m1 v ≠ m2 v) (d23 : ∀ v, m2 v ≠ m3 v) :
    OMA.S_mo_373299.step m3 (OMA.S_mo_373299.step m2 (OMA.S_mo_373299.step m1 {0})) =
      Finset.univ := by
  have inv1 : ∀ v, m1 (m1 v) = v := fun v => (h1 v).1
  have inv2 : ∀ v, m2 (m2 v) = v := fun v => (h2 v).1
  have ha : m1 0 ≠ 0 := (h1 0).2
  have hb : m2 0 ≠ 0 := (h2 0).2
  have hba : m2 0 ≠ m1 0 := fun h => d12 0 h.symm
  have hca : m2 (m1 0) ≠ m1 0 := (h2 (m1 0)).2
  have hc0 : m2 (m1 0) ≠ 0 := by
    intro h
    have e : m2 0 = m1 0 := by
      calc m2 0 = m2 (m2 (m1 0)) := by rw [h]
        _ = m1 0 := inv2 _
    exact d12 0 e.symm
  have hcb : m2 (m1 0) ≠ m2 0 := by
    intro h
    apply ha
    have e := congrArg m2 h
    rwa [inv2, inv2] at e
  have k0 : (0 : Fin 6) ∈ OMA.S_mo_373299.step m2 (OMA.S_mo_373299.step m1 {0}) := by
    simp [OMA.S373299_mem, inv1, inv2]
  have ka : m1 0 ∈ OMA.S_mo_373299.step m2 (OMA.S_mo_373299.step m1 {0}) := by
    simp [OMA.S373299_mem, inv1, inv2]
  have kb : m2 0 ∈ OMA.S_mo_373299.step m2 (OMA.S_mo_373299.step m1 {0}) := by
    simp [OMA.S373299_mem, inv1, inv2]
  have kc : m2 (m1 0) ∈ OMA.S_mo_373299.step m2 (OMA.S_mo_373299.step m1 {0}) := by
    simp [OMA.S373299_mem, inv1, inv2]
  have out : ∀ x, x ∉ OMA.S_mo_373299.step m2 (OMA.S_mo_373299.step m1 {0}) →
      x ≠ 0 ∧ x ≠ m1 0 ∧ x ≠ m2 0 ∧ x ≠ m2 (m1 0) := by
    intro x hx
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction
  ext v
  rw [OMA.S373299_mem]
  simp only [Finset.mem_univ, iff_true]
  by_contra hv
  rw [not_or] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have hm2 : m2 v ∉ OMA.S_mo_373299.step m2 (OMA.S_mo_373299.step m1 {0}) := by
    intro hm
    rw [OMA.S373299_mem, inv2] at hm
    exact hv1 ((OMA.S373299_mem _ _ _).2 hm.symm)
  obtain ⟨o1, o2, o3, o4⟩ := out v hv1
  obtain ⟨p1, p2, p3, p4⟩ := out (m2 v) hm2
  obtain ⟨q1, q2, q3, q4⟩ := out (m3 v) hv2
  have r1 : m2 v ≠ v := (h2 v).2
  have r2 : m3 v ≠ v := (h3 v).2
  have r3 : m2 v ≠ m3 v := d23 v
  have hnd : [0, m1 0, m2 0, m2 (m1 0), v, m2 v, m3 v].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · push Not
      exact ⟨ha.symm, hb.symm, hc0.symm, o1.symm, p1.symm, q1.symm⟩
    · push Not
      exact ⟨hba.symm, hca.symm, o2.symm, p2.symm, q2.symm⟩
    · push Not
      exact ⟨hcb.symm, o3.symm, p3.symm, q3.symm⟩
    · push Not
      exact ⟨o4.symm, p4.symm, q4.symm⟩
    · push Not
      exact ⟨r1.symm, r2.symm⟩
    · exact ⟨r3, not_false⟩
  have hle := hnd.length_le_card
  simp at hle

theorem OMA.solution : type_of% @OMA.S_mo_373299.main := by
  refine ⟨fun m1 m2 m3 h1 h2 h3 d12 _ d23 => OMA.S373299_upper m1 m2 m3 h1 h2 h3 d12 d23, ?_⟩
  refine ⟨![5, 3, 4, 1, 2, 0], ![1, 0, 3, 2, 5, 4], ![4, 2, 1, 5, 0, 3], ?_⟩
  unfold OMA.S_mo_373299.IsPM OMA.S_mo_373299.step
  decide
