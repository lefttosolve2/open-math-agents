import OMAStatements.S_mo_127106
import Mathlib

theorem OMA.aux_mem (w y : FreeGroup (Fin 2)) :
    w * (y * w⁻¹ * y⁻¹) ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) := by
  have hw : w ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) :=
    Subgroup.subset_normalClosure (Set.mem_singleton w)
  exact mul_mem hw (Subgroup.normalClosure_normal.conj_mem _ (inv_mem hw) y)

theorem OMA.aux_conj {G : Type*} [Group G] (f : G →* Multiplicative ℤ) (a b : G)
    (h : IsConj a b) : f a = f b := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  rw [← hg, map_mul, map_mul, map_inv, mul_comm (f g) (f a), mul_inv_cancel_right]

theorem OMA.aux_ne : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd (1 : ℤ) := by
  intro h
  have h2 := congrArg Multiplicative.toAdd h
  simp at h2

theorem OMA.aux_not {G : Type*} [Group G] (f : G →* Multiplicative ℤ) (a b : G)
    (ha : f a = 1) (hb : f b = Multiplicative.ofAdd (1 : ℤ)) :
    ¬ IsConj a b ∧ ¬ IsConj a b⁻¹ := by
  constructor
  · intro h
    have h1 := OMA.aux_conj f a b h
    rw [ha, hb] at h1
    exact OMA.aux_ne h1
  · intro h
    have h1 := OMA.aux_conj f a b⁻¹ h
    rw [ha, map_inv, hb] at h1
    apply OMA.aux_ne
    have h3 := congrArg (fun t => t⁻¹) h1
    simpa using h3

theorem OMA.aux_perm : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap (0 : Fin 3) 1)⁻¹ *
    (Equiv.swap (1 : Fin 3) 2)⁻¹ ≠ 1 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  have hid : OMA.S_mo_127106.c = OMA.S_mo_127106.w *
      (OMA.S_mo_127106.y * OMA.S_mo_127106.w⁻¹ * OMA.S_mo_127106.y⁻¹) := by
    unfold OMA.S_mo_127106.c OMA.S_mo_127106.w
    group
  let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift (fun i : Fin 2 => if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1)
  have hfx : f OMA.S_mo_127106.x = Multiplicative.ofAdd (1 : ℤ) := by
    simp [f, OMA.S_mo_127106.x]
  have hfy : f OMA.S_mo_127106.y = 1 := by
    simp [f, OMA.S_mo_127106.y]
  have hfc : f OMA.S_mo_127106.c = 1 := by
    simp [OMA.S_mo_127106.c, map_mul, map_inv, hfx, hfy]
  have hfw : f OMA.S_mo_127106.w = Multiplicative.ofAdd (1 : ℤ) := by
    simp [OMA.S_mo_127106.w, map_mul, map_pow, hfx, hfy]
  have h34 := OMA.aux_not f OMA.S_mo_127106.c OMA.S_mo_127106.w hfc hfw
  refine ⟨?_, ?_, h34.1, h34.2⟩
  · have key := OMA.aux_mem OMA.S_mo_127106.w OMA.S_mo_127106.y
    rw [← hid] at key
    exact key
  · intro h
    let p : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift (fun i : Fin 2 =>
        if i = 0 then (Equiv.swap (0 : Fin 3) 1) else (Equiv.swap (1 : Fin 3) 2))
    have hp : p OMA.S_mo_127106.c = 1 := by rw [h, map_one]
    have hpx : p OMA.S_mo_127106.x = Equiv.swap (0 : Fin 3) 1 := by
      simp [p, OMA.S_mo_127106.x]
    have hpy : p OMA.S_mo_127106.y = Equiv.swap (1 : Fin 3) 2 := by
      simp [p, OMA.S_mo_127106.y]
    apply OMA.aux_perm
    rw [← hp]
    unfold OMA.S_mo_127106.c
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hpx, hpy]
