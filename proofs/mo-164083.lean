import OMAStatements.S_mo_164083

namespace OMA.P_mo_164083
open OMA.S_mo_164083

variable {n : ℕ} (F : Rows n)

theorem le_upper (i t : Fin (n + 1)) : F i t ≤ upper F i t :=
  Finset.le_sup' (fun j => F j t) (Finset.mem_Ici.mpr le_rfl)

theorem lower_le (i t : Fin (n + 1)) : lower F i t ≤ F i t :=
  Finset.inf'_le (fun j => F j t) (Finset.mem_Iic.mpr le_rfl)

theorem upper_le_iff (i t : Fin (n + 1)) (c : ℝ) :
    upper F i t ≤ c ↔ ∀ j, i ≤ j → F j t ≤ c := by
  constructor
  · intro h j hj
    exact le_trans (Finset.le_sup' (fun j => F j t) (Finset.mem_Ici.mpr hj)) h
  · intro h
    exact Finset.sup'_le _ _ (fun j hj => h j (Finset.mem_Ici.mp hj))

theorem le_lower_iff (i t : Fin (n + 1)) (c : ℝ) :
    c ≤ lower F i t ↔ ∀ j, j ≤ i → c ≤ F j t := by
  constructor
  · intro h j hj
    exact le_trans h (Finset.inf'_le (fun j => F j t) (Finset.mem_Iic.mpr hj))
  · intro h
    exact Finset.le_inf' _ _ (fun j hj => h j (Finset.mem_Iic.mp hj))

theorem project_anti (t : Fin (n + 1)) : Antitone (fun i => project F i t) := by
  intro i i' hii'
  have h1 : upper F i' t ≤ upper F i t :=
    (upper_le_iff F i' t _).2 fun j hj => (upper_le_iff F i t (upper F i t)).1 le_rfl j (hii'.trans hj)
  have h2 : lower F i' t ≤ lower F i t :=
    (le_lower_iff F i t _).2 fun j hj => (le_lower_iff F i' t (lower F i' t)).1 le_rfl j (hj.trans hii')
  simp only [project]
  linarith

end OMA.P_mo_164083

open OMA.P_mo_164083 OMA.S_mo_164083 in
theorem OMA.solution : type_of% @OMA.S_mo_164083.main := by
  intro n F hF
  obtain ⟨hb, hmono, hlast⟩ := hF
  have hu1 : ∀ i t, upper F i t ≤ 1 := fun i t => (upper_le_iff F i t 1).2 fun j _ => (hb j t).2
  have hl0 : ∀ i t, 0 ≤ lower F i t := fun i t => (le_lower_iff F i t 0).2 fun j _ => (hb j t).1
  have hlu : ∀ i t, lower F i t ≤ upper F i t := fun i t => (lower_le F i t).trans (le_upper F i t)
  have hum : ∀ i t t', t ≤ t' → upper F i t ≤ upper F i t' := fun i t t' htt' =>
    (upper_le_iff F i t _).2 fun j hj => (hmono j htt').trans ((upper_le_iff F i t' _).1 le_rfl j hj)
  have hlm : ∀ i t t', t ≤ t' → lower F i t ≤ lower F i t' := fun i t t' htt' =>
    (le_lower_iff F i t' _).2 fun j hj => ((le_lower_iff F i t _).1 le_rfl j hj).trans (hmono j htt')
  have hul : ∀ i, upper F i (Fin.last n) = 1 := fun i =>
    le_antisymm (hu1 i _) ((hlast i).symm.le.trans (le_upper F i _))
  have hll : ∀ i, lower F i (Fin.last n) = 1 := fun i =>
    le_antisymm ((lower_le F i _).trans (hlast i).le) ((le_lower_iff F i _ 1).2 fun j _ => (hlast j).ge)
  have key : ∀ ε : ℝ, (∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) → Within F (project F) ε := by
    intro ε h i t
    have h1 : upper F i t ≤ lower F i t + 2 * ε := by
      rw [upper_le_iff]
      intro j hj
      have : F j t - 2 * ε ≤ lower F i t := by
        rw [le_lower_iff]
        intro j' hj'
        have := h j' j t (hj'.trans hj)
        linarith
      linarith
    have h2 := le_upper F i t
    have h3 := lower_le F i t
    simp only [project]
    rw [abs_le]
    constructor <;> linarith
  refine ⟨⟨fun i t => ⟨?_, ?_⟩, fun i t t' htt' => ?_, fun i => ?_⟩, fun t => project_anti F t,
    fun ε _ => ⟨⟨key ε, ?_⟩, ?_⟩⟩
  · simp only [project]; linarith [hl0 i t, hlu i t]
  · simp only [project]; linarith [hu1 i t, hlu i t]
  · simp only [project]; linarith [hum i t t' htt', hlm i t t' htt']
  · simp only [project, hul, hll]; norm_num
  · intro hW i j t hij
    have a1 := hW i t
    have a2 := hW j t
    have a3 := project_anti F t hij
    rw [abs_le] at a1 a2
    simp only at a3
    linarith [a1.1, a1.2, a2.1, a2.2]
  · intro G _ hGm hW
    apply key
    intro i j t hij
    have a1 := hW i t
    have a2 := hW j t
    have a3 := hGm t hij
    rw [abs_le] at a1 a2
    simp only at a3
    linarith [a1.1, a1.2, a2.1, a2.2]
