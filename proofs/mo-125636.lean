import OMAStatements.S_mo_125636

namespace OMA.S_mo_125636_Proof

open OMA.S_mo_125636
open Classical

section Helpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {C : Set V}

private lemma le_refl' (hC : IsCone C) (x : V) : ConeLE C x x := by
  change x - x ∈ C
  rw [sub_self]
  exact hC.2.1

private lemma le_antisymm' (hC : IsCone C) {x y : V}
    (h1 : ConeLE C x y) (h2 : ConeLE C y x) : x = y := by
  have hsub : y - x = 0 := by
    apply hC.2.2.2.1 _ h1
    unfold ConeLE at h2
    simpa [neg_sub] using h2
  exact (sub_eq_zero.mp hsub).symm

private lemma le_trans' (hC : IsCone C) {x y z : V}
    (h1 : ConeLE C x y) (h2 : ConeLE C y z) : ConeLE C x z := by
  change z - x ∈ C
  have h : z - x = (z - y) + (y - x) := by abel
  rw [h]
  exact hC.2.2.2.2 _ h2 _ h1

omit [NormedSpace ℝ V] in
private lemma le_add_right' {x y : V} (h : ConeLE C x y) (z : V) :
    ConeLE C (x + z) (y + z) := by
  unfold ConeLE at h ⊢
  simpa [add_sub_add_right_eq_sub] using h

omit [NormedSpace ℝ V] in
private lemma le_add_left' {x y : V} (z : V) (h : ConeLE C x y) :
    ConeLE C (z + x) (z + y) := by
  simpa [add_comm] using le_add_right' h z

private lemma add_le_add' (hC : IsCone C) {a b c d : V}
    (h1 : ConeLE C a b) (h2 : ConeLE C c d) : ConeLE C (a + c) (b + d) :=
  le_trans' hC (le_add_right' h1 c) (le_add_left' b h2)

private lemma sub_le_sub' (hC : IsCone C) {a b c d : V}
    (h1 : ConeLE C a b) (h2 : ConeLE C c d) : ConeLE C (a - d) (b - c) := by
  have hneg : ConeLE C (-d) (-c) := by
    unfold ConeLE at h2 ⊢
    simpa [sub_eq_add_neg, add_comm] using h2
  simpa [sub_eq_add_neg] using add_le_add' hC h1 hneg

private lemma smul_le_smul' (hC : IsCone C) {a : ℝ} (ha : 0 ≤ a) {x y : V}
    (h : ConeLE C x y) : ConeLE C (a • x) (a • y) := by
  change a • y - a • x ∈ C
  rw [← smul_sub]
  exact hC.2.2.1 a ha (y - x) h

omit [NormedSpace ℝ V] in
private lemma neg_le_neg' {x y : V} (h : ConeLE C x y) : ConeLE C (-y) (-x) := by
  unfold ConeLE at h ⊢
  simpa [sub_eq_add_neg, add_comm] using h

private lemma nonneg_of_smul_nonneg (hC : IsCone C) {a : ℝ} (ha : 0 < a) {x : V}
    (h : ConeLE C 0 (a • x)) : ConeLE C 0 x := by
  have := smul_le_smul' hC (le_of_lt (inv_pos.mpr ha)) h
  simpa [smul_zero, inv_smul_smul₀ (ne_of_gt ha)] using this

private noncomputable def csup (C : Set V) (hM : Minihedral C) (x y : V) : V :=
  Classical.choose (hM {x, y})

omit [NormedSpace ℝ V] in
private lemma le_csup_left (hM : Minihedral C) (x y : V) :
    ConeLE C x (csup C hM x y) :=
  (Classical.choose_spec (hM {x, y})).1 x (by simp)

omit [NormedSpace ℝ V] in
private lemma le_csup_right (hM : Minihedral C) (x y : V) :
    ConeLE C y (csup C hM x y) :=
  (Classical.choose_spec (hM {x, y})).1 y (by simp)

omit [NormedSpace ℝ V] in
private lemma csup_le (hM : Minihedral C) {x y w : V}
    (hx : ConeLE C x w) (hy : ConeLE C y w) : ConeLE C (csup C hM x y) w := by
  apply (Classical.choose_spec (hM {x, y})).2 w
  intro z hz
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl <;> assumption

private noncomputable def cinf (C : Set V) (hM : Minihedral C) (x y : V) : V :=
  -csup C hM (-x) (-y)

omit [NormedSpace ℝ V] in
private lemma cinf_le_left (hM : Minihedral C) (x y : V) :
    ConeLE C (cinf C hM x y) x := by
  simpa [cinf, neg_neg] using neg_le_neg' (le_csup_left hM (-x) (-y))

omit [NormedSpace ℝ V] in
private lemma cinf_le_right (hM : Minihedral C) (x y : V) :
    ConeLE C (cinf C hM x y) y := by
  simpa [cinf, neg_neg] using neg_le_neg' (le_csup_right hM (-x) (-y))

omit [NormedSpace ℝ V] in
private lemma le_cinf (hM : Minihedral C) {w x y : V}
    (hx : ConeLE C w x) (hy : ConeLE C w y) : ConeLE C w (cinf C hM x y) := by
  have h := csup_le hM (neg_le_neg' hx) (neg_le_neg' hy)
  simpa [cinf, neg_neg] using neg_le_neg' h

private lemma csup_comm (hC : IsCone C) (hM : Minihedral C) (x y : V) :
    csup C hM x y = csup C hM y x :=
  le_antisymm' hC
    (csup_le hM (le_csup_right hM y x) (le_csup_left hM y x))
    (csup_le hM (le_csup_right hM x y) (le_csup_left hM x y))

private lemma cinf_comm (hC : IsCone C) (hM : Minihedral C) (x y : V) :
    cinf C hM x y = cinf C hM y x := by
  simp only [cinf, csup_comm hC hM (-x) (-y)]

private lemma csup_add_right (hC : IsCone C) (hM : Minihedral C) (x y z : V) :
    csup C hM (x + z) (y + z) = csup C hM x y + z := by
  apply le_antisymm' hC
  · exact csup_le hM (le_add_right' (le_csup_left hM x y) z)
      (le_add_right' (le_csup_right hM x y) z)
  · have h1 : ConeLE C x (csup C hM (x + z) (y + z) - z) := by
      simpa [sub_eq_add_neg, add_assoc] using le_add_right' (le_csup_left hM (x + z) (y + z)) (-z)
    have h2 : ConeLE C y (csup C hM (x + z) (y + z) - z) := by
      simpa [sub_eq_add_neg, add_assoc] using le_add_right' (le_csup_right hM (x + z) (y + z)) (-z)
    simpa [sub_add_cancel] using le_add_right' (csup_le hM h1 h2) z

private lemma cinf_add_right (hC : IsCone C) (hM : Minihedral C) (x y z : V) :
    cinf C hM (x + z) (y + z) = cinf C hM x y + z := by
  have h := csup_add_right hC hM (-x) (-y) (-z)
  simp only [cinf]
  rw [show -(x + z) = -x + -z by abel, show -(y + z) = -y + -z by abel, h]
  abel

private lemma cinf_add_left (hC : IsCone C) (hM : Minihedral C) (z x y : V) :
    cinf C hM (z + x) (z + y) = z + cinf C hM x y := by
  simpa [add_comm] using cinf_add_right hC hM x y z

private lemma cinf_add_le (hC : IsCone C) (hM : Minihedral C) {a b u : V}
    (ha : ConeLE C 0 a) (hb : ConeLE C 0 b) (hu : ConeLE C 0 u) :
    ConeLE C (cinf C hM (a + b) u) (cinf C hM a u + cinf C hM b u) := by
  have h1 : ConeLE C (cinf C hM (a + b) u) (a + cinf C hM b u) := by
    rw [← cinf_add_left hC hM a b u]
    apply le_cinf hM (cinf_le_left hM _ _)
    refine le_trans' hC (cinf_le_right hM _ _) ?_
    simpa using le_add_right' ha u
  have h2 : ConeLE C (cinf C hM (a + b) u) (u + cinf C hM b u) := by
    rw [← cinf_add_left hC hM u b u]
    apply le_cinf hM
    · refine le_trans' hC (cinf_le_right hM _ _) ?_
      simpa using le_add_left' u hb
    · refine le_trans' hC (cinf_le_right hM _ _) ?_
      simpa using le_add_left' u hu
  rw [← cinf_add_right hC hM a u (cinf C hM b u)]
  exact le_cinf hM h1 h2

private lemma csup_add_cinf (hC : IsCone C) (hM : Minihedral C) (a b : V) :
    csup C hM a b + cinf C hM a b = a + b := by
  have h1 : csup C hM a b - a = csup C hM 0 (b - a) := by
    rw [sub_eq_add_neg, ← csup_add_right hC hM a b (-a), add_neg_cancel, ← sub_eq_add_neg]
  have h2 : b - cinf C hM a b = csup C hM (b - a) 0 := by
    simp only [cinf, sub_neg_eq_add, add_comm b]
    rw [← csup_add_right hC hM (-a) (-b) b, neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg]
  have heq : csup C hM a b - a = b - cinf C hM a b := by
    rw [h1, h2, csup_comm hC hM 0 (b - a)]
  have h3 : (csup C hM a b - a) + a + cinf C hM a b = (b - cinf C hM a b) + a + cinf C hM a b :=
    congrArg (fun t => t + a + cinf C hM a b) heq
  calc csup C hM a b + cinf C hM a b
      = (csup C hM a b - a) + a + cinf C hM a b := by abel
    _ = (b - cinf C hM a b) + a + cinf C hM a b := h3
    _ = a + b := by abel

private lemma add_eq_csup_of_cinf_eq_zero (hC : IsCone C) (hM : Minihedral C)
    {a b : V} (h : cinf C hM a b = 0) : a + b = csup C hM a b := by
  have := csup_add_cinf hC hM a b
  rw [h, add_zero] at this
  exact this.symm

private lemma smul_csup (hC : IsCone C) (hM : Minihedral C) {c : ℝ} (hc : 0 ≤ c)
    (x y : V) : csup C hM (c • x) (c • y) = c • csup C hM x y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul]
    exact le_antisymm' hC
      (csup_le hM (le_refl' hC 0) (le_refl' hC 0))
      (le_csup_left hM 0 0)
  · apply le_antisymm' hC
    · exact csup_le hM (smul_le_smul' hC hc (le_csup_left hM x y))
        (smul_le_smul' hC hc (le_csup_right hM x y))
    · have h1 : ConeLE C x (c⁻¹ • csup C hM (c • x) (c • y)) := by
        simpa [inv_smul_smul₀ (ne_of_gt hc_pos)] using
          smul_le_smul' hC (le_of_lt (inv_pos.mpr hc_pos)) (le_csup_left hM (c • x) (c • y))
      have h2 : ConeLE C y (c⁻¹ • csup C hM (c • x) (c • y)) := by
        simpa [inv_smul_smul₀ (ne_of_gt hc_pos)] using
          smul_le_smul' hC (le_of_lt (inv_pos.mpr hc_pos)) (le_csup_right hM (c • x) (c • y))
      have h3 := smul_le_smul' hC hc (csup_le hM h1 h2)
      simpa [smul_inv_smul₀ (ne_of_gt hc_pos)] using h3

private noncomputable def cpos (C : Set V) (hM : Minihedral C) (x : V) : V :=
  csup C hM x 0

private noncomputable def cneg (C : Set V) (hM : Minihedral C) (x : V) : V :=
  csup C hM (-x) 0

private noncomputable def cabs (C : Set V) (hM : Minihedral C) (x : V) : V :=
  csup C hM x (-x)

omit [NormedSpace ℝ V] in
private lemma cpos_nonneg (hM : Minihedral C) (x : V) : ConeLE C 0 (cpos C hM x) :=
  le_csup_right hM x 0

omit [NormedSpace ℝ V] in
private lemma cneg_nonneg (hM : Minihedral C) (x : V) : ConeLE C 0 (cneg C hM x) :=
  le_csup_right hM (-x) 0

private lemma cpos_sub_cneg (hC : IsCone C) (hM : Minihedral C) (x : V) :
    cpos C hM x - cneg C hM x = x := by
  have h : cneg C hM x + x = cpos C hM x := by
    calc cneg C hM x + x = csup C hM (-x) 0 + x := rfl
      _ = csup C hM (-x + x) (0 + x) := (csup_add_right hC hM (-x) 0 x).symm
      _ = csup C hM 0 x := by simp
      _ = csup C hM x 0 := csup_comm hC hM 0 x
  exact sub_eq_of_eq_add' h.symm

private lemma smul_le_smul_left' (hC : IsCone C) {a b : ℝ} (hab : a ≤ b) {x : V}
    (hx : ConeLE C 0 x) : ConeLE C (a • x) (b • x) := by
  change b • x - a • x ∈ C
  rw [← sub_smul]
  exact hC.2.2.1 (b - a) (sub_nonneg.mpr hab) x (by simpa [ConeLE, sub_zero] using hx)

private lemma cpos_cinf_cneg (hC : IsCone C) (hM : Minihedral C) (x : V) :
    cinf C hM (cpos C hM x) (cneg C hM x) = 0 := by
  have hneg : cneg C hM x = -x + cpos C hM x := by
    calc cneg C hM x
        = -(cpos C hM x - cneg C hM x) + cpos C hM x := by abel
      _ = -x + cpos C hM x := by rw [cpos_sub_cneg hC hM x]
  rw [hneg]
  conv_lhs => arg 3; rw [← zero_add (cpos C hM x)]
  rw [cinf_add_right hC hM 0 (-x) (cpos C hM x)]
  have h1 : cinf C hM 0 (-x) = -cpos C hM x := by
    simp [cinf, cpos, neg_zero, csup_comm hC hM 0 x]
  rw [h1, neg_add_cancel]

private lemma cabs_nonneg (hC : IsCone C) (hM : Minihedral C) (x : V) :
    ConeLE C 0 (cabs C hM x) := by
  have h1 := le_csup_left hM x (-x)
  have h2 := le_csup_right hM x (-x)
  have h3 := add_le_add' hC h1 h2
  rw [add_neg_cancel] at h3
  have h3' : ConeLE C 0 ((2 : ℝ) • cabs C hM x) := by
    rw [two_smul]
    exact h3
  exact nonneg_of_smul_nonneg hC two_pos h3'

private lemma cabs_neg (hC : IsCone C) (hM : Minihedral C) (x : V) :
    cabs C hM (-x) = cabs C hM x := by
  simp only [cabs, neg_neg, csup_comm hC hM (-x) x]

private lemma cabs_eq_cpos_add_cneg (hC : IsCone C) (hM : Minihedral C) (x : V) :
    cabs C hM x = cpos C hM x + cneg C hM x := by
  have hsup : csup C hM (cpos C hM x) (cneg C hM x) = cabs C hM x := by
    apply le_antisymm' hC
    · apply csup_le hM
      · exact csup_le hM (le_csup_left hM x (-x)) (cabs_nonneg hC hM x)
      · exact csup_le hM (le_csup_right hM x (-x)) (cabs_nonneg hC hM x)
    · exact csup_le hM
        (le_trans' hC (le_csup_left hM x 0) (le_csup_left hM (cpos C hM x) (cneg C hM x)))
        (le_trans' hC (le_csup_left hM (-x) 0) (le_csup_right hM (cpos C hM x) (cneg C hM x)))
  rw [← hsup]
  exact (add_eq_csup_of_cinf_eq_zero hC hM (cpos_cinf_cneg hC hM x)).symm

private lemma cabs_eq_self_of_nonneg (hC : IsCone C) (hM : Minihedral C) {x : V}
    (hx : ConeLE C 0 x) : cabs C hM x = x := by
  apply le_antisymm' hC
  · exact csup_le hM (le_refl' hC x) (le_trans' hC (neg_le_neg' hx) (by simpa using hx))
  · exact le_csup_left hM x (-x)

private lemma cabs_add_le (hC : IsCone C) (hM : Minihedral C) (x y : V) :
    ConeLE C (cabs C hM (x + y)) (cabs C hM x + cabs C hM y) := by
  apply csup_le hM
  · exact add_le_add' hC (le_csup_left hM x (-x)) (le_csup_left hM y (-y))
  · rw [neg_add]
    exact add_le_add' hC (le_csup_right hM x (-x)) (le_csup_right hM y (-y))

private lemma cabs_csup_le (hC : IsCone C) (hM : Minihedral C) (x y : V) :
    ConeLE C (cabs C hM (csup C hM x y)) (cabs C hM x + cabs C hM y) := by
  have hle1 : ConeLE C (cabs C hM x) (cabs C hM x + cabs C hM y) := by
    simpa using le_add_left' (cabs C hM x) (cabs_nonneg hC hM y)
  have hle2 : ConeLE C (cabs C hM y) (cabs C hM x + cabs C hM y) := by
    simpa [add_comm] using le_add_left' (cabs C hM y) (cabs_nonneg hC hM x)
  apply csup_le hM
  · exact csup_le hM
      (le_trans' hC (le_csup_left hM x (-x)) hle1)
      (le_trans' hC (le_csup_left hM y (-y)) hle2)
  · exact le_trans' hC (neg_le_neg' (le_csup_left hM x y))
      (le_trans' hC (le_csup_right hM x (-x)) hle1)

private lemma cabs_smul (hC : IsCone C) (hM : Minihedral C) (c : ℝ) (x : V) :
    cabs C hM (c • x) = |c| • cabs C hM x := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    simp only [cabs, ← smul_neg]
    exact smul_csup hC hM hc x (-x)
  · rw [abs_of_nonpos hc, show c • x = (-c) • (-x) by rw [neg_smul, smul_neg, neg_neg],
      ← cabs_neg hC hM x]
    simp only [cabs, ← smul_neg]
    exact smul_csup hC hM (neg_nonneg.mpr hc) (-x) (-(-x))

private lemma cabs_eq_zero_iff (hC : IsCone C) (hM : Minihedral C) (x : V) :
    cabs C hM x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hx : ConeLE C x 0 := h ▸ le_csup_left hM x (-x)
    have hnx : ConeLE C (-x) 0 := h ▸ le_csup_right hM x (-x)
    exact le_antisymm' hC hx (by simpa [neg_neg] using neg_le_neg' hnx)
  · rintro rfl
    exact cabs_eq_self_of_nonneg hC hM (le_refl' hC 0)

private lemma nsmul_cinf_le (hC : IsCone C) (hM : Minihedral C) {a u : V}
    (ha : ConeLE C 0 a) (hu : ConeLE C 0 u) :
    ∀ n : ℕ, ConeLE C (cinf C hM ((n : ℝ) • a) u) ((n : ℝ) • cinf C hM a u)
  | 0 => by
    simp only [Nat.cast_zero, zero_smul]
    exact cinf_le_left hM 0 u
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_smul, one_smul]
    have ha_n : ConeLE C 0 ((n : ℝ) • a) := by
      simpa [smul_zero] using smul_le_smul' hC (Nat.cast_nonneg n) ha
    exact le_trans' hC (cinf_add_le hC hM ha_n ha hu)
      (add_le_add' hC (nsmul_cinf_le hC hM ha hu n) (le_refl' hC _))

private noncomputable def perpSubmod (hC : IsCone C) (hM : Minihedral C) {u : V}
    (hu : ConeLE C 0 u) : Submodule ℝ V where
  carrier := {x : V | cinf C hM (cabs C hM x) u = 0}
  zero_mem' := by
    change cinf C hM (cabs C hM 0) u = 0
    rw [cabs_eq_self_of_nonneg hC hM (le_refl' hC 0)]
    exact le_antisymm' hC (cinf_le_left hM 0 u) (le_cinf hM (le_refl' hC 0) hu)
  add_mem' := by
    intro x y hx hy
    change cinf C hM (cabs C hM (x + y)) u = 0
    apply le_antisymm' hC
    · have h1 : ConeLE C (cinf C hM (cabs C hM (x + y)) u)
          (cinf C hM (cabs C hM x + cabs C hM y) u) :=
        le_cinf hM (le_trans' hC (cinf_le_left hM _ _) (cabs_add_le hC hM x y)) (cinf_le_right hM _ _)
      have h2 := cinf_add_le hC hM (cabs_nonneg hC hM x) (cabs_nonneg hC hM y) hu
      have h3 : cinf C hM (cabs C hM x) u + cinf C hM (cabs C hM y) u = 0 := by
        rw [hx, hy, add_zero]
      exact h3 ▸ le_trans' hC h1 h2
    · exact le_cinf hM (cabs_nonneg hC hM (x + y)) hu
  smul_mem' := by
    intro c x hx
    change cinf C hM (cabs C hM (c • x)) u = 0
    rw [cabs_smul hC hM c x]
    obtain ⟨n, hn⟩ := exists_nat_ge |c|
    apply le_antisymm' hC
    · have h1 : ConeLE C (|c| • cabs C hM x) ((n : ℝ) • cabs C hM x) :=
        smul_le_smul_left' hC hn (cabs_nonneg hC hM x)
      have h2 : ConeLE C (cinf C hM (|c| • cabs C hM x) u)
          (cinf C hM ((n : ℝ) • cabs C hM x) u) :=
        le_cinf hM (le_trans' hC (cinf_le_left hM _ _) h1) (cinf_le_right hM _ _)
      have h3 := nsmul_cinf_le hC hM (cabs_nonneg hC hM x) hu n
      rw [hx, smul_zero] at h3
      exact le_trans' hC h2 h3
    · exact le_cinf hM (by simpa [smul_zero] using smul_le_smul' hC (abs_nonneg c) (cabs_nonneg hC hM x)) hu

private lemma perpSubmod_csup_mem (hC : IsCone C) (hM : Minihedral C) {u : V}
    (hu : ConeLE C 0 u) {x y : V}
    (hx : x ∈ perpSubmod hC hM hu) (hy : y ∈ perpSubmod hC hM hu) :
    csup C hM x y ∈ perpSubmod hC hM hu := by
  change cinf C hM (cabs C hM (csup C hM x y)) u = 0
  apply le_antisymm' hC
  · have h1 : ConeLE C (cinf C hM (cabs C hM (csup C hM x y)) u)
        (cinf C hM (cabs C hM x + cabs C hM y) u) :=
      le_cinf hM (le_trans' hC (cinf_le_left hM _ _) (cabs_csup_le hC hM x y)) (cinf_le_right hM _ _)
    have h2 := cinf_add_le hC hM (cabs_nonneg hC hM x) (cabs_nonneg hC hM y) hu
    have h3 : cinf C hM (cabs C hM x) u + cinf C hM (cabs C hM y) u = 0 := by
      rw [hx, hy, add_zero]
    exact h3 ▸ le_trans' hC h1 h2
  · exact le_cinf hM (cabs_nonneg hC hM (csup C hM x y)) hu

private lemma le_zero_of_forall_nat_smul_le (hC : IsCone C) {x y : V}
    (h : ∀ n : ℕ, ConeLE C ((n : ℝ) • y) x) : ConeLE C y 0 := by
  change 0 - y ∈ C
  rw [zero_sub]
  have ht : Filter.Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)) • x - y) Filter.atTop (nhds (-y)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)) • x) Filter.atTop (nhds ((0 : ℝ) • x)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    simpa [zero_smul] using h0.sub_const y
  refine hC.1.mem_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
  have hn : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
  have hmem : x - (n + 1 : ℝ) • y ∈ C := by
    simpa [ConeLE, Nat.cast_add, Nat.cast_one] using h (n + 1)
  have hsmul := hC.2.2.1 (1 / (n + 1 : ℝ)) (by positivity) _ hmem
  simpa [smul_sub, smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hn)] using hsmul

private lemma bddAbove_smul_le (hC : IsCone C) {x y : V} (hy0 : ConeLE C 0 y) (hyne : y ≠ 0) :
    BddAbove {c : ℝ | ConeLE C (c • y) x} := by
  by_contra hnb
  have hle : ∀ n : ℕ, ConeLE C ((n : ℝ) • y) x := by
    intro n
    rw [not_bddAbove_iff] at hnb
    obtain ⟨c, hcS, hcn⟩ := hnb (n : ℝ)
    exact le_trans' hC (smul_le_smul_left' hC (le_of_lt hcn) hy0) hcS
  exact hyne (le_antisymm' hC (le_zero_of_forall_nat_smul_le hC hle) hy0)

private lemma csSup_smul_le_mem (hC : IsCone C) {x y : V} (hx0 : ConeLE C 0 x)
    (hy0 : ConeLE C 0 y) (hyne : y ≠ 0) :
    ConeLE C (sSup {c : ℝ | ConeLE C (c • y) x} • y) x := by
  set S : Set ℝ := {c : ℝ | ConeLE C (c • y) x}
  have hne : S.Nonempty := ⟨0, by change ConeLE C ((0 : ℝ) • y) x; simpa [zero_smul] using hx0⟩
  have hbdd : BddAbove S := bddAbove_smul_le hC hy0 hyne
  have hclosed : IsClosed S :=
    hC.1.preimage (continuous_const.sub (continuous_id.smul continuous_const))
  exact hclosed.csSup_mem hne hbdd

private lemma split_pair (hC : IsCone C) (hM : Minihedral C) {x y : V}
    (hx0 : ConeLE C 0 x) (hxy : ConeLE C x y) (hnot : ∀ c : ℝ, x ≠ c • y) :
    ∃ a b : V, ConeLE C 0 a ∧ a ≠ 0 ∧ ConeLE C a y ∧
      ConeLE C 0 b ∧ b ≠ 0 ∧ ConeLE C b y ∧ cinf C hM a b = 0 ∧
      ∃ c : ℝ, a = cpos C hM (x - c • y) ∧ (∃ d : ℝ, 0 < d ∧ b = d • cneg C hM (x - c • y)) := by
  have hyne : y ≠ 0 := by
    intro h0
    apply hnot 0
    rw [h0, zero_smul]
    exact le_antisymm' hC (h0 ▸ hxy) hx0
  have hy0 : ConeLE C 0 y := le_trans' hC hx0 hxy
  have hex : ∃ c : ℝ, cpos C hM (x - c • y) ≠ 0 ∧ cneg C hM (x - c • y) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcomp : ∀ c : ℝ, ConeLE C (c • y) x ∨ ConeLE C x (c • y) := by
      intro c
      by_cases hpos : cpos C hM (x - c • y) = 0
      · right
        have hc : ConeLE C (x - c • y) 0 := hpos ▸ le_csup_left hM (x - c • y) 0
        simpa [sub_add_cancel] using le_add_right' hc (c • y)
      · left
        have hneg := hall c hpos
        have hc : ConeLE C (-(x - c • y)) 0 := hneg ▸ le_csup_left hM (-(x - c • y)) 0
        have hc' : ConeLE C 0 (x - c • y) := by simpa [neg_neg] using neg_le_neg' hc
        simpa [sub_add_cancel] using le_add_right' hc' (c • y)
    set S : Set ℝ := {c : ℝ | ConeLE C (c • y) x}
    set c₀ := sSup S
    have hne : S.Nonempty := ⟨0, by change ConeLE C ((0 : ℝ) • y) x; simpa [zero_smul] using hx0⟩
    have hbdd : BddAbove S := bddAbove_smul_le hC hy0 hyne
    have hle1 : ConeLE C (c₀ • y) x := csSup_smul_le_mem hC hx0 hy0 hyne
    have hle2 : ConeLE C x (c₀ • y) := by
      change c₀ • y - x ∈ C
      have ht : Filter.Tendsto (fun n : ℕ => (c₀ + 1 / (n + 1 : ℝ)) • y - x)
          Filter.atTop (nhds (c₀ • y - x)) := by
        have h1 : Filter.Tendsto (fun n : ℕ => c₀ + 1 / (n + 1 : ℝ)) Filter.atTop (nhds (c₀ + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [add_zero] using (h1.smul_const y).sub_const x
      refine hC.1.mem_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
      have hnotS : ¬ ConeLE C ((c₀ + 1 / (n + 1 : ℝ)) • y) x := by
        intro hmem
        have hle := le_csSup hbdd hmem
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
      exact (hcomp (c₀ + 1 / (n + 1 : ℝ))).resolve_left hnotS
    exact hnot c₀ (le_antisymm' hC hle2 hle1)
  obtain ⟨c, hcp, hcn⟩ := hex
  have hc_pos : 0 < c := by
    by_contra hc_le
    push Not at hc_le
    have h0 : ConeLE C (-(x - c • y)) 0 := by
      have hcy : ConeLE C (c • y) 0 := by
        simpa [zero_smul] using smul_le_smul_left' hC hc_le hy0
      have hsub : ConeLE C 0 (x - c • y) := by
        simpa [sub_zero] using sub_le_sub' hC hx0 hcy
      simpa [neg_zero] using neg_le_neg' hsub
    have hneg0 : cneg C hM (x - c • y) = 0 :=
      le_antisymm' hC (csup_le hM h0 (le_refl' hC 0)) (cneg_nonneg hM _)
    exact hcn hneg0
  refine ⟨cpos C hM (x - c • y), c⁻¹ • cneg C hM (x - c • y),
    cpos_nonneg hM _, hcp, ?_, ?_, ?_, ?_, ?_, c, rfl, c⁻¹, inv_pos.mpr hc_pos, rfl⟩
  · apply csup_le hM _ hy0
    have hcy : ConeLE C 0 (c • y) := by
      simpa [smul_zero] using smul_le_smul' hC (le_of_lt hc_pos) hy0
    have h1 : ConeLE C (x - c • y) x := by
      simpa [sub_zero] using sub_le_sub' hC (le_refl' hC x) hcy
    exact le_trans' hC h1 hxy
  · simpa [smul_zero] using smul_le_smul' hC (le_of_lt (inv_pos.mpr hc_pos)) (cneg_nonneg hM _)
  · intro h0
    apply hcn
    have := congrArg (fun t => c • t) h0
    simpa [smul_zero, smul_inv_smul₀ (ne_of_gt hc_pos)] using this
  · have hneg_le : ConeLE C (cneg C hM (x - c • y)) (c • y) := by
      apply csup_le hM
      · have : -(x - c • y) = c • y - x := by abel
        rw [this]
        simpa [sub_zero] using sub_le_sub' hC (le_refl' hC (c • y)) hx0
      · simpa [smul_zero] using smul_le_smul' hC (le_of_lt hc_pos) hy0
    have h3 := smul_le_smul' hC (le_of_lt (inv_pos.mpr hc_pos)) hneg_le
    simpa [inv_smul_smul₀ (ne_of_gt hc_pos)] using h3
  · apply le_antisymm' hC
    · obtain ⟨n, hn⟩ := exists_nat_ge (c⁻¹)
      have hle : ConeLE C (c⁻¹ • cneg C hM (x - c • y)) ((n : ℝ) • cneg C hM (x - c • y)) :=
        smul_le_smul_left' hC hn (cneg_nonneg hM (x - c • y))
      have hle2 : ConeLE C (cinf C hM (cpos C hM (x - c • y)) (c⁻¹ • cneg C hM (x - c • y)))
          (cinf C hM (cpos C hM (x - c • y)) ((n : ℝ) • cneg C hM (x - c • y))) :=
        le_cinf hM (cinf_le_left hM _ _) (le_trans' hC (cinf_le_right hM _ _) hle)
      have hle3 := nsmul_cinf_le hC hM (cneg_nonneg hM (x - c • y)) (cpos_nonneg hM (x - c • y)) n
      rw [cinf_comm hC hM (cneg C hM _) (cpos C hM _), cpos_cinf_cneg hC hM, smul_zero] at hle3
      rw [cinf_comm hC hM ((n : ℝ) • cneg C hM _)] at hle3
      exact le_trans' hC hle2 hle3
    · exact le_cinf hM (cpos_nonneg hM _)
        (by simpa [smul_zero] using smul_le_smul' hC (le_of_lt (inv_pos.mpr hc_pos)) (cneg_nonneg hM _))

private lemma atom_implies_finiteDimensional (hC : IsCone C) (hM : Minihedral C)
    (W : Submodule ℝ V) (hW_sup : ∀ x ∈ W, ∀ y ∈ W, csup C hM x y ∈ W)
    {a : V} (haW : a ∈ W) (ha0 : ConeLE C 0 a) (hane : a ≠ 0)
    (hatom : ∀ x ∈ W, ConeLE C 0 x → ConeLE C x a → ∃ c : ℝ, x = c • a)
    (hfin : FiniteDimensional ℝ ↥(perpSubmod hC hM ha0 ⊓ W)) :
    FiniteDimensional ℝ W := by
  have hW_sub : W ≤ Submodule.span ℝ {a} ⊔ (perpSubmod hC hM ha0 ⊓ W) := by
    intro x hxW
    have hnonneg : ∀ z ∈ W, ConeLE C 0 z → z ∈ Submodule.span ℝ {a} ⊔ (perpSubmod hC hM ha0 ⊓ W) := by
      intro z hzW hz0
      set S : Set ℝ := {c : ℝ | ConeLE C (c • a) z}
      set c₀ := sSup S
      have hc₀ : ConeLE C (c₀ • a) z := csSup_smul_le_mem hC hz0 ha0 hane
      set y := z - c₀ • a
      have hyW : y ∈ W := W.sub_mem hzW (W.smul_mem c₀ haW)
      have hy0 : ConeLE C 0 y := by
        have h1 : ConeLE C (c₀ • a + -(c₀ • a)) (z + -(c₀ • a)) := le_add_right' hc₀ (-(c₀ • a))
        simpa [y, ← sub_eq_add_neg, sub_self] using h1
      have hinf_mem : cinf C hM a y ∈ W := by
        have hneg : ∀ w ∈ W, -w ∈ W := fun w hw => W.neg_mem hw
        have : cinf C hM a y = -csup C hM (-a) (-y) := rfl
        rw [this]
        exact hneg _ (hW_sup _ (hneg _ haW) _ (hneg _ hyW))
      have hinf_nonneg : ConeLE C 0 (cinf C hM a y) := le_cinf hM ha0 hy0
      have hinf_le : ConeLE C (cinf C hM a y) a := cinf_le_left hM a y
      obtain ⟨δ, hδ⟩ := hatom _ hinf_mem hinf_nonneg hinf_le
      have hδ0 : δ = 0 := by
        by_contra hδne
        have hδ_pos : 0 < δ := by
          rcases lt_or_gt_of_ne hδne with hlt | hgt
          · exfalso
            have h1 : ConeLE C 0 (δ • a) := hδ ▸ hinf_nonneg
            have h2 := smul_le_smul' hC (le_of_lt (inv_pos.mpr (neg_pos.mpr hlt))) h1
            have h3 : (-δ)⁻¹ • (δ • a) = -a := by
              rw [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hδne, neg_one_smul]
            rw [smul_zero, h3] at h2
            exact hane (le_antisymm' hC (by simpa [neg_neg] using neg_le_neg' h2) ha0)
          · exact hgt
        have hc_mem : c₀ + δ ∈ S := by
          change ConeLE C ((c₀ + δ) • a) z
          rw [add_smul, ← hδ]
          have h1 : ConeLE C (c₀ • a + cinf C hM a y) (c₀ • a + y) :=
            le_add_left' (c₀ • a) (cinf_le_right hM a y)
          simpa [y, add_sub_cancel] using h1
        have hbdd := bddAbove_smul_le hC ha0 hane (x := z)
        have hle := le_csSup hbdd hc_mem
        linarith
      have hy_perp : y ∈ perpSubmod hC hM ha0 := by
        change cinf C hM (cabs C hM y) a = 0
        rw [cabs_eq_self_of_nonneg hC hM hy0, cinf_comm hC hM y a, hδ, hδ0, zero_smul]
      have hz_eq : z = c₀ • a + y := by simp [y]
      rw [hz_eq]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c₀, rfl⟩) ⟨hy_perp, hyW⟩
    have hpos_mem : cpos C hM x ∈ W := hW_sup x hxW 0 W.zero_mem
    have hneg_mem : cneg C hM x ∈ W := hW_sup (-x) (W.neg_mem hxW) 0 W.zero_mem
    have h1 := hnonneg _ hpos_mem (cpos_nonneg hM x)
    have h2 := hnonneg _ hneg_mem (cneg_nonneg hM x)
    rw [← cpos_sub_cneg hC hM x]
    exact Submodule.sub_mem _ h1 h2
  have hfin_span : FiniteDimensional ℝ (Submodule.span ℝ {a}) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton a)
  have hfin_perp : FiniteDimensional ℝ ↥(perpSubmod hC hM ha0 ⊓ W) := hfin
  let cop := LinearMap.coprod (Submodule.span ℝ {a}).subtype (perpSubmod hC hM ha0 ⊓ W).subtype
  have hW_le_range : W ≤ LinearMap.range cop := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hW_sub hx)
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  have hfin_range : FiniteDimensional ℝ (LinearMap.range cop) := Module.Finite.range cop
  exact Submodule.finiteDimensional_of_le hW_le_range

private lemma exists_infinite_disjoint (hC : IsCone C) (hM : Minihedral C)
    (hinf : ¬FiniteDimensional ℝ V) :
    ∃ u : ℕ → V, (∀ n, ConeLE C 0 (u n) ∧ u n ≠ 0) ∧
      (∀ i j, i ≠ j → cinf C hM (u i) (u j) = 0) := by
  by_cases hcase : ∃ (W : Submodule ℝ V),
      (∀ x ∈ W, ∀ y ∈ W, csup C hM x y ∈ W) ∧ ¬FiniteDimensional ℝ W ∧
      ∀ a ∈ W, ∀ (ha0 : ConeLE C 0 a), a ≠ 0 → FiniteDimensional ℝ ↥(perpSubmod hC hM ha0 ⊓ W)
  · obtain ⟨W, hW_sup, hW_inf, hW_perp⟩ := hcase
    have hW_ne : ∃ x ∈ W, x ≠ 0 := by
      by_contra h0
      push Not at h0
      have hbot : W = ⊥ := le_antisymm (fun x hx => by rw [h0 x hx]; exact Submodule.zero_mem ⊥) bot_le
      rw [hbot] at hW_inf
      exact hW_inf inferInstance
    obtain ⟨x₀, hx₀W, hx₀ne⟩ := hW_ne
    have ha₀_pos : ConeLE C 0 (cabs C hM x₀) := cabs_nonneg hC hM x₀
    have ha₀_ne : cabs C hM x₀ ≠ 0 := mt (cabs_eq_zero_iff hC hM x₀).mp hx₀ne
    have ha₀_W : cabs C hM x₀ ∈ W := hW_sup x₀ hx₀W (-x₀) (W.neg_mem hx₀W)
    have hsplit : ∀ a : V, a ∈ W → ConeLE C 0 a → a ≠ 0 →
        ∃ a' b' : V, a' ∈ W ∧ ConeLE C 0 a' ∧ a' ≠ 0 ∧ ConeLE C a' a ∧
          b' ∈ W ∧ ConeLE C 0 b' ∧ b' ≠ 0 ∧ ConeLE C b' a ∧ cinf C hM a' b' = 0 := by
      intro a haW ha0 hane
      have hnot_atom : ¬ (∀ x ∈ W, ConeLE C 0 x → ConeLE C x a → ∃ c : ℝ, x = c • a) := by
        intro hatom
        exact hW_inf (atom_implies_finiteDimensional hC hM W hW_sup haW ha0 hane hatom
          (hW_perp a haW ha0 hane))
      push Not at hnot_atom
      obtain ⟨x, hxW, hx0, hxa, hnot⟩ := hnot_atom
      obtain ⟨a', b', ha'0, ha'ne, ha'a, hb'0, hb'ne, hb'a, hdisj, c, rfl, d, _, rfl⟩ :=
        split_pair hC hM hx0 hxa hnot
      have ha'W : cpos C hM (x - c • a) ∈ W :=
        hW_sup _ (W.sub_mem hxW (W.smul_mem c haW)) 0 W.zero_mem
      have hb'W : d • cneg C hM (x - c • a) ∈ W :=
        W.smul_mem d (hW_sup _ (W.neg_mem (W.sub_mem hxW (W.smul_mem c haW))) 0 W.zero_mem)
      exact ⟨_, _, ha'W, ha'0, ha'ne, ha'a, hb'W, hb'0, hb'ne, hb'a, hdisj⟩
    let P (p : V × V) : Prop := p.1 ∈ W ∧ ConeLE C 0 p.1 ∧ p.1 ≠ 0 ∧
      p.2 ∈ W ∧ ConeLE C 0 p.2 ∧ p.2 ≠ 0
    have hstep : ∀ p : {p : V × V // P p},
        {q : V × V // P q ∧ ConeLE C q.1 p.1.1 ∧ ConeLE C q.2 p.1.1 ∧ cinf C hM q.1 q.2 = 0} := by
      intro ⟨⟨a, b⟩, hp⟩
      have hex := hsplit a hp.1 hp.2.1 hp.2.2.1
      refine ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)), ?_⟩
      have hs := Classical.choose_spec (Classical.choose_spec hex)
      exact ⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩,
        hs.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
    let seq : ℕ → {p : V × V // P p} :=
      Nat.rec ⟨(cabs C hM x₀, cabs C hM x₀), ha₀_W, ha₀_pos, ha₀_ne, ha₀_W, ha₀_pos, ha₀_ne⟩
        (fun _ p => ⟨(hstep p).1, (hstep p).2.1⟩)
    have hmono_a : ∀ i j, i ≤ j → ConeLE C (seq j).1.1 (seq i).1.1 := by
      intro i j hij
      induction hij with
      | refl => exact le_refl' hC _
      | @step k _ ih =>
        exact le_trans' hC (hstep (seq k)).2.2.1 ih
    have hb_le_a : ∀ i, ConeLE C (seq (i + 1)).1.2 (seq i).1.1 :=
      fun i => (hstep (seq i)).2.2.2.1
    have hdisj_step : ∀ i, cinf C hM (seq (i + 1)).1.1 (seq (i + 1)).1.2 = 0 :=
      fun i => (hstep (seq i)).2.2.2.2
    refine ⟨fun n => (seq (n + 1)).1.2, fun n => ⟨(seq (n + 1)).2.2.2.2.2.1, (seq (n + 1)).2.2.2.2.2.2⟩, ?_⟩
    have hlt : ∀ i j, i < j → cinf C hM (seq (i + 1)).1.2 (seq (j + 1)).1.2 = 0 := by
      intro i j hij
      have hj_le : ConeLE C (seq (j + 1)).1.2 (seq (i + 1)).1.1 :=
        le_trans' hC (hb_le_a j) (hmono_a (i + 1) j hij)
      apply le_antisymm' hC
      · rw [← hdisj_step i, cinf_comm hC hM (seq (i + 1)).1.1]
        exact le_cinf hM (cinf_le_left hM _ _) (le_trans' hC (cinf_le_right hM _ _) hj_le)
      · exact le_cinf hM (seq (i + 1)).2.2.2.2.2.1 (seq (j + 1)).2.2.2.2.2.1
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · rw [cinf_comm hC hM]
      exact hlt j i h
  · push Not at hcase
    let Q (W : Submodule ℝ V) : Prop :=
      (∀ x ∈ W, ∀ y ∈ W, csup C hM x y ∈ W) ∧ ¬FiniteDimensional ℝ W
    have hW0 : Q ⊤ := ⟨fun _ _ _ _ => trivial, by
      intro hfin
      have hfin' : FiniteDimensional ℝ (⊤ : Submodule ℝ V) := hfin
      exact hinf (Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℝ V) ≃ₗ[ℝ] V))⟩
    let pickU (W : {W : Submodule ℝ V // Q W}) : V :=
      Classical.choose (hcase W.1 W.2.1 W.2.2)
    have hpick : ∀ W : {W : Submodule ℝ V // Q W},
        let u := pickU W
        u ∈ W.1 ∧ ∃ (hu0 : ConeLE C 0 u), u ≠ 0 ∧ ¬FiniteDimensional ℝ ↥(perpSubmod hC hM hu0 ⊓ W.1) := by
      intro W
      exact Classical.choose_spec (hcase W.1 W.2.1 W.2.2)
    let nextW (W : {W : Submodule ℝ V // Q W}) : {W' : Submodule ℝ V // Q W'} :=
      let hu0 := (hpick W).2.choose
      ⟨perpSubmod hC hM hu0 ⊓ W.1,
        (fun x hx y hy => ⟨perpSubmod_csup_mem hC hM hu0 hx.1 hy.1, W.2.1 x hx.2 y hy.2⟩),
        (hpick W).2.choose_spec.2⟩
    let seqW : ℕ → {W : Submodule ℝ V // Q W} :=
      Nat.rec ⟨⊤, hW0⟩ (fun _ W => nextW W)
    have hseqW_mono : ∀ i j, i ≤ j → (seqW j).1 ≤ (seqW i).1 := by
      intro i j hij
      induction hij with
      | refl => exact le_rfl
      | @step k _ ih =>
        exact le_trans inf_le_right ih
    refine ⟨fun n => pickU (seqW n), fun n => ⟨(hpick (seqW n)).2.choose, (hpick (seqW n)).2.choose_spec.1⟩, ?_⟩
    have hlt : ∀ i j, i < j → cinf C hM (pickU (seqW i)) (pickU (seqW j)) = 0 := by
      intro i j hij
      have huj_in : pickU (seqW j) ∈ (seqW (i + 1)).1 :=
        hseqW_mono (i + 1) j hij (hpick (seqW j)).1
      have huj_perp : pickU (seqW j) ∈ perpSubmod hC hM (hpick (seqW i)).2.choose :=
        huj_in.1
      change cinf C hM (cabs C hM (pickU (seqW j))) (pickU (seqW i)) = 0 at huj_perp
      rw [cabs_eq_self_of_nonneg hC hM (hpick (seqW j)).2.choose, cinf_comm hC hM] at huj_perp
      exact huj_perp
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · rw [cinf_comm hC hM]
      exact hlt j i h

end Helpers

end OMA.S_mo_125636_Proof

open OMA.S_mo_125636 OMA.S_mo_125636_Proof

theorem OMA.solution : type_of% @OMA.S_mo_125636.main := by
  intro V _ _ _ hinf C hC hS hM hR
  obtain ⟨e, he⟩ := hS
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior e he
  obtain ⟨u, hu_pos, hu_disj⟩ := exists_infinite_disjoint hC hM hinf
  let v : ℕ → V := fun n => ((r / 2) / ‖u n‖) • u n
  have hu_norm_pos : ∀ n, 0 < ‖u n‖ := fun n => norm_pos_iff.mpr (hu_pos n).2
  have hv_coeff_nonneg : ∀ n, 0 ≤ (r / 2) / ‖u n‖ := fun n =>
    div_nonneg (by linarith) (le_of_lt (hu_norm_pos n))
  have hv_pos : ∀ n, ConeLE C 0 (v n) := fun n => by
    unfold ConeLE
    rw [sub_zero]
    exact hC.2.2.1 _ (hv_coeff_nonneg n) _ (by simpa [ConeLE, sub_zero] using (hu_pos n).1)
  have hv_norm : ∀ n, ‖v n‖ = r / 2 := fun n => by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hv_coeff_nonneg n)]
    rw [div_mul_cancel₀ _ (ne_of_gt (hu_norm_pos n))]
  have hv_le : ∀ n, ConeLE C (v n) e := fun n => by
    change e - v n ∈ C
    apply interior_subset
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm, show e - v n - e = -v n by abel, norm_neg, hv_norm n]
    linarith
  have hv_disj : ∀ i j, i ≠ j → cinf C hM (v i) (v j) = 0 := by
    intro i j hij
    obtain ⟨ni, hni⟩ := exists_nat_ge ((r / 2) / ‖u i‖)
    obtain ⟨nj, hnj⟩ := exists_nat_ge ((r / 2) / ‖u j‖)
    apply le_antisymm' hC
    · have hvi : ConeLE C (v i) ((ni : ℝ) • u i) :=
        smul_le_smul_left' hC hni (hu_pos i).1
      have hvj : ConeLE C (v j) ((nj : ℝ) • u j) :=
        smul_le_smul_left' hC hnj (hu_pos j).1
      have h1 : ConeLE C (cinf C hM (v i) (v j)) (cinf C hM ((ni : ℝ) • u i) ((nj : ℝ) • u j)) :=
        le_cinf hM (le_trans' hC (cinf_le_left hM _ _) hvi) (le_trans' hC (cinf_le_right hM _ _) hvj)
      have huj_n : ConeLE C 0 ((nj : ℝ) • u j) := by
        unfold ConeLE; rw [sub_zero]
        exact hC.2.2.1 _ (Nat.cast_nonneg nj) _ (by simpa [ConeLE, sub_zero] using (hu_pos j).1)
      have h2 := nsmul_cinf_le hC hM (hu_pos i).1 huj_n ni
      have h3 := nsmul_cinf_le hC hM (hu_pos j).1 (hu_pos i).1 nj
      rw [cinf_comm hC hM _ (u i), hu_disj j i hij.symm, smul_zero] at h3
      have h4 : cinf C hM (u i) ((nj : ℝ) • u j) = 0 := by
        apply le_antisymm' hC
        · exact h3
        · exact le_cinf hM (hu_pos i).1 huj_n
      rw [h4, smul_zero] at h2
      exact le_trans' hC h1 h2
    · exact le_cinf hM (hv_pos i) (hv_pos j)
  let s : ℕ → V := fun n => ∑ k ∈ Finset.range (n + 1), v k
  have hs_mono : ∀ n, ConeLE C (s n) (s (n + 1)) := fun n => by
    change s (n + 1) - s n ∈ C
    have hsub : s (n + 1) - s n = v (n + 1) := by
      simp [s, Finset.sum_range_succ]
    rw [hsub]
    simpa [ConeLE, sub_zero] using hv_pos (n + 1)
  have hs_prop : ∀ n, ConeLE C (s n) e ∧ ∀ m, n < m → cinf C hM (s n) (v m) = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa [s] using hv_le 0, fun m hm => ?_⟩
      simpa [s] using hv_disj 0 m (Nat.ne_of_lt hm)
    | @succ n ih =>
      have hs_n1 : s (n + 1) = s n + v (n + 1) := by
        simp [s, Finset.sum_range_succ]
      have hdisj_sn : cinf C hM (s n) (v (n + 1)) = 0 := ih.2 (n + 1) (Nat.lt_succ_self n)
      have hsum_eq : s (n + 1) = csup C hM (s n) (v (n + 1)) := by
        rw [hs_n1]
        exact add_eq_csup_of_cinf_eq_zero hC hM hdisj_sn
      refine ⟨?_, ?_⟩
      · rw [hsum_eq]
        exact csup_le hM ih.1 (hv_le (n + 1))
      · intro m hm
        have hm1 : n < m := Nat.lt_trans (Nat.lt_succ_self n) hm
        have hm2 : n + 1 ≠ m := Nat.ne_of_lt hm
        rw [hs_n1]
        have hs_nonneg : ConeLE C 0 (s n) := by
          clear ih hdisj_sn hsum_eq hm hm1 hm2 hs_n1
          induction n with
          | zero => simpa [s] using hv_pos 0
          | @succ k ihk =>
            rw [show s (k + 1) = s k + v (k + 1) by simp [s, Finset.sum_range_succ]]
            unfold ConeLE at ihk ⊢
            rw [sub_zero] at ihk ⊢
            exact hC.2.2.2.2 _ ihk _ (by simpa [ConeLE, sub_zero] using hv_pos (k + 1))
        apply le_antisymm' hC
        · have hadd := cinf_add_le hC hM hs_nonneg (hv_pos (n + 1)) (hv_pos m)
          rw [ih.2 m hm1, hv_disj (n + 1) m hm2, add_zero] at hadd
          exact hadd
        · have hsum_nonneg : ConeLE C 0 (s n + v (n + 1)) := by
            unfold ConeLE; rw [sub_zero]
            exact hC.2.2.2.2 _ (by simpa [ConeLE, sub_zero] using hs_nonneg) _
              (by simpa [ConeLE, sub_zero] using hv_pos (n + 1))
          exact le_cinf hM hsum_nonneg (hv_pos m)
  obtain ⟨L, hL⟩ := hR s e hs_mono (fun n => (hs_prop n).1)
  have hv_tendsto : Filter.Tendsto (fun n => v (n + 1)) Filter.atTop (nhds 0) := by
    have hsub := (hL.comp (Filter.tendsto_add_atTop_nat 1)).sub hL
    have hfun : (fun n => s (n + 1) - s n) = fun n => v (n + 1) := by
      ext n
      simp [s, Finset.sum_range_succ]
    simpa [hfun, sub_self] using hsub
  have hnorm_tendsto : Filter.Tendsto (fun n => ‖v (n + 1)‖) Filter.atTop (nhds ‖(0 : V)‖) :=
    hv_tendsto.norm
  simp only [hv_norm, norm_zero] at hnorm_tendsto
  have hr0 : r / 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm_tendsto
  linarith
