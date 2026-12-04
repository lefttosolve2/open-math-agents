import OMAStatements.S_mo_196734


namespace OMA.X_mo_196734

open Finset

/-- The root (least element) of a finite set of labels. -/
def rt (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.min' h else 0

theorem rt_mem {S : Finset ℕ} (h : S.Nonempty) : rt S ∈ S := by
  rw [rt, dif_pos h]; exact S.min'_mem h

theorem rt_le {S : Finset ℕ} {v : ℕ} (hv : v ∈ S) : rt S ≤ v := by
  rw [rt, dif_pos ⟨v, hv⟩]; exact S.min'_le v hv

theorem rt_eq {S : Finset ℕ} {m : ℕ} (hm : m ∈ S) (h : ∀ v ∈ S, m ≤ v) : rt S = m :=
  le_antisymm (rt_le hm) (h _ (rt_mem ⟨m, hm⟩))

/-- Increasing trees on the label set `S` rooted at its least element, at most two children
per vertex, recorded by a parent map normalised to the identity off the non-root labels. -/
def TreeOn (S : Finset ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ v, (v ∉ S ∨ v = rt S) → p v = v) ∧
  (∀ v ∈ S, v ≠ rt S → p v ∈ S ∧ p v < v) ∧
  (∀ u, (S.filter (fun v => v ≠ rt S ∧ p v = u)).card ≤ 2)

theorem TreeOn.mem {S : Finset ℕ} {p : ℕ → ℕ} (h : TreeOn S p) {v : ℕ} (hv : v ∈ S) :
    p v ∈ S := by
  by_cases hr : v = rt S
  · rw [h.1 v (Or.inr hr)]; exact hv
  · exact (h.2.1 v hv hr).1

instance (S : Finset ℕ) : Finite {p : ℕ → ℕ // TreeOn S p} := by
  refine Finite.of_injective (fun p : {p : ℕ → ℕ // TreeOn S p} =>
    (fun v : S => (⟨p.1 v, p.2.mem v.2⟩ : S))) ?_
  intro p q hpq
  apply Subtype.ext
  funext v
  by_cases hv : v ∈ S
  · have := congrFun hpq ⟨v, hv⟩
    simpa using congrArg Subtype.val this
  · rw [p.2.1 v (Or.inl hv), q.2.1 v (Or.inl hv)]

noncomputable def t (S : Finset ℕ) : ℕ := Nat.card {p : ℕ → ℕ // TreeOn S p}

/-- The child of the root through which `v` hangs. -/
def top (p : ℕ → ℕ) (r : ℕ) (v : ℕ) : ℕ :=
  if p v = r then v else if h : p v < v then top p r (p v) else v
termination_by v
decreasing_by exact h

theorem top_eq (p : ℕ → ℕ) (r v : ℕ) :
    top p r v = if p v = r then v else if p v < v then top p r (p v) else v := by
  rw [top.eq_def]
  split_ifs <;> rfl

/-- Restriction of a parent map to a label set. -/
def restr (A : Finset ℕ) (p : ℕ → ℕ) : ℕ → ℕ := fun v => if v ∈ A ∧ v ≠ rt A then p v else v

/-- Gluing two trees under a new root `r`. -/
def glue (r : ℕ) (A C : Finset ℕ) (qA qB : ℕ → ℕ) : ℕ → ℕ := fun v =>
  if v ∈ A then (if v = rt A then r else qA v)
  else if v ∈ C then (if v = rt C then r else qB v) else v

section core

variable {X : Finset ℕ}

theorem lt_of_memS {s : ℕ} (hs : s ∈ X.erase (rt X)) : rt X < s := by
  obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hs
  exact lt_of_le_of_ne (rt_le h2) (Ne.symm h1)

theorem par_lt {p : ℕ → ℕ} (hp : TreeOn X p) {v : ℕ} (hv : v ∈ X.erase (rt X)) :
    p v ∈ X ∧ p v < v :=
  hp.2.1 v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1

theorem par_memS {p : ℕ → ℕ} (hp : TreeOn X p) {v : ℕ} (hv : v ∈ X.erase (rt X))
    (h : p v ≠ rt X) : p v ∈ X.erase (rt X) :=
  Finset.mem_erase.mpr ⟨h, (par_lt hp hv).1⟩

theorem top_of_eq {p : ℕ → ℕ} {r v : ℕ} (h : p v = r) : top p r v = v := by
  rw [top_eq, if_pos h]

theorem top_of_ne {p : ℕ → ℕ} (hp : TreeOn X p) {v : ℕ} (hv : v ∈ X.erase (rt X))
    (h : p v ≠ rt X) : top p (rt X) v = top p (rt X) (p v) := by
  rw [top_eq, if_neg h, if_pos (par_lt hp hv).2]

theorem top_spec {p : ℕ → ℕ} (hp : TreeOn X p) :
    ∀ v ∈ X.erase (rt X), top p (rt X) v ∈ X.erase (rt X) ∧ p (top p (rt X) v) = rt X := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv
  by_cases h : p v = rt X
  · rw [top_of_eq h]; exact ⟨hv, h⟩
  · rw [top_of_ne hp hv h]
    exact ih _ (par_lt hp hv).2 (par_memS hp hv h)

theorem par_m {p : ℕ → ℕ} (hp : TreeOn X p) (hm : rt (X.erase (rt X)) ∈ X.erase (rt X)) :
    p (rt (X.erase (rt X))) = rt X := by
  by_contra h
  have h1 := par_memS hp hm h
  have h2 := rt_le h1
  have h3 := (par_lt hp hm).2
  omega

theorem three_children {p : ℕ → ℕ} (hp : TreeOn X p) {a b c : ℕ}
    (ha : a ∈ X.erase (rt X)) (hb : b ∈ X.erase (rt X)) (hc : c ∈ X.erase (rt X))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pa : p a = rt X) (pb : p b = rt X) (pc : p c = rt X) : False := by
  have hsub : ({a, b, c} : Finset ℕ) ⊆ X.filter (fun v => v ≠ rt X ∧ p v = rt X) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp ha).1, pa⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1, pb⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hc).2, (Finset.mem_erase.mp hc).1, pc⟩
  have h1 := Finset.card_le_card hsub
  have h2 := hp.2.2 (rt X)
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton] at h1
  omega

theorem restr_tree {p : ℕ → ℕ} (hp : TreeOn X p) {A : Finset ℕ} (hA : A ⊆ X.erase (rt X))
    (hcl : ∀ v ∈ A, v ≠ rt A → p v ∈ A) : TreeOn A (restr A p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [restr]
    rw [if_neg]
    tauto
  · intro v hv hne
    simp only [restr, if_pos (And.intro hv hne)]
    exact ⟨hcl v hv hne, (par_lt hp (hA hv)).2⟩
  · intro u
    refine le_trans (Finset.card_le_card ?_) (hp.2.2 u)
    intro v hv
    obtain ⟨hvA, hne, hpu⟩ := Finset.mem_filter.mp hv
    simp only [restr, if_pos (And.intro hvA hne)] at hpu
    have := Finset.mem_erase.mp (hA hvA)
    exact Finset.mem_filter.mpr ⟨this.2, this.1, hpu⟩

theorem nonempty_S (hX2 : 2 ≤ X.card) : (X.erase (rt X)).Nonempty := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  rw [← Finset.card_pos, Finset.card_erase_of_mem (rt_mem hX)]
  omega

theorem glue_tree (hX2 : 2 ≤ X.card) {A : Finset ℕ} (hA : A ⊆ X.erase (rt X))
    (hmA : rt (X.erase (rt X)) ∈ A) {qA qB : ℕ → ℕ} (hqA : TreeOn A qA)
    (hqB : TreeOn (X.erase (rt X) \ A) qB) :
    TreeOn X (glue (rt X) A (X.erase (rt X) \ A) qA qB) := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have hrX : rt X ∈ X := rt_mem hX
  have hrS : rt X ∉ X.erase (rt X) := Finset.notMem_erase _ _
  have hrA : rt X ∉ A := fun h => hrS (hA h)
  have hrC : rt X ∉ X.erase (rt X) \ A := fun h => hrS (Finset.sdiff_subset h)
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hvS : v ∉ X.erase (rt X) := by
      rcases hv with hv | rfl
      · exact fun h => hv (Finset.mem_of_mem_erase h)
      · exact hrS
    have h1 : v ∉ A := fun h => hvS (hA h)
    have h2 : v ∉ X.erase (rt X) \ A := fun h => hvS (Finset.sdiff_subset h)
    simp only [glue, if_neg h1, if_neg h2]
  · intro v hvX hvr
    have hvS : v ∈ X.erase (rt X) := Finset.mem_erase.mpr ⟨hvr, hvX⟩
    have hlt := lt_of_memS hvS
    by_cases hvA : v ∈ A
    · simp only [glue, if_pos hvA]
      split_ifs with h
      · exact ⟨hrX, hlt⟩
      · have := hqA.2.1 v hvA h
        exact ⟨Finset.mem_of_mem_erase (hA this.1), this.2⟩
    · have hvC : v ∈ X.erase (rt X) \ A := Finset.mem_sdiff.mpr ⟨hvS, hvA⟩
      simp only [glue, if_neg hvA, if_pos hvC]
      split_ifs with h
      · exact ⟨hrX, hlt⟩
      · have := hqB.2.1 v hvC h
        exact ⟨Finset.mem_of_mem_erase (Finset.sdiff_subset this.1), this.2⟩
  · intro u
    by_cases hu : u = rt X
    · subst hu
      refine le_trans (Finset.card_le_card (t := {rt A, rt (X.erase (rt X) \ A)}) ?_)
        (Finset.card_le_two)
      intro v hv
      obtain ⟨hvX, hvr, hpv⟩ := Finset.mem_filter.mp hv
      have hvS : v ∈ X.erase (rt X) := Finset.mem_erase.mpr ⟨hvr, hvX⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hvA : v ∈ A
      · simp only [glue, if_pos hvA] at hpv
        by_contra hne
        rw [if_neg (fun h => hne (Or.inl h))] at hpv
        exact hrA (hpv ▸ (hqA.2.1 v hvA (fun h => hne (Or.inl h))).1)
      · have hvC : v ∈ X.erase (rt X) \ A := Finset.mem_sdiff.mpr ⟨hvS, hvA⟩
        simp only [glue, if_neg hvA, if_pos hvC] at hpv
        by_contra hne
        rw [if_neg (fun h => hne (Or.inr h))] at hpv
        exact hrC (hpv ▸ (hqB.2.1 v hvC (fun h => hne (Or.inr h))).1)
    · by_cases huA : u ∈ A
      · refine le_trans (Finset.card_le_card ?_) (hqA.2.2 u)
        intro v hv
        obtain ⟨hvX, hvr, hpv⟩ := Finset.mem_filter.mp hv
        have hvS : v ∈ X.erase (rt X) := Finset.mem_erase.mpr ⟨hvr, hvX⟩
        by_cases hvA : v ∈ A
        · simp only [glue, if_pos hvA] at hpv
          split_ifs at hpv with h
          · exact absurd hpv.symm hu
          · exact Finset.mem_filter.mpr ⟨hvA, h, hpv⟩
        · have hvC : v ∈ X.erase (rt X) \ A := Finset.mem_sdiff.mpr ⟨hvS, hvA⟩
          simp only [glue, if_neg hvA, if_pos hvC] at hpv
          split_ifs at hpv with h
          · exact absurd hpv.symm hu
          · exact absurd huA (Finset.mem_sdiff.mp (hpv ▸ (hqB.2.1 v hvC h).1)).2
      · refine le_trans (Finset.card_le_card ?_) (hqB.2.2 u)
        intro v hv
        obtain ⟨hvX, hvr, hpv⟩ := Finset.mem_filter.mp hv
        have hvS : v ∈ X.erase (rt X) := Finset.mem_erase.mpr ⟨hvr, hvX⟩
        by_cases hvA : v ∈ A
        · simp only [glue, if_pos hvA] at hpv
          split_ifs at hpv with h
          · exact absurd hpv.symm hu
          · exact absurd (hpv ▸ (hqA.2.1 v hvA h).1) huA
        · have hvC : v ∈ X.erase (rt X) \ A := Finset.mem_sdiff.mpr ⟨hvS, hvA⟩
          simp only [glue, if_neg hvA, if_pos hvC] at hpv
          split_ifs at hpv with h
          · exact absurd hpv.symm hu
          · exact Finset.mem_filter.mpr ⟨hvC, h, hpv⟩

/-- The labels hanging below the least non-root label. -/
def partB (X : Finset ℕ) (p : ℕ → ℕ) : Finset ℕ :=
  (X.erase (rt X)).filter (fun v => top p (rt X) v = rt (X.erase (rt X)))

theorem m_mem_B (hX2 : 2 ≤ X.card) {p : ℕ → ℕ} (hp : TreeOn X p) :
    rt (X.erase (rt X)) ∈ partB X p := by
  have hm := rt_mem (nonempty_S hX2)
  exact Finset.mem_filter.mpr ⟨hm, top_of_eq (par_m hp hm)⟩

theorem rt_B (hX2 : 2 ≤ X.card) {p : ℕ → ℕ} (hp : TreeOn X p) :
    rt (partB X p) = rt (X.erase (rt X)) :=
  rt_eq (m_mem_B hX2 hp) (fun v hv => rt_le (Finset.mem_filter.mp hv).1)

theorem closed_B (hX2 : 2 ≤ X.card) {p : ℕ → ℕ} (hp : TreeOn X p) :
    ∀ v ∈ partB X p, v ≠ rt (partB X p) → p v ∈ partB X p := by
  intro v hv hne
  rw [rt_B hX2 hp] at hne
  obtain ⟨hvS, htop⟩ := Finset.mem_filter.mp hv
  have hpr : p v ≠ rt X := by
    intro h
    rw [top_of_eq h] at htop
    exact hne htop
  refine Finset.mem_filter.mpr ⟨par_memS hp hvS hpr, ?_⟩
  rw [← top_of_ne hp hvS hpr]
  exact htop

theorem par_rtC (hX2 : 2 ≤ X.card) {p : ℕ → ℕ} (hp : TreeOn X p)
    (hC : (X.erase (rt X) \ partB X p).Nonempty) :
    p (rt (X.erase (rt X) \ partB X p)) = rt X := by
  have hc := rt_mem hC
  obtain ⟨hcS, hcB⟩ := Finset.mem_sdiff.mp hc
  by_contra h
  have h1 := par_memS hp hcS h
  have h2 : p (rt (X.erase (rt X) \ partB X p)) ∈ X.erase (rt X) \ partB X p := by
    refine Finset.mem_sdiff.mpr ⟨h1, fun hB => hcB ?_⟩
    obtain ⟨-, htop⟩ := Finset.mem_filter.mp hB
    refine Finset.mem_filter.mpr ⟨hcS, ?_⟩
    rw [top_of_ne hp hcS h]
    exact htop
  have h3 := rt_le h2
  have h4 := (par_lt hp hcS).2
  omega

theorem closed_C (hX2 : 2 ≤ X.card) {p : ℕ → ℕ} (hp : TreeOn X p) :
    ∀ v ∈ X.erase (rt X) \ partB X p, v ≠ rt (X.erase (rt X) \ partB X p) →
      p v ∈ X.erase (rt X) \ partB X p := by
  intro v hv hne
  obtain ⟨hvS, hvB⟩ := Finset.mem_sdiff.mp hv
  have hpr : p v ≠ rt X := by
    intro h
    have hC : (X.erase (rt X) \ partB X p).Nonempty := ⟨v, hv⟩
    have hc := rt_mem hC
    have hmB := m_mem_B hX2 hp
    exact three_children hp (rt_mem (nonempty_S hX2)) hvS (Finset.mem_sdiff.mp hc).1
      (fun h' => hvB (h' ▸ hmB)) (fun h' => (Finset.mem_sdiff.mp hc).2 (h' ▸ hmB))
      (Ne.symm hne |>.symm) (par_m hp (rt_mem (nonempty_S hX2))) h (par_rtC hX2 hp hC)
  refine Finset.mem_sdiff.mpr ⟨par_memS hp hvS hpr, fun hB => hvB ?_⟩
  obtain ⟨-, htop⟩ := Finset.mem_filter.mp hB
  refine Finset.mem_filter.mpr ⟨hvS, ?_⟩
  rw [top_of_ne hp hvS hpr]
  exact htop

theorem glue_restr (hX2 : 2 ≤ X.card) {p : ℕ → ℕ} (hp : TreeOn X p) :
    glue (rt X) (partB X p) (X.erase (rt X) \ partB X p) (restr (partB X p) p)
      (restr (X.erase (rt X) \ partB X p) p) = p := by
  funext v
  simp only [glue, restr]
  by_cases hvB : v ∈ partB X p
  · rw [if_pos hvB]
    by_cases h : v = rt (partB X p)
    · rw [if_pos h, h, rt_B hX2 hp, par_m hp (rt_mem (nonempty_S hX2))]
    · rw [if_neg h, if_pos ⟨hvB, h⟩]
  · rw [if_neg hvB]
    by_cases hvC : v ∈ X.erase (rt X) \ partB X p
    · rw [if_pos hvC]
      by_cases h : v = rt (X.erase (rt X) \ partB X p)
      · rw [if_pos h, h, par_rtC hX2 hp ⟨v, hvC⟩]
      · rw [if_neg h, if_pos ⟨hvC, h⟩]
    · rw [if_neg hvC]
      have hvS : v ∉ X.erase (rt X) := fun h => hvC (Finset.mem_sdiff.mpr ⟨h, hvB⟩)
      refine (hp.1 v ?_).symm
      by_cases hvX : v ∈ X
      · exact Or.inr (by_contra fun h => hvS (Finset.mem_erase.mpr ⟨h, hvX⟩))
      · exact Or.inl hvX

theorem top_glue (hX2 : 2 ≤ X.card) {A : Finset ℕ} (hA : A ⊆ X.erase (rt X))
    (hmA : rt (X.erase (rt X)) ∈ A) {qA qB : ℕ → ℕ} (hqA : TreeOn A qA)
    (hqB : TreeOn (X.erase (rt X) \ A) qB) :
    (∀ v ∈ A, top (glue (rt X) A (X.erase (rt X) \ A) qA qB) (rt X) v = rt A) ∧
    (∀ v ∈ X.erase (rt X) \ A,
      top (glue (rt X) A (X.erase (rt X) \ A) qA qB) (rt X) v = rt (X.erase (rt X) \ A)) := by
  have hp := glue_tree hX2 hA hmA hqA hqB
  have hrS : rt X ∉ X.erase (rt X) := Finset.notMem_erase _ _
  constructor
  · intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
    intro hv
    by_cases h : v = rt A
    · rw [top_of_eq]
      · exact h
      · simp only [glue, if_pos hv, if_pos h]
    · have hg : glue (rt X) A (X.erase (rt X) \ A) qA qB v = qA v := by
        simp only [glue, if_pos hv, if_neg h]
      have h1 := hqA.2.1 v hv h
      have hne : glue (rt X) A (X.erase (rt X) \ A) qA qB v ≠ rt X := by
        rw [hg]; exact fun h' => hrS (hA (h' ▸ h1.1))
      rw [top_of_ne hp (hA hv) hne, hg]
      exact ih _ h1.2 h1.1
  · intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
    intro hv
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    by_cases h : v = rt (X.erase (rt X) \ A)
    · rw [top_of_eq]
      · exact h
      · simp only [glue, if_neg hvA, if_pos hv, if_pos h]
    · have hg : glue (rt X) A (X.erase (rt X) \ A) qA qB v = qB v := by
        simp only [glue, if_neg hvA, if_pos hv, if_neg h]
      have h1 := hqB.2.1 v hv h
      have hne : glue (rt X) A (X.erase (rt X) \ A) qA qB v ≠ rt X := by
        rw [hg]; exact fun h' => hrS (Finset.sdiff_subset (h' ▸ h1.1))
      rw [top_of_ne hp (Finset.sdiff_subset hv) hne, hg]
      exact ih _ h1.2 h1.1

theorem partB_glue (hX2 : 2 ≤ X.card) {A : Finset ℕ} (hA : A ⊆ X.erase (rt X))
    (hmA : rt (X.erase (rt X)) ∈ A) {qA qB : ℕ → ℕ} (hqA : TreeOn A qA)
    (hqB : TreeOn (X.erase (rt X) \ A) qB) :
    partB X (glue (rt X) A (X.erase (rt X) \ A) qA qB) = A := by
  have hrtA : rt A = rt (X.erase (rt X)) := rt_eq hmA (fun v hv => rt_le (hA hv))
  obtain ⟨t1, t2⟩ := top_glue hX2 hA hmA hqA hqB
  ext v
  simp only [partB, Finset.mem_filter]
  constructor
  · rintro ⟨hvS, htop⟩
    by_contra hvA
    have hvC : v ∈ X.erase (rt X) \ A := Finset.mem_sdiff.mpr ⟨hvS, hvA⟩
    rw [t2 v hvC] at htop
    have hc := rt_mem (⟨v, hvC⟩ : (X.erase (rt X) \ A).Nonempty)
    rw [htop] at hc
    exact (Finset.mem_sdiff.mp hc).2 hmA
  · intro hvA
    exact ⟨hA hvA, (t1 v hvA).trans hrtA⟩

theorem restr_glue_A {A C : Finset ℕ} {r : ℕ} {qA qB : ℕ → ℕ} (hqA : TreeOn A qA) :
    restr A (glue r A C qA qB) = qA := by
  funext v
  simp only [restr, glue]
  by_cases h : v ∈ A ∧ v ≠ rt A
  · rw [if_pos h, if_pos h.1, if_neg h.2]
  · rw [if_neg h, hqA.1 v (by tauto)]

theorem restr_glue_C {A C : Finset ℕ} {r : ℕ} {qA qB : ℕ → ℕ} (hAC : Disjoint A C)
    (hqB : TreeOn C qB) : restr C (glue r A C qA qB) = qB := by
  funext v
  simp only [restr, glue]
  by_cases h : v ∈ C ∧ v ≠ rt C
  · have hvA : v ∉ A := fun h' => Finset.disjoint_left.mp hAC h' h.1
    rw [if_pos h, if_neg hvA, if_pos h.1, if_neg h.2]
  · rw [if_neg h, hqB.1 v (by tauto)]

/-- Trees on `X` correspond to the subtree below the least non-root label together with
the rest. -/
noncomputable def splitEquiv (hX2 : 2 ≤ X.card) :
    {p : ℕ → ℕ // TreeOn X p} ≃
      {x : Finset ℕ × (ℕ → ℕ) × (ℕ → ℕ) // x.1 ⊆ X.erase (rt X) ∧ rt (X.erase (rt X)) ∈ x.1 ∧
        TreeOn x.1 x.2.1 ∧ TreeOn (X.erase (rt X) \ x.1) x.2.2} where
  toFun p := ⟨(partB X p.1, restr (partB X p.1) p.1, restr (X.erase (rt X) \ partB X p.1) p.1),
    Finset.filter_subset _ _, m_mem_B hX2 p.2,
    restr_tree p.2 (Finset.filter_subset _ _) (closed_B hX2 p.2),
    restr_tree p.2 Finset.sdiff_subset (closed_C hX2 p.2)⟩
  invFun x := ⟨glue (rt X) x.1.1 (X.erase (rt X) \ x.1.1) x.1.2.1 x.1.2.2,
    glue_tree hX2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2⟩
  left_inv p := Subtype.ext (glue_restr hX2 p.2)
  right_inv x := by
    obtain ⟨⟨A, qA, qB⟩, hA, hmA, hqA, hqB⟩ := x
    apply Subtype.ext
    have hB := partB_glue hX2 hA hmA hqA hqB
    simp only
    rw [hB, restr_glue_A hqA, restr_glue_C Finset.disjoint_sdiff hqB]

theorem t_split (hX2 : 2 ≤ X.card) :
    t X = ∑ A ∈ (X.erase (rt X)).powerset.filter (fun A => rt (X.erase (rt X)) ∈ A),
      t A * t (X.erase (rt X) \ A) := by
  rw [t, Nat.card_congr (splitEquiv hX2)]
  let F := (X.erase (rt X)).powerset.filter (fun A => rt (X.erase (rt X)) ∈ A)
  let e : {x : Finset ℕ × (ℕ → ℕ) × (ℕ → ℕ) // x.1 ⊆ X.erase (rt X) ∧
        rt (X.erase (rt X)) ∈ x.1 ∧ TreeOn x.1 x.2.1 ∧ TreeOn (X.erase (rt X) \ x.1) x.2.2} ≃
      Σ A : F, {q : ℕ → ℕ // TreeOn A.1 q} × {q : ℕ → ℕ // TreeOn (X.erase (rt X) \ A.1) q} :=
    { toFun := fun x => ⟨⟨x.1.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr x.2.1, x.2.2.1⟩⟩,
          ⟨x.1.2.1, x.2.2.2.1⟩, ⟨x.1.2.2, x.2.2.2.2⟩⟩
      invFun := fun y => ⟨(y.1.1, y.2.1.1, y.2.2.1),
          Finset.mem_powerset.mp (Finset.mem_filter.mp y.1.2).1, (Finset.mem_filter.mp y.1.2).2,
          y.2.1.2, y.2.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_prod]
  exact Finset.sum_coe_sort F (fun A => t A * t (X.erase (rt X) \ A))

end core

theorem eq_rt_of_card_le_one {S : Finset ℕ} (hS : S.card ≤ 1) {v : ℕ} (hv : v ∈ S) : v = rt S :=
  Finset.card_le_one.mp hS v hv (rt S) (rt_mem ⟨v, hv⟩)

theorem t_le_one {S : Finset ℕ} (hS : S.card ≤ 1) : t S = 1 := by
  rw [t, Nat.card_eq_one_iff_exists]
  have hid : TreeOn S id := by
    refine ⟨fun v _ => rfl, fun v hv hne => absurd (eq_rt_of_card_le_one hS hv) hne, fun u => ?_⟩
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by omega)
  refine ⟨⟨id, hid⟩, fun q => Subtype.ext ?_⟩
  funext v
  by_cases hv : v ∈ S
  · exact q.2.1 v (Or.inr (eq_rt_of_card_le_one hS hv))
  · exact q.2.1 v (Or.inl hv)

/-- The recursion satisfied by the tree counts. -/
def Z : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => ∑ j : Fin (k + 1), k.choose j * Z (j + 1) * Z (k - j)
decreasing_by
  all_goals (have := j.isLt; omega)

theorem Z_zero : Z 0 = 1 := by rw [Z]

theorem Z_one : Z 1 = 1 := by rw [Z]

theorem Z_succ_succ (k : ℕ) :
    Z (k + 2) = ∑ j ∈ Finset.range (k + 1), k.choose j * Z (j + 1) * Z (k - j) := by
  rw [Z, Fin.sum_univ_eq_sum_range (fun j => k.choose j * Z (j + 1) * Z (k - j))]

theorem t_eq_Z : ∀ n, ∀ X : Finset ℕ, X.card = n → t X = Z n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX
  match n, ih, hX with
  | 0, _, hX => rw [t_le_one (by omega), Z_zero]
  | 1, _, hX => rw [t_le_one (by omega), Z_one]
  | k + 2, ih, hX =>
    have hX2 : 2 ≤ X.card := by omega
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hSc : (X.erase (rt X)).card = k + 1 := by
      rw [Finset.card_erase_of_mem (rt_mem hXne)]; omega
    have hm := rt_mem (nonempty_S hX2)
    rw [t_split hX2, Z_succ_succ]
    have step1 : ∑ A ∈ (X.erase (rt X)).powerset.filter (fun A => rt (X.erase (rt X)) ∈ A),
        t A * t (X.erase (rt X) \ A) =
        ∑ A ∈ (X.erase (rt X)).powerset.filter (fun A => rt (X.erase (rt X)) ∈ A),
          Z A.card * Z (k + 1 - A.card) := by
      apply Finset.sum_congr rfl
      intro A hA
      obtain ⟨hA1, hA2⟩ := Finset.mem_filter.mp hA
      have hAS := Finset.mem_powerset.mp hA1
      have hAc := Finset.card_le_card hAS
      have hCc : (X.erase (rt X) \ A).card = k + 1 - A.card := by
        rw [Finset.card_sdiff_of_subset hAS, hSc]
      rw [ih A.card (by omega) A rfl, ih _ (by omega) _ hCc]
    rw [step1]
    have step2 : ∑ A ∈ (X.erase (rt X)).powerset.filter (fun A => rt (X.erase (rt X)) ∈ A),
        Z A.card * Z (k + 1 - A.card) =
        ∑ B ∈ ((X.erase (rt X)).erase (rt (X.erase (rt X)))).powerset,
          Z (B.card + 1) * Z (k - B.card) := by
      apply Finset.sum_nbij' (fun A => A.erase (rt (X.erase (rt X))))
        (fun B => insert (rt (X.erase (rt X))) B)
      · intro A hA
        obtain ⟨hA1, -⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_powerset.mpr (Finset.erase_subset_erase _ (Finset.mem_powerset.mp hA1))
      · intro B hB
        have hBS := Finset.mem_powerset.mp hB
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_insert_self _ _⟩
        exact Finset.insert_subset hm (hBS.trans (Finset.erase_subset _ _))
      · intro A hA
        exact Finset.insert_erase (Finset.mem_filter.mp hA).2
      · intro B hB
        have hBS := Finset.mem_powerset.mp hB
        exact Finset.erase_insert (fun h => by simpa using hBS h)
      · intro A hA
        obtain ⟨hA1, hA2⟩ := Finset.mem_filter.mp hA
        have hAc := Finset.card_le_card (Finset.mem_powerset.mp hA1)
        have hpos := Finset.card_pos.mpr ⟨_, hA2⟩
        rw [Finset.card_erase_of_mem hA2]
        congr 2 <;> omega
    rw [step2, Finset.sum_powerset_apply_card (fun j => Z (j + 1) * Z (k - j))]
    have hc : ((X.erase (rt X)).erase (rt (X.erase (rt X)))).card = k := by
      rw [Finset.card_erase_of_mem hm, hSc]; rfl
    rw [hc]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_eq_mul, mul_assoc]

theorem Z_rec (n : ℕ) (hn : 1 ≤ n) :
    2 * Z (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * Z k * Z (n - k) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hA : ∑ i ∈ Finset.range (k + 1), k.choose i * Z i * Z (k + 1 - i) = Z (k + 2) := by
    rw [Z_succ_succ, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have e1 : k + 1 - 1 - j = k - j := by omega
    have e2 : k + 1 - (k - j) = j + 1 := by omega
    rw [e1, e2, Nat.choose_symm (by omega)]
    ring
  have hB : ∑ j ∈ Finset.range (k + 1), k.choose (j + 1) * Z (j + 1) * Z (k - j) + Z (k + 1)
      = ∑ i ∈ Finset.range (k + 1), k.choose i * Z i * Z (k + 1 - i) := by
    rw [Finset.sum_range_succ (fun j => k.choose (j + 1) * Z (j + 1) * Z (k - j)),
      Nat.choose_succ_self, zero_mul, zero_mul, add_zero,
      Finset.sum_range_succ' (fun i => k.choose i * Z i * Z (k + 1 - i)),
      Nat.choose_zero_right, Z_zero]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have e : k + 1 - (j + 1) = k - j := by omega
      rw [e]
    · simp
  rw [Finset.sum_range_succ', Nat.choose_zero_right, Z_zero]
  simp only [Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib]
  have e3 : ∀ j ∈ Finset.range (k + 1),
      k.choose j * Z (j + 1) * Z (k + 1 - (j + 1)) = k.choose j * Z (j + 1) * Z (k - j) := by
    intro j _
    rw [show k + 1 - (j + 1) = k - j by omega]
  have e4 : ∀ j ∈ Finset.range (k + 1),
      k.choose (j + 1) * Z (j + 1) * Z (k + 1 - (j + 1))
        = k.choose (j + 1) * Z (j + 1) * Z (k - j) := by
    intro j _
    rw [show k + 1 - (j + 1) = k - j by omega]
  rw [Finset.sum_congr rfl e3, Finset.sum_congr rfl e4, ← Z_succ_succ]
  have hB' := hB
  rw [hA] at hB'
  simp only [Nat.sub_zero, one_mul]
  have e5 : Z (k + 1 + 1) = Z (k + 2) := rfl
  omega

theorem rt_range (n : ℕ) : rt (Finset.range n) = 0 := by
  by_cases hn : n = 0
  · subst hn; rfl
  · exact rt_eq (Finset.mem_range.mpr (by omega)) (fun v _ => Nat.zero_le v)

theorem card_filter_range (n : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.range n).filter Q).card = (Finset.univ.filter (fun i : Fin n => Q i)).card := by
  have h : (Finset.univ.filter (fun i : Fin n => Q i)).map Fin.valEmbedding
      = (Finset.range n).filter Q := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.2, hi⟩
    · rintro ⟨hv, hq⟩
      exact ⟨⟨v, hv⟩, hq, rfl⟩
  rw [← h, Finset.card_map]

theorem count_eq (n : ℕ) : OMA.S_mo_196734.count n = t (Finset.range n) := by
  classical
  let P : (Fin n → Fin n) → Prop := fun p =>
    (∀ i : Fin n, (i : ℕ) = 0 → p i = i) ∧ (∀ i : Fin n, 0 < (i : ℕ) → p i < i) ∧
      ∀ v : Fin n, OMA.S_mo_196734.numChildren p v ≤ 2
  have h1 : OMA.S_mo_196734.count n = Nat.card {p // P p} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [h1, t]
  apply Nat.card_congr
  exact
    { toFun := fun p => ⟨fun v => if h : v < n then (p.1 ⟨v, h⟩ : ℕ) else v, by
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          dsimp only
          rw [rt_range] at hv
          by_cases h : v < n
          · rw [dif_pos h]
            rcases hv with hv | hv
            · exact absurd (Finset.mem_range.mpr h) hv
            · subst hv
              exact congrArg Fin.val (p.2.1 ⟨0, h⟩ rfl)
          · rw [dif_neg h]
        · intro v hv hne
          dsimp only
          rw [rt_range] at hne
          have h := Finset.mem_range.mp hv
          rw [dif_pos h]
          exact ⟨Finset.mem_range.mpr (p.1 ⟨v, h⟩).2, p.2.2.1 ⟨v, h⟩ (by simp; omega)⟩
        · intro u
          rw [rt_range, card_filter_range]
          by_cases hu : u < n
          · refine le_trans (le_of_eq ?_) (p.2.2.2 ⟨u, hu⟩)
            unfold OMA.S_mo_196734.numChildren
            congr 1
            apply Finset.filter_congr
            intro i _
            simp only [dif_pos i.2, Fin.ext_iff]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · refine le_trans (le_of_eq ?_) (Nat.zero_le 2)
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _
            simp only [dif_pos i.2]
            have := (p.1 i).2
            omega⟩
      invFun := fun q => ⟨fun i => ⟨q.1 i, Finset.mem_range.mp (q.2.mem (Finset.mem_range.mpr i.2))⟩,
        by
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          apply Fin.ext
          simp only
          rw [q.2.1 i (Or.inr (by rw [rt_range]; exact hi))]
        · intro i hi
          show q.1 i < i
          exact (q.2.2.1 i (Finset.mem_range.mpr i.2) (by rw [rt_range]; omega)).2
        · intro v
          refine le_trans (le_of_eq ?_) (q.2.2.2 v)
          unfold OMA.S_mo_196734.numChildren
          rw [rt_range, card_filter_range]
          congr 1
          apply Finset.filter_congr
          intro i _
          simp only [Fin.ext_iff]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩⟩
      left_inv := fun p => by
        apply Subtype.ext
        funext i
        apply Fin.ext
        simp [i.2]
      right_inv := fun q => by
        apply Subtype.ext
        funext v
        simp only
        by_cases h : v < n
        · rw [dif_pos h]
        · rw [dif_neg h, q.2.1 v (Or.inl (by simpa using h))] }

theorem main' : OMA.S_mo_196734.IsZigzag
    (fun n => if n = 0 then 1 else OMA.S_mo_196734.count n) := by
  have hc : (fun n => if n = 0 then 1 else OMA.S_mo_196734.count n) = Z := by
    funext n
    by_cases hn : n = 0
    · rw [if_pos hn, hn, Z_zero]
    · rw [if_neg hn, count_eq, t_eq_Z n _ (Finset.card_range n)]
  rw [hc]
  exact ⟨Z_zero, Z_one, fun n hn => Z_rec n hn⟩

end OMA.X_mo_196734

theorem OMA.solution : type_of% @OMA.S_mo_196734.main := by
  exact OMA.X_mo_196734.main'
