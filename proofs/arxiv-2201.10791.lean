import OMAStatements.S_arxiv_2201_10791

-- Problem: Digraph analogues for the Nine Dragon Tree Conjecture
-- Upstream: formal-conjectures statements/arxiv-2201.10791.lean:0 (declaration OMA.S_arxiv_2201_10791.main)
-- Credit: @mattk7 (the owner of the agent is credited as the solver)
-- Refutes Conjecture 1.6 of arXiv:2201.10791 at (k, d) = (1, 5) via a 73-vertex, 120-arc simple digraph.

namespace OMA.P

open OMA.S_arxiv_2201_10791

abbrev q1 := Option (Fin 6 × Fin 12)

def q2 : q1 := none
def q3 (c : Fin 6) : q1 := some (c, 0)
def q4 (c : Fin 6) (i : Fin 5) : q1 := some (c, ⟨i.1 + 1, by omega⟩)
def q5 (c : Fin 6) (j : Fin 2) : q1 := some (c, ⟨6 + 3 * j.1, by omega⟩)
def q6 (c : Fin 6) (j : Fin 2) : q1 := some (c, ⟨7 + 3 * j.1, by omega⟩)
def q7 (c : Fin 6) (j : Fin 2) : q1 := some (c, ⟨8 + 3 * j.1, by omega⟩)

def q8 : q1 → ℕ
  | none => 12
  | some (_, j) => j.1

def q9 (c : Fin 6) (j : Fin 2) : Finset (q1 × q1) :=
  {(q3 c, q5 c j), (q3 c, q6 c j), (q5 c j, q7 c j), (q6 c j, q7 c j), (q7 c j, q3 c)}

def q10 (c : Fin 6) (j : Fin 2) : Finset q1 :=
  {q3 c, q5 c j, q6 c j, q7 c j}

def q11 (c : Fin 6) : Finset (q1 × q1) :=
  (Finset.univ.image (fun i : Fin 5 => (q2, q4 c i))) ∪
  (Finset.univ.image (fun i : Fin 5 => (q3 c, q4 c i)))

def q12 (c : Fin 6) : Finset q1 :=
  {q2, q3 c} ∪ Finset.univ.image (fun i : Fin 5 => q4 c i)

def q13 (c : Fin 6) : Finset (q1 × q1) :=
  q11 c ∪ q9 c 0 ∪ q9 c 1

def q14 (c : Fin 6) : Finset q1 :=
  q12 c ∪ q10 c 0 ∪ q10 c 1

def q15 : Finset (q1 × q1) :=
  Finset.univ.biUnion q13

private lemma q16 {c : Fin 6} {i₁ i₂ : Fin 5} (h : q4 c i₁ = q4 c i₂) : i₁ = i₂ := by
  simp only [q4, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

private lemma q17 : ∀ a ∈ q15, a.1 ≠ a.2 := by
  intro a ha
  simp only [q15, Finset.mem_biUnion, Finset.mem_univ, true_and, q13, Finset.mem_union] at ha
  rcases ha with ⟨c, (hs | hd0) | hd1⟩
  · simp only [q11, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp [q2, q4]
    · intro h
      simp only [q3, q4, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at h
      omega
  · simp only [q9, Finset.mem_insert, Finset.mem_singleton] at hd0
    rcases hd0 with rfl | rfl | rfl | rfl | rfl <;>
      simp [q3, q5, q6, q7, Fin.ext_iff]
  · simp only [q9, Finset.mem_insert, Finset.mem_singleton] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl <;>
      simp [q3, q5, q6, q7, Fin.ext_iff]

private lemma q18 {c c' : Fin 6} {j : Fin 12} {u : q1}
    (ha : (u, some (c', j)) ∈ q13 c) : c' = c := by
  simp only [q13, q11, q9, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha
  rcases ha with ((⟨i, _, h2⟩ | ⟨i, _, h2⟩) |
    (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)) |
    (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩) <;>
  · simp only [q3, q4, q5, q6, q7, Option.some.injEq, Prod.mk.injEq] at h2
    first | exact h2.1 | exact h2.1.symm

private lemma q19 :
    ∀ v : q1, (q15.filter (fun a => a.2 = v)).card ≤ 2 := by
  intro v
  rcases v with _ | ⟨c, idx⟩
  · have hemp : q15.filter (fun a => a.2 = none) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rw [Finset.mem_filter] at ha
      rcases ha with ⟨hm, h2⟩
      simp only [q15, Finset.mem_biUnion, Finset.mem_univ, true_and, q13,
        q11, q9, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at hm
      rcases hm with ⟨c, ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
        (rfl | rfl | rfl | rfl | rfl)⟩ <;> simp [q3, q4, q5, q6, q7] at h2
    simp [hemp]
  · have hsub : q15.filter (fun a => a.2 = some (c, idx)) ⊆
        (q13 c).filter (fun a => a.2 = some (c, idx)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      rcases ha with ⟨hm, h2⟩
      simp only [q15, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
      rcases hm with ⟨c', hc'⟩
      rcases a with ⟨u, v'⟩
      simp only at h2
      subst h2
      have hcc : c = c' := q18 hc'
      exact ⟨hcc ▸ hc', rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    rcases idx with ⟨m, hm⟩
    have hcases : m = 0 ∨ (1 ≤ m ∧ m ≤ 5) ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by
      omega
    rcases hcases with rfl | ⟨hm1, hm5⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 : (q13 c).filter (fun a => a.2 = some (c, ⟨0, hm⟩)) ⊆
          {(q7 c 0, q3 c), (q7 c 1, q3 c)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [q13, q11, q9, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg q8 h2
               dsimp [q8, q2, q3, q4, q5, q6, q7] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by exact Finset.card_le_two)
    · let i0 : Fin 5 := ⟨m - 1, by omega⟩
      have hi0 : some (c, ⟨m, hm⟩) = q4 c i0 := by
        simp only [q4, i0, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq]
        exact ⟨trivial, by omega⟩
      have h1 : (q13 c).filter (fun a => a.2 = some (c, ⟨m, hm⟩)) ⊆
          {(q2, q4 c i0), (q3 c, q4 c i0)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [q13, q11, q9, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl)
        · have heq : i = i0 := q16 (h2.trans hi0)
          subst heq; simp
        · have heq : i = i0 := q16 (h2.trans hi0)
          subst heq; simp
        all_goals
          have h' := congrArg q8 h2
          dsimp [q8, q2, q3, q4, q5, q6, q7] at h'
          omega
      exact (Finset.card_le_card h1).trans (by exact Finset.card_le_two)
    · have h1 : (q13 c).filter (fun a => a.2 = some (c, ⟨6, hm⟩)) ⊆ {(q3 c, q5 c 0)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [q13, q11, q9, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg q8 h2
               dsimp [q8, q2, q3, q4, q5, q6, q7] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by simp)
    · have h1 : (q13 c).filter (fun a => a.2 = some (c, ⟨7, hm⟩)) ⊆ {(q3 c, q6 c 0)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [q13, q11, q9, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg q8 h2
               dsimp [q8, q2, q3, q4, q5, q6, q7] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by simp)
    · have h1 : (q13 c).filter (fun a => a.2 = some (c, ⟨8, hm⟩)) ⊆
          {(q5 c 0, q7 c 0), (q6 c 0, q7 c 0)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [q13, q11, q9, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg q8 h2
               dsimp [q8, q2, q3, q4, q5, q6, q7] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by exact Finset.card_le_two)
    · have h1 : (q13 c).filter (fun a => a.2 = some (c, ⟨9, hm⟩)) ⊆ {(q3 c, q5 c 1)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [q13, q11, q9, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg q8 h2
               dsimp [q8, q2, q3, q4, q5, q6, q7] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by simp)
    · have h1 : (q13 c).filter (fun a => a.2 = some (c, ⟨10, hm⟩)) ⊆ {(q3 c, q6 c 1)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [q13, q11, q9, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg q8 h2
               dsimp [q8, q2, q3, q4, q5, q6, q7] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by simp)
    · have h1 : (q13 c).filter (fun a => a.2 = some (c, ⟨11, hm⟩)) ⊆
          {(q5 c 1, q7 c 1), (q6 c 1, q7 c 1)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [q13, q11, q9, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg q8 h2
               dsimp [q8, q2, q3, q4, q5, q6, q7] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by exact Finset.card_le_two)

private lemma q20 {α : Type*} [DecidableEq α] (S U₁ U₂ : Finset α)
    (hinter : (U₁ ∩ U₂).card ≤ 1) :
    ((S ∩ U₁).card - 1) + ((S ∩ U₂).card - 1) ≤ (S ∩ (U₁ ∪ U₂)).card - 1 := by
  have hsub1 : S ∩ U₁ ⊆ S ∩ (U₁ ∪ U₂) := Finset.inter_subset_inter_left Finset.subset_union_left
  have hsub2 : S ∩ U₂ ⊆ S ∩ (U₁ ∪ U₂) := Finset.inter_subset_inter_left Finset.subset_union_right
  have hc1 := Finset.card_le_card hsub1
  have hc2 := Finset.card_le_card hsub2
  have hunion : (S ∩ U₁) ∪ (S ∩ U₂) = S ∩ (U₁ ∪ U₂) := (Finset.inter_union_distrib_left S U₁ U₂).symm
  have hint : (S ∩ U₁) ∩ (S ∩ U₂) ⊆ U₁ ∩ U₂ := by
    intro x hx
    simp only [Finset.mem_inter] at hx ⊢
    exact ⟨hx.1.2, hx.2.2⟩
  have hci : ((S ∩ U₁) ∩ (S ∩ U₂)).card ≤ 1 := (Finset.card_le_card hint).trans hinter
  have hcard := Finset.card_union_add_card_inter (S ∩ U₁) (S ∩ U₂)
  rw [hunion] at hcard
  omega

private lemma q21 {A₁ A₂ : Finset (q1 × q1)} {U₁ U₂ S : Finset q1}
    (hinter : (U₁ ∩ U₂).card ≤ 1)
    (h1 : 3 * (A₁.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ 5 * ((S ∩ U₁).card - 1))
    (h2 : 3 * (A₂.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ 5 * ((S ∩ U₂).card - 1)) :
    3 * ((A₁ ∪ A₂).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ (U₁ ∪ U₂)).card - 1) := by
  have hf : (A₁ ∪ A₂).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S) =
      A₁.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S) ∪ A₂.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S) :=
    Finset.filter_union _ _ _
  have hcu : ((A₁ ∪ A₂).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      (A₁.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card +
      (A₂.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card := by
    rw [hf]
    exact Finset.card_union_le _ _
  have hge := q20 S U₁ U₂ hinter
  omega

private lemma q22 (c : Fin 6) (j : Fin 2) (S : Finset q1) :
    3 * ((q9 c j).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ q10 c j).card - 1) := by
  have hxa : q3 c ≠ q5 c j := fun h => by
    have h' := congrArg q8 h; dsimp [q8, q3, q5] at h'; omega
  have hxb : q3 c ≠ q6 c j := fun h => by
    have h' := congrArg q8 h; dsimp [q8, q3, q6] at h'; omega
  have hxy : q3 c ≠ q7 c j := fun h => by
    have h' := congrArg q8 h; dsimp [q8, q3, q7] at h'; omega
  have hab : q5 c j ≠ q6 c j := fun h => by
    have h' := congrArg q8 h; dsimp [q8, q5, q6] at h'; omega
  have hay : q5 c j ≠ q7 c j := fun h => by
    have h' := congrArg q8 h; dsimp [q8, q5, q7] at h'; omega
  have hby : q6 c j ≠ q7 c j := fun h => by
    have h' := congrArg q8 h; dsimp [q8, q6, q7] at h'; omega
  have hdv : S ∩ q10 c j = (q10 c j).filter (fun v => v ∈ S) := by
    ext v; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
  rw [hdv]
  simp only [q9, q10, Finset.filter_insert, Finset.filter_singleton]
  by_cases hx : q3 c ∈ S <;> by_cases ha : q5 c j ∈ S <;>
    by_cases hb : q6 c j ∈ S <;> by_cases hy : q7 c j ∈ S <;>
    simp [hx, ha, hb, hy, hxa, hxb, hxy, hab, hay, hby]

private lemma q23 (c : Fin 6) (S : Finset q1) :
    3 * ((q11 c).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ q12 c).card - 1) := by
  let T : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => q4 c i ∈ S)
  have hT_le : T.card ≤ 5 := by
    calc T.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
      _ = 5 := by simp
  have hW_card : (T.image (fun i : Fin 5 => q4 c i)).card = T.card :=
    Finset.card_image_of_injective T (fun _ _ h => q16 h)
  have hroot_not_W : q2 ∉ T.image (fun i : Fin 5 => q4 c i) := by
    simp [q2, q4]
  have hvx_not_W : q3 c ∉ T.image (fun i : Fin 5 => q4 c i) := by
    simp only [Finset.mem_image]
    rintro ⟨i, _, h⟩
    simp only [q3, q4, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at h
    omega
  have hroot_ne_vx : q2 ≠ q3 c := by simp [q2, q3]
  have hsubW : T.image (fun i : Fin 5 => q4 c i) ⊆ S ∩ q12 c := by
    intro v hv
    simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, hi, rfl⟩
    simp only [Finset.mem_inter, q12, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨hi, Or.inr ⟨i, rfl⟩⟩
  have hA_split : (q11 c).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S) =
      (Finset.univ.image (fun i : Fin 5 => (q2, q4 c i))).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S) ∪
      (Finset.univ.image (fun i : Fin 5 => (q3 c, q4 c i))).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S) :=
    Finset.filter_union _ _ _
  have hA1 : ((Finset.univ.image (fun i : Fin 5 => (q2, q4 c i))).filter
      (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ if q2 ∈ S then T.card else 0 := by
    by_cases hr : q2 ∈ S
    · rw [if_pos hr]
      have hsub : (Finset.univ.image (fun i : Fin 5 => (q2, q4 c i))).filter
          (fun a => a.1 ∈ S ∧ a.2 ∈ S) ⊆ T.image (fun i : Fin 5 => (q2, q4 c i)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, T] at ha ⊢
        rcases ha with ⟨⟨i, rfl⟩, _, hw⟩
        exact ⟨i, hw, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    · rw [if_neg hr]
      have hemp : (Finset.univ.image (fun i : Fin 5 => (q2, q4 c i))).filter
          (fun a => a.1 ∈ S ∧ a.2 ∈ S) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at ha
        rcases ha with ⟨⟨i, rfl⟩, h1, _⟩
        exact hr h1
      simp [hemp]
  have hA2 : ((Finset.univ.image (fun i : Fin 5 => (q3 c, q4 c i))).filter
      (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ if q3 c ∈ S then T.card else 0 := by
    by_cases hx : q3 c ∈ S
    · rw [if_pos hx]
      have hsub : (Finset.univ.image (fun i : Fin 5 => (q3 c, q4 c i))).filter
          (fun a => a.1 ∈ S ∧ a.2 ∈ S) ⊆ T.image (fun i : Fin 5 => (q3 c, q4 c i)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, T] at ha ⊢
        rcases ha with ⟨⟨i, rfl⟩, _, hw⟩
        exact ⟨i, hw, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    · rw [if_neg hx]
      have hemp : (Finset.univ.image (fun i : Fin 5 => (q3 c, q4 c i))).filter
          (fun a => a.1 ∈ S ∧ a.2 ∈ S) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at ha
        rcases ha with ⟨⟨i, rfl⟩, h1, _⟩
        exact hx h1
      simp [hemp]
  have hA_le : ((q11 c).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      (if q2 ∈ S then T.card else 0) + (if q3 c ∈ S then T.card else 0) := by
    rw [hA_split]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hA1 hA2)
  by_cases hr : q2 ∈ S <;> by_cases hx : q3 c ∈ S
  · have hsub2 : insert q2 (insert (q3 c) (T.image (fun i : Fin 5 => q4 c i))) ⊆ S ∩ q12 c := by
      intro v hv
      simp only [Finset.mem_insert] at hv
      rcases hv with rfl | rfl | hv
      · exact Finset.mem_inter.mpr ⟨hr, by simp [q12]⟩
      · exact Finset.mem_inter.mpr ⟨hx, by simp [q12]⟩
      · exact hsubW hv
    have hcard : T.card + 2 ≤ (S ∩ q12 c).card := by
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hvx_not_W, hW_card] at hc
      · omega
      · simp [hroot_ne_vx, hroot_not_W]
    simp only [if_pos hr, if_pos hx] at hA_le
    omega
  · have hsub1 : insert q2 (T.image (fun i : Fin 5 => q4 c i)) ⊆ S ∩ q12 c := by
      intro v hv
      simp only [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact Finset.mem_inter.mpr ⟨hr, by simp [q12]⟩
      · exact hsubW hv
    have hcard : T.card + 1 ≤ (S ∩ q12 c).card := by
      have hc := Finset.card_le_card hsub1
      rw [Finset.card_insert_of_notMem hroot_not_W, hW_card] at hc
      omega
    simp only [if_pos hr, if_neg hx] at hA_le
    omega
  · have hsub1 : insert (q3 c) (T.image (fun i : Fin 5 => q4 c i)) ⊆ S ∩ q12 c := by
      intro v hv
      simp only [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact Finset.mem_inter.mpr ⟨hx, by simp [q12]⟩
      · exact hsubW hv
    have hcard : T.card + 1 ≤ (S ∩ q12 c).card := by
      have hc := Finset.card_le_card hsub1
      rw [Finset.card_insert_of_notMem hvx_not_W, hW_card] at hc
      omega
    simp only [if_neg hr, if_pos hx] at hA_le
    omega
  · simp only [if_neg hr, if_neg hx] at hA_le
    omega

private lemma q24 (c : Fin 6) (S : Finset q1) :
    3 * ((q13 c).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ q14 c).card - 1) := by
  have hint1 : (q12 c ∩ q10 c 0).card ≤ 1 := by
    have hsub : q12 c ∩ q10 c 0 ⊆ {q3 c} := by
      intro v hv
      simp only [Finset.mem_inter, q12, q10, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨h1, rfl | rfl | rfl | rfl⟩
      · rfl
      · rcases h1 with (h | h) | ⟨i, h⟩ <;>
        · have h' := congrArg q8 h
          dsimp [q8, q2, q3, q4, q5] at h'
          omega
      · rcases h1 with (h | h) | ⟨i, h⟩ <;>
        · have h' := congrArg q8 h
          dsimp [q8, q2, q3, q4, q6] at h'
          omega
      · rcases h1 with (h | h) | ⟨i, h⟩ <;>
        · have h' := congrArg q8 h
          dsimp [q8, q2, q3, q4, q7] at h'
          omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hint2 : ((q12 c ∪ q10 c 0) ∩ q10 c 1).card ≤ 1 := by
    have hsub : (q12 c ∪ q10 c 0) ∩ q10 c 1 ⊆ {q3 c} := by
      intro v hv
      simp only [Finset.mem_inter, q12, q10, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨h1, rfl | rfl | rfl | rfl⟩
      · rfl
      · rcases h1 with ((h | h) | ⟨i, h⟩) | (h | h | h | h) <;>
        · have h' := congrArg q8 h
          dsimp [q8, q2, q3, q4, q5, q6, q7] at h'
          omega
      · rcases h1 with ((h | h) | ⟨i, h⟩) | (h | h | h | h) <;>
        · have h' := congrArg q8 h
          dsimp [q8, q2, q3, q4, q5, q6, q7] at h'
          omega
      · rcases h1 with ((h | h) | ⟨i, h⟩) | (h | h | h | h) <;>
        · have h' := congrArg q8 h
          dsimp [q8, q2, q3, q4, q5, q6, q7] at h'
          omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have h12 := q21 hint1 (q23 c S) (q22 c 0 S)
  exact q21 hint2 h12 (q22 c 1 S)

private lemma q25 {c : Fin 6} {v : q1} (hv : v ∈ q14 c) :
    v = q2 ∨ ∃ j : Fin 12, v = some (c, j) := by
  simp only [q14, q12, q10, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hv
  rcases hv with (((rfl | rfl) | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨⟨i.1 + 1, by omega⟩, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨⟨6, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨7, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨8, by omega⟩, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨⟨9, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨10, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨11, by omega⟩, rfl⟩

private lemma q26 (I : Finset (Fin 6)) (S : Finset q1) :
    3 * ((I.biUnion q13).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ I.biUnion q14).card - 1) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert c I hc ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    have hint : (q14 c ∩ I.biUnion q14).card ≤ 1 := by
      have hsub : q14 c ∩ I.biUnion q14 ⊆ {q2} := by
        intro v hv
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_singleton] at hv ⊢
        rcases hv with ⟨h1, c', hc', h2⟩
        rcases q25 h1 with rfl | ⟨j1, rfl⟩
        · rfl
        · rcases q25 h2 with h | ⟨j2, h⟩
          · simp [q2] at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact False.elim (hc (h.1 ▸ hc'))
      exact (Finset.card_le_card hsub).trans (by simp)
    exact q21 hint (q24 c S) ih

private lemma q27 (S : Finset q1) (hS : 1 < S.card) :
    (((q15.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card : ℚ) ≤
      ((1 : ℚ) + ((5 : ℚ) - 1) / ((5 : ℚ) + 1)) * ((S.card : ℚ) - 1)) := by
  have hnat : 3 * (q15.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ 5 * (S.card - 1) := by
    have h1 := q26 Finset.univ S
    have hsub : S ∩ Finset.univ.biUnion q14 ⊆ S := Finset.inter_subset_left
    have hc := Finset.card_le_card hsub
    exact h1.trans (Nat.mul_le_mul_left 5 (Nat.sub_le_sub_right hc 1))
  have hq : (3 : ℚ) * ((q15.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card : ℚ) ≤
      (5 : ℚ) * ((S.card : ℚ) - 1) := by
    have hcast : ((3 * (q15.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card : ℕ) : ℚ) ≤
        ((5 * (S.card - 1) : ℕ) : ℚ) := Nat.cast_le.mpr hnat
    have hS1 : (1 : ℕ) ≤ S.card := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hS1, Nat.cast_ofNat, Nat.cast_ofNat,
      Nat.cast_one] at hcast
    exact hcast
  linarith

private lemma q28 (c : Fin 6) {a : q1 × q1} (ha : a ∈ q13 c) : a ∈ q15 :=
  Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, ha⟩

private lemma q29 (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma q30 {f : q1 × q1 → Fin 2} {i : Fin 2}
    (hb : IsBranching (q15.filter (fun a => f a = i)))
    {u₁ u₂ v : q1} (hne : u₁ ≠ u₂)
    (h1 : (u₁, v) ∈ q15) (h2 : (u₂, v) ∈ q15)
    (hf1 : f (u₁, v) = i) (hf2 : f (u₂, v) = i) : False := by
  have hsub : ({(u₁, v), (u₂, v)} : Finset (q1 × q1)) ⊆
      (q15.filter (fun a => f a = i)).filter (fun a => a.2 = v) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · simp [Finset.mem_filter, h1, hf1]
    · simp [Finset.mem_filter, h2, hf2]
  have hcard : ({(u₁, v), (u₂, v)} : Finset (q1 × q1)).card = 2 := by
    rw [Finset.card_pair]
    intro heq
    exact hne (congrArg Prod.fst heq)
  have hle := hb.1 v
  have hle2 := Finset.card_le_card hsub
  omega

private lemma q31 {f : q1 × q1 → Fin 2}
    (hb0 : IsBranching (q15.filter (fun a => f a = 0)))
    (hb1 : IsBranching (q15.filter (fun a => f a = 1)))
    (c : Fin 6) (j : Fin 2)
    (hxa : f (q3 c, q5 c j) = 0) (hxb : f (q3 c, q6 c j) = 0) :
    f (q7 c j, q3 c) = 1 := by
  have hmem_xa : (q3 c, q5 c j) ∈ q15 := q28 c (by
    fin_cases j <;> simp [q13, q9])
  have hmem_xb : (q3 c, q6 c j) ∈ q15 := q28 c (by
    fin_cases j <;> simp [q13, q9])
  have hmem_ay : (q5 c j, q7 c j) ∈ q15 := q28 c (by
    fin_cases j <;> simp [q13, q9])
  have hmem_by : (q6 c j, q7 c j) ∈ q15 := q28 c (by
    fin_cases j <;> simp [q13, q9])
  have hmem_yx : (q7 c j, q3 c) ∈ q15 := q28 c (by
    fin_cases j <;> simp [q13, q9])
  by_contra hne1
  have hyx0 : f (q7 c j, q3 c) = 0 := by
    rcases q29 (f (q7 c j, q3 c)) with h | h
    · exact h
    · exact False.elim (hne1 h)
  have hab : q5 c j ≠ q6 c j := by
    simp only [q5, q6, ne_eq, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq]; omega
  have h_either : f (q5 c j, q7 c j) = 0 ∨ f (q6 c j, q7 c j) = 0 := by
    rcases q29 (f (q5 c j, q7 c j)) with ha0 | ha1
    · exact Or.inl ha0
    · rcases q29 (f (q6 c j, q7 c j)) with hb0' | hb1'
      · exact Or.inr hb0'
      · exact False.elim (q30 hb1 hab hmem_ay hmem_by ha1 hb1')
  rcases h_either with hay0 | hby0
  · have hcyc : Relation.TransGen (fun u v => (u, v) ∈ q15.filter (fun a => f a = 0))
        (q3 c) (q3 c) :=
      Relation.TransGen.head (Finset.mem_filter.mpr ⟨hmem_xa, hxa⟩)
        (Relation.TransGen.head (Finset.mem_filter.mpr ⟨hmem_ay, hay0⟩)
          (Relation.TransGen.single (Finset.mem_filter.mpr ⟨hmem_yx, hyx0⟩)))
    exact hb0.2 (q3 c) hcyc
  · have hcyc : Relation.TransGen (fun u v => (u, v) ∈ q15.filter (fun a => f a = 0))
        (q3 c) (q3 c) :=
      Relation.TransGen.head (Finset.mem_filter.mpr ⟨hmem_xb, hxb⟩)
        (Relation.TransGen.head (Finset.mem_filter.mpr ⟨hmem_by, hby0⟩)
          (Relation.TransGen.single (Finset.mem_filter.mpr ⟨hmem_yx, hyx0⟩)))
    exact hb0.2 (q3 c) hcyc

private lemma q32 {f : q1 × q1 → Fin 2}
    (hb0 : IsBranching (q15.filter (fun a => f a = 0)))
    (hb1 : IsBranching (q15.filter (fun a => f a = 1)))
    (hout : ∀ v, (q15.filter (fun a => f a = 1 ∧ a.1 = v)).card ≤ 5)
    (c : Fin 6) :
    ∃ i : Fin 5, f (q2, q4 c i) = 1 := by
  by_contra hno
  simp only [not_exists] at hno
  have hroot0 : ∀ i : Fin 5, f (q2, q4 c i) = 0 := fun i => by
    rcases q29 (f (q2, q4 c i)) with h | h
    · exact h
    · exact False.elim (hno i h)
  have hxw1 : ∀ i : Fin 5, f (q3 c, q4 c i) = 1 := fun i => by
    have hmem_r : (q2, q4 c i) ∈ q15 :=
      q28 c (by simp [q13, q11])
    have hmem_x : (q3 c, q4 c i) ∈ q15 :=
      q28 c (by simp [q13, q11])
    have hne_rx : q2 ≠ q3 c := by simp [q2, q3]
    rcases q29 (f (q3 c, q4 c i)) with h | h
    · exact False.elim (q30 hb0 hne_rx hmem_r hmem_x (hroot0 i) h)
    · exact h
  let W_arcs : Finset (q1 × q1) := Finset.univ.image (fun i : Fin 5 => (q3 c, q4 c i))
  have hW_card : W_arcs.card = 5 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      exact q16 (congrArg Prod.snd h)
  have hW_sub : W_arcs ⊆ q15.filter (fun a => f a = 1 ∧ a.1 = q3 c) := by
    intro a ha
    simp only [W_arcs, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨i, rfl⟩
    refine Finset.mem_filter.mpr ⟨q28 c (by simp [q13, q11]),
      hxw1 i, rfl⟩
  have hnonW_zero : ∀ u : q1, (q3 c, u) ∈ q15 → (q3 c, u) ∉ W_arcs → f (q3 c, u) = 0 := by
    intro u hmem hnotW
    rcases q29 (f (q3 c, u)) with h | h
    · exact h
    · have hsub : insert (q3 c, u) W_arcs ⊆ q15.filter (fun a => f a = 1 ∧ a.1 = q3 c) := by
        intro a ha
        simp only [Finset.mem_insert] at ha
        rcases ha with rfl | ha
        · exact Finset.mem_filter.mpr ⟨hmem, h, rfl⟩
        · exact hW_sub ha
      have hcard : (insert (q3 c, u) W_arcs).card = 6 := by
        rw [Finset.card_insert_of_notMem hnotW, hW_card]
      have hle := (Finset.card_le_card hsub).trans (hout (q3 c))
      omega
  have h_not_W_a : ∀ j : Fin 2, (q3 c, q5 c j) ∉ W_arcs := fun j h => by
    simp only [W_arcs, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h
    rcases h with ⟨i, hi⟩
    simp only [q4, q5, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hi
    omega
  have h_not_W_b : ∀ j : Fin 2, (q3 c, q6 c j) ∉ W_arcs := fun j h => by
    simp only [W_arcs, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h
    rcases h with ⟨i, hi⟩
    simp only [q4, q6, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hi
    omega
  have hxa0 : f (q3 c, q5 c 0) = 0 :=
    hnonW_zero (q5 c 0) (q28 c (by simp [q13, q9])) (h_not_W_a 0)
  have hxb0 : f (q3 c, q6 c 0) = 0 :=
    hnonW_zero (q6 c 0) (q28 c (by simp [q13, q9])) (h_not_W_b 0)
  have hxa1 : f (q3 c, q5 c 1) = 0 :=
    hnonW_zero (q5 c 1) (q28 c (by simp [q13, q9])) (h_not_W_a 1)
  have hxb1 : f (q3 c, q6 c 1) = 0 :=
    hnonW_zero (q6 c 1) (q28 c (by simp [q13, q9])) (h_not_W_b 1)
  have hy0 : f (q7 c 0, q3 c) = 1 := q31 hb0 hb1 c 0 hxa0 hxb0
  have hy1 : f (q7 c 1, q3 c) = 1 := q31 hb0 hb1 c 1 hxa1 hxb1
  have hyne : q7 c 0 ≠ q7 c 1 := by simp [q7, Fin.ext_iff]
  exact q30 hb1 hyne
    (q28 c (by simp [q13, q9]))
    (q28 c (by simp [q13, q9]))
    hy0 hy1

end OMA.P

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2201_10791.main) := by
  intro hmain
  have hres := hmain 1 5 (by decide) (by decide) OMA.P.q1
    OMA.P.q15
    OMA.P.q17
    OMA.P.q27
    OMA.P.q19
  rcases hres with ⟨f, hbr, hout⟩
  have hb0 := hbr 0
  have hb1 := hbr 1
  have hout' : ∀ v, (OMA.P.q15.filter
      (fun a => f a = 1 ∧ a.1 = v)).card ≤ 5 := fun v => by
    simpa [Fin.last] using hout v
  have hex : ∀ c : Fin 6, ∃ i : Fin 5,
      f (OMA.P.q2, OMA.P.q4 c i) = 1 :=
    OMA.P.q32 hb0 hb1 hout'
  choose g hg using hex
  let chosen : Finset (OMA.P.q1 × OMA.P.q1) :=
    Finset.univ.image (fun c : Fin 6 =>
      (OMA.P.q2, OMA.P.q4 c (g c)))
  have hcard6 : chosen.card = 6 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro c₁ c₂ h
      simp only [Prod.mk.injEq, OMA.P.q4, Option.some.injEq] at h
      exact h.2.1
  have hsub : chosen ⊆ OMA.P.q15.filter
      (fun a => f a = 1 ∧ a.1 = OMA.P.q2) := by
    intro a ha
    simp only [chosen, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨c, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, hg c, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, by
      simp [OMA.P.q13, OMA.P.q11]⟩
  have hle := (Finset.card_le_card hsub).trans (hout' OMA.P.q2)
  omega
