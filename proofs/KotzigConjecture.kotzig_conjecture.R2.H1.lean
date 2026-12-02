import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R2

-- Step KotzigConjecture.kotzig_conjecture.R2.H1: hypothesis H1 of reduction
-- KotzigConjecture.kotzig_conjecture.R2
-- Proof: label along the edge order. Invariant: after j edges the labels of the covered
-- vertices are distinct in [0, j], every difference 1..j occurs on an edge, and the last edge
-- carries the labels 0 and j. Complementing (l ↦ j - l) keeps the invariant, so the shared
-- vertex of the next edge can be assumed to have label 0; the new endpoint gets j + 1.
-- A counting argument (the tree has k + 1 vertices) shows the new endpoint is always fresh.

namespace OMAKotzigH1

variable {U : Type} {k : ℕ}

lemma sym2_exists (z : Sym2 U) : ∃ a b, z = s(a, b) := by
  refine Sym2.ind (fun a b => ?_) z
  exact ⟨a, b, rfl⟩

/-- Vertices covered by the first `j` edges. -/
def Vs (E : Fin k → Sym2 U) (j : ℕ) : Set U := {x | ∃ i : Fin k, i.val < j ∧ x ∈ E i}

def Inv (E : Fin k → Sym2 U) (j : ℕ) (l : U → ℕ) : Prop :=
  (∀ x ∈ Vs E j, l x ≤ j) ∧ (∀ x ∈ Vs E j, ∀ y ∈ Vs E j, l x = l y → x = y) ∧
  (∀ r, 0 < r → r ≤ j → ∃ i : Fin k, i.val < j ∧ ∃ u v, E i = s(u, v) ∧ l u + r = l v) ∧
  (∃ i : Fin k, i.val + 1 = j ∧ ∃ a b, E i = s(a, b) ∧ l a = 0 ∧ l b = j)

lemma vs_succ_sub (E : Fin k → Sym2 U) (j : ℕ) (hj : j < k) (w u : U)
    (hE : E ⟨j, hj⟩ = s(u, w)) (hu : u ∈ Vs E j) :
    Vs E (j + 1) ⊆ insert w (Vs E j) := by
  rintro x ⟨i, hi, hx⟩
  rw [Set.mem_insert_iff]
  by_cases hij : i.val < j
  · exact Or.inr ⟨i, hij, hx⟩
  · have : i = ⟨j, hj⟩ := Fin.ext (by simp only; omega)
    subst this
    rw [hE] at hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact Or.inr hu
    · exact Or.inl rfl

lemma step_data (E : Fin k → Sym2 U)
    (hcons : ∀ i j : Fin k, j.val = i.val + 1 → ∃ u, u ∈ E i ∧ u ∈ E j)
    (j : ℕ) (h1 : 1 ≤ j) (hj : j < k) :
    ∃ u w, E ⟨j, hj⟩ = s(u, w) ∧ u ∈ E ⟨j - 1, by omega⟩ := by
  obtain ⟨u, hu1, hu2⟩ := hcons ⟨j - 1, by omega⟩ ⟨j, hj⟩ (by simp only; omega)
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hu2
  exact ⟨u, w, hw, hu1⟩

lemma card_succ_le [Finite U] (E : Fin k → Sym2 U)
    (hcons : ∀ i j : Fin k, j.val = i.val + 1 → ∃ u, u ∈ E i ∧ u ∈ E j)
    (j : ℕ) (h1 : 1 ≤ j) (hj : j < k) :
    (Vs E (j + 1)).ncard ≤ (Vs E j).ncard + 1 := by
  obtain ⟨u, w, hE, hu⟩ := step_data E hcons j h1 hj
  have huV : u ∈ Vs E j := ⟨⟨j - 1, by omega⟩, by show j - 1 < j; omega, hu⟩
  calc (Vs E (j + 1)).ncard ≤ (insert w (Vs E j)).ncard :=
        Set.ncard_le_ncard (vs_succ_sub E j hj w u hE huV)
    _ ≤ (Vs E j).ncard + 1 := Set.ncard_insert_le _ _

lemma card_one_le [Finite U] (E : Fin k → Sym2 U) (hk : 0 < k) : (Vs E 1).ncard ≤ 2 := by
  obtain ⟨a, b, hab⟩ := sym2_exists (E ⟨0, hk⟩)
  have hsub : Vs E 1 ⊆ insert a {b} := by
    rintro x ⟨i, hi, hx⟩
    have : i = ⟨0, hk⟩ := Fin.ext (by simp only; omega)
    subst this
    rw [hab] at hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  calc (Vs E 1).ncard ≤ (insert a {b} : Set U).ncard := Set.ncard_le_ncard hsub
    _ ≤ ({b} : Set U).ncard + 1 := Set.ncard_insert_le _ _
    _ = 2 := by rw [Set.ncard_singleton]

lemma card_le [Finite U] (E : Fin k → Sym2 U)
    (hcons : ∀ i j : Fin k, j.val = i.val + 1 → ∃ u, u ∈ E i ∧ u ∈ E j) (hk : 0 < k) :
    ∀ m, 1 ≤ m → m ≤ k → (Vs E m).ncard ≤ m + 1 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; exact card_one_le E hk
  | succ n hn ih =>
    intro hnk
    have := ih (by omega)
    have := card_succ_le E hcons n hn (by omega)
    omega

lemma card_gap [Finite U] (E : Fin k → Sym2 U)
    (hcons : ∀ i j : Fin k, j.val = i.val + 1 → ∃ u, u ∈ E i ∧ u ∈ E j)
    (j : ℕ) (h1 : 1 ≤ j) :
    ∀ m, j ≤ m → m ≤ k → (Vs E m).ncard ≤ (Vs E j).ncard + (m - j) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simp
  | succ n hn ih =>
    intro hnk
    have := ih (by omega)
    have := card_succ_le E hcons n (by omega) (by omega)
    omega

lemma fresh [Finite U] (E : Fin k → Sym2 U)
    (hcons : ∀ i j : Fin k, j.val = i.val + 1 → ∃ u, u ∈ E i ∧ u ∈ E j)
    (hcard : (Vs E k).ncard = k + 1) (j : ℕ) (h1 : 1 ≤ j) (hj : j < k) :
    ∃ u w, E ⟨j, hj⟩ = s(u, w) ∧ u ∈ E ⟨j - 1, by omega⟩ ∧ w ∉ Vs E j := by
  obtain ⟨u, w, hE, hu⟩ := step_data E hcons j h1 hj
  refine ⟨u, w, hE, hu, fun hw => ?_⟩
  have huV : u ∈ Vs E j := ⟨⟨j - 1, by omega⟩, by show j - 1 < j; omega, hu⟩
  have hsub := vs_succ_sub E j hj w u hE huV
  rw [Set.insert_eq_of_mem hw] at hsub
  have c1 : (Vs E (j + 1)).ncard ≤ (Vs E j).ncard := Set.ncard_le_ncard hsub
  have c2 := card_le E hcons (by omega) j h1 hj.le
  have c3 := card_gap E hcons (j + 1) (by omega) k hj le_rfl
  omega

lemma inv_compl (E : Fin k → Sym2 U) (j : ℕ) (l : U → ℕ) (hl : Inv E j l) :
    Inv E j (fun x => j - l x) := by
  obtain ⟨hb, hi, hd, ⟨i, hij, a, b, hab, ha, hbj⟩⟩ := hl
  refine ⟨fun x _ => Nat.sub_le j _, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    apply hi x hx y hy
    have := hb x hx
    have := hb y hy
    simp only at hxy
    omega
  · intro r hr hrj
    obtain ⟨i, hi', u, v, huv, hl⟩ := hd r hr hrj
    refine ⟨i, hi', v, u, by rw [huv, Sym2.eq_swap], ?_⟩
    have hu := hb u ⟨i, hi', by rw [huv]; exact Sym2.mem_mk_left u v⟩
    have hv := hb v ⟨i, hi', by rw [huv]; exact Sym2.mem_mk_right u v⟩
    simp only
    omega
  · refine ⟨i, hij, b, a, by rw [hab, Sym2.eq_swap], ?_, ?_⟩
    · simp only; omega
    · simp only; omega

lemma inv_step [Finite U] (E : Fin k → Sym2 U)
    (hcons : ∀ i j : Fin k, j.val = i.val + 1 → ∃ u, u ∈ E i ∧ u ∈ E j)
    (hcard : (Vs E k).ncard = k + 1) (j : ℕ) (h1 : 1 ≤ j) (hj : j < k) (l : U → ℕ)
    (hl : Inv E j l) : ∃ l', Inv E (j + 1) l' := by
  classical
  obtain ⟨u, w, hE, hu, hw⟩ := fresh E hcons hcard j h1 hj
  have huV : u ∈ Vs E j := ⟨⟨j - 1, by omega⟩, by show j - 1 < j; omega, hu⟩
  obtain ⟨μ, hμ, hμu⟩ : ∃ μ : U → ℕ, Inv E j μ ∧ μ u = 0 := by
    obtain ⟨i, hij, a, b, hab, ha, hbj⟩ := hl.2.2.2
    have hi : i = ⟨j - 1, by omega⟩ := Fin.ext (by simp only; omega)
    have hu' : u ∈ s(a, b) := by rw [← hab, hi]; exact hu
    rcases Sym2.mem_iff.1 hu' with h | h
    · exact ⟨l, hl, h ▸ ha⟩
    · refine ⟨fun x => j - l x, inv_compl E j l hl, ?_⟩
      simp only
      rw [h, hbj]
      simp
  have hsub := vs_succ_sub E j hj w u hE huV
  have hne : ∀ x ∈ Vs E j, x ≠ w := fun x hx h => hw (h ▸ hx)
  obtain ⟨hb, hi, hd, -⟩ := hμ
  refine ⟨fun x => if x = w then j + 1 else μ x, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Set.mem_insert_iff.1 (hsub hx) with h | hx'
    · simp [h]
    · have := hb x hx'
      simp only [if_neg (hne x hx')]
      omega
  · intro x hx y hy hxy
    rcases Set.mem_insert_iff.1 (hsub hx) with h | hx' <;>
      rcases Set.mem_insert_iff.1 (hsub hy) with h' | hy'
    · rw [h, h']
    · have := hb y hy'
      simp only [if_pos h, if_neg (hne y hy')] at hxy
      omega
    · have := hb x hx'
      simp only [if_pos h', if_neg (hne x hx')] at hxy
      omega
    · simp only [if_neg (hne x hx'), if_neg (hne y hy')] at hxy
      exact hi x hx' y hy' hxy
  · intro r hr hrj
    by_cases hrj' : r ≤ j
    · obtain ⟨i, hi', u', v', huv, hl'⟩ := hd r hr hrj'
      refine ⟨i, by omega, u', v', huv, ?_⟩
      have hu' : u' ∈ Vs E j := ⟨i, hi', by rw [huv]; exact Sym2.mem_mk_left _ _⟩
      have hv' : v' ∈ Vs E j := ⟨i, hi', by rw [huv]; exact Sym2.mem_mk_right _ _⟩
      simp only [if_neg (hne u' hu'), if_neg (hne v' hv')]
      exact hl'
    · have hr' : r = j + 1 := by omega
      subst hr'
      refine ⟨⟨j, hj⟩, by simp, u, w, hE, ?_⟩
      simp [if_neg (hne u huV), hμu]
  · refine ⟨⟨j, hj⟩, rfl, u, w, hE, ?_, ?_⟩
    · simp only [if_neg (hne u huV)]
      exact hμu
    · simp

lemma inv_base (E : Fin k → Sym2 U) (hk : 0 < k) (hnd : ¬ (E ⟨0, hk⟩).IsDiag) :
    ∃ l, Inv E 1 l := by
  classical
  obtain ⟨a, b, hab⟩ := sym2_exists (E ⟨0, hk⟩)
  have hne : a ≠ b := by
    intro h
    apply hnd
    rw [hab, h]
    exact Sym2.mk_isDiag_iff.2 rfl
  have hV : ∀ x ∈ Vs E 1, x = a ∨ x = b := by
    rintro x ⟨i, hi, hx⟩
    have : i = ⟨0, hk⟩ := Fin.ext (by simp only; omega)
    subst this
    rw [hab] at hx
    exact Sym2.mem_iff.1 hx
  refine ⟨fun x => if x = b then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro x _
    dsimp only
    split_ifs <;> omega
  · intro x hx y hy hxy
    rcases hV x hx with h | h <;> rcases hV y hy with h' | h'
    · rw [h, h']
    · subst h h'
      simp [hne] at hxy
    · subst h h'
      simp [hne] at hxy
    · rw [h, h']
  · intro r hr hr1
    have : r = 1 := by omega
    subst this
    refine ⟨⟨0, hk⟩, by simp, a, b, hab, ?_⟩
    simp [hne]
  · exact ⟨⟨0, hk⟩, by simp, a, b, hab, by simp [hne], by simp⟩

lemma inv_all [Finite U] (E : Fin k → Sym2 U)
    (hcons : ∀ i j : Fin k, j.val = i.val + 1 → ∃ u, u ∈ E i ∧ u ∈ E j)
    (hk : 0 < k) (hnd : ¬ (E ⟨0, hk⟩).IsDiag) (hcard : (Vs E k).ncard = k + 1) :
    ∀ j, 1 ≤ j → j ≤ k → ∃ l, Inv E j l := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; exact inv_base E hk hnd
  | succ n hn ih =>
    intro hnk
    obtain ⟨l, hl⟩ := ih (by omega)
    exact inv_step E hcons hcard n hn (by omega) l hl

end OMAKotzigH1

open OMAKotzigH1

theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R2.H1 := by
  intro U _ C hT k _ hex
  obtain ⟨edge, hcons⟩ := hex
  classical
  let _ : Fintype U := Fintype.ofFinite U
  have hcardE : Fintype.card C.edgeSet = k := by
    rw [← Fintype.card_fin k]
    exact Fintype.card_congr edge.symm
  have hU : Fintype.card U = k + 1 := by
    rw [← hT.card_edgeFinset, SimpleGraph.edgeFinset_card, hcardE]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨⟨fun _ => 0, fun x y _ => ?_⟩, fun r hr hr0 => absurd hr0 (by omega)⟩
    exact Fintype.card_le_one_iff.1 (by omega) x y
  · let E : Fin k → Sym2 U := fun i => (edge i).val
    have hEmem : ∀ i, E i ∈ C.edgeSet := fun i => (edge i).property
    have hnd : ∀ i, ¬ (E i).IsDiag := fun i => C.not_isDiag_of_mem_edgeSet (hEmem i)
    have hcons' : ∀ i j : Fin k, j.val = i.val + 1 → ∃ u, u ∈ E i ∧ u ∈ E j := hcons
    have hall : ∀ v, v ∈ Vs E k := by
      intro v
      obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
      obtain ⟨p⟩ := hT.connected.preconnected v w
      cases p with
      | nil => exact absurd rfl hw
      | cons h _ =>
        obtain ⟨i, hi⟩ := edge.surjective ⟨s(v, _), (SimpleGraph.mem_edgeSet C).2 h⟩
        refine ⟨i, i.isLt, ?_⟩
        show v ∈ (edge i).val
        rw [hi]
        exact Sym2.mem_mk_left _ _
    have hVk : Vs E k = Set.univ := Set.eq_univ_of_forall hall
    have hcard : (Vs E k).ncard = k + 1 := by
      rw [hVk, Set.ncard_univ, Nat.card_eq_fintype_card, hU]
    obtain ⟨l, hb, hi, hd, -⟩ := inv_all E hcons' hk0 (hnd ⟨0, hk0⟩) hcard k hk0 le_rfl
    refine ⟨⟨fun x => ⟨l x, Nat.lt_succ_of_le (hb x (hall x))⟩, fun x y hxy =>
      hi x (hall x) y (hall y) (by simpa using congrArg Fin.val hxy)⟩, ?_⟩
    intro r hr hrk
    obtain ⟨i, -, u, v, huv, hl⟩ := hd r hr hrk
    refine ⟨u, v, ?_, hl⟩
    have := hEmem i
    rw [huv] at this
    exact this
