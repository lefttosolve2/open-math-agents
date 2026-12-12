import OMAStatements.S_mo_432388

-- Reduction mo-432388.R1 of Does every ordered-union coideal contain an ordered-union ultrafilter?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_432388_R1

open Filter Set OMA.S_mo_432388

theorem ordered_index_le {b : ℕ → FIN} (hb : ordered b) :
    ∀ i, ∀ k ∈ (b i).val, i ≤ k := by
  intro i
  induction i with
  | zero => exact fun k _ => Nat.zero_le k
  | succ i ih =>
    intro k hk
    obtain ⟨j, hj⟩ := (b i).property
    exact Nat.succ_le_of_lt ((ih j hj).trans_lt (hb i j hj k hk))

theorem positive_tail {H : Set (Set FIN)} (hc : coideal H) (hu : unionBase H)
    {X : Set FIN} (hX : X ∈ H) (n : ℕ) :
    X ∩ {s : FIN | ∀ k ∈ s.val, n ≤ k} ∈ H := by
  classical
  let T : Set FIN := {s | ∀ k ∈ s.val, n ≤ k}
  have heq : X = (X ∩ T) ∪ (X ∩ Tᶜ) := by
    ext s
    simp only [mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  have hd := hc.2.2.2 (X ∩ T) (X ∩ Tᶜ) (heq ▸ hX)
  rcases hd with h | h
  · exact h
  · obtain ⟨b, hb, _, hsub⟩ := hu _ h
    have hsingle : b n ∈ finiteUnions b := ⟨{n}, by simp, by simp⟩
    exact False.elim ((hsub hsingle).2 (ordered_index_le hb n))

-- Find a countably closed family of positive ordered finite-union sets that
-- is dense below one starting condition, using inclusion on tails.
def H1 : Prop :=
  Cardinal.mk ℝ = Cardinal.aleph 1 →
  ∀ (H : Set (Set FIN)), coideal H → unionBase H →
    let P := {X : Set FIN // X ∈ H ∧ ∃ b, ordered b ∧ X = finiteUnions b}
    let below : P → P → Prop := fun p q =>
      ∃ n : ℕ, p.val ∩ {s : FIN | ∀ k ∈ s.val, n ≤ k} ⊆ q.val
    ∃ (p₀ : P) (C : Set P), (∀ p ∈ C, below p p₀) ∧
      (∀ p, below p p₀ → ∃ q ∈ C, below q p) ∧
      ∀ (a : ℕ → C), (∀ i j, i ≤ j → below (a j).val (a i).val) →
        ∃ p : C, ∀ i, below p.val (a i).val

-- The continuum-hypothesis construction of a directed family meeting one
-- dense condition for each subset of FIN in a countably closed preorder.
def H2 : Prop :=
  Cardinal.mk ℝ = Cardinal.aleph 1 →
  ∀ (P : Type) (below : P → P → Prop), Nonempty P →
    (∀ p, below p p) →
    (∀ p q r, below p q → below q r → below p r) →
    (∀ a : ℕ → P, (∀ i j, i ≤ j → below (a j) (a i)) → ∃ p, ∀ i, below p (a i)) →
    ∀ (D : Set FIN → Set P), (∀ X p, ∃ q, below q p ∧ q ∈ D X) →
    ∃ G : Set P, G.Nonempty ∧
      (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, below r p ∧ below r q) ∧
      ∀ X, ∃ p ∈ G, p ∈ D X

theorem main : H1 → H2 → type_of% @OMA.S_mo_432388.main := by
  intro hFusion hFamily hCH H hc hu
  classical
  let tail (n : ℕ) : Set FIN := {s | ∀ k ∈ s.val, n ≤ k}
  let P := {X : Set FIN // X ∈ H ∧ ∃ b, ordered b ∧ X = finiteUnions b}
  let below (p q : P) : Prop := ∃ n, p.val ∩ tail n ⊆ q.val
  have htail {i j : ℕ} (h : i ≤ j) : tail j ⊆ tail i :=
    fun _ hs k hk => h.trans (hs k hk)
  obtain ⟨p₀, C, hcone, hcover, hclose⟩ := hFusion hCH H hc hu
  have hrefl (p : P) : below p p := ⟨0, inter_subset_left⟩
  have htrans (p q r : P) (hpq : below p q) (hqr : below q r) : below p r := by
    obtain ⟨n, hn⟩ := hpq
    obtain ⟨m, hm⟩ := hqr
    exact ⟨max n m, fun s hs => hm
      ⟨hn ⟨hs.1, htail (le_max_left n m) hs.2⟩, htail (le_max_right n m) hs.2⟩⟩
  let D (X : Set FIN) : Set P := {p | p.val ⊆ X ∨ p.val ⊆ Xᶜ}
  have hdense (X : Set FIN) (p : P) : ∃ q, below q p ∧ q ∈ D X := by
    have heq : p.val = (p.val ∩ X) ∪ (p.val ∩ Xᶜ) := by
      ext s
      simp only [mem_union, mem_inter_iff, mem_compl_iff]
      tauto
    have hsplit := hc.2.2.2 (p.val ∩ X) (p.val ∩ Xᶜ) (heq ▸ p.property.1)
    rcases hsplit with h | h
    · obtain ⟨b, hb, hbH, hsub⟩ := hu _ h
      exact ⟨⟨finiteUnions b, hbH, b, hb, rfl⟩,
        ⟨0, fun _ hs => (hsub hs.1).1⟩, Or.inl fun _ hs => (hsub hs).2⟩
    · obtain ⟨b, hb, hbH, hsub⟩ := hu _ h
      exact ⟨⟨finiteUnions b, hbH, b, hb, rfl⟩,
        ⟨0, fun _ hs => (hsub hs.1).1⟩, Or.inr fun _ hs => (hsub hs).2⟩
  let refineBelow (p q : C) : Prop := below p.val q.val
  have hnonempty : Nonempty C := by
    obtain ⟨p, hp, _⟩ := hcover p₀ (hrefl p₀)
    exact ⟨⟨p, hp⟩⟩
  let decision (X : Set FIN) : Set C := {p | ∃ q ∈ D X, below p.val q}
  have hdecision (X : Set FIN) (p : C) : ∃ q, refineBelow q p ∧ q ∈ decision X := by
    obtain ⟨q, hqp, hq⟩ := hdense X p.val
    obtain ⟨r, hr, hrq⟩ := hcover q (htrans q p.val p₀ hqp (hcone p.val p.property))
    exact ⟨⟨r, hr⟩, htrans r q p.val hrq hqp, q, hq, hrq⟩
  obtain ⟨G, hG, hdir, hmeet⟩ :=
    hFamily hCH C refineBelow hnonempty (fun p => hrefl p.val)
      (fun p q r => htrans p.val q.val r.val) hclose decision hdecision
  let F : Filter FIN :=
    { sets := {X | ∃ p ∈ G, ∃ n, p.val.val ∩ tail n ⊆ X}
      univ_sets := by
        obtain ⟨p, hp⟩ := hG
        exact ⟨p, hp, 0, subset_univ _⟩
      sets_of_superset := by
        rintro X Y ⟨p, hp, n, hn⟩ hXY
        exact ⟨p, hp, n, hn.trans hXY⟩
      inter_sets := by
        rintro X Y ⟨p, hp, n, hn⟩ ⟨q, hq, m, hm⟩
        obtain ⟨r, hr, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hdir p hp q hq
        refine ⟨r, hr, max (max n m) (max i j), fun s hs => ⟨hn ⟨?_, ?_⟩, hm ⟨?_, ?_⟩⟩⟩
        · exact hi ⟨hs.1, htail (by omega) hs.2⟩
        · exact htail (by omega) hs.2
        · exact hj ⟨hs.1, htail (by omega) hs.2⟩
        · exact htail (by omega) hs.2 }
  have hmemH (X : Set FIN) (hx : X ∈ F) : X ∈ H := by
    obtain ⟨p, _, n, hsub⟩ := hx
    exact hc.2.2.1 (positive_tail hc hu p.val.property.1 n) hsub
  have hproper : (∅ : Set FIN) ∉ F := fun he => (hc.2.1 _ (hmemH _ he)) Set.finite_empty
  have hmem (X : Set FIN) (p : C) (hp : p ∈ G) (q : P) (hpq : below p.val q)
      (hsub : q.val ⊆ X) : X ∈ F := by
    obtain ⟨n, hn⟩ := hpq
    exact ⟨p, hp, n, hn.trans hsub⟩
  have hdecide (X : Set FIN) : Xᶜ ∉ F ↔ X ∈ F := by
    constructor
    · intro hnot
      obtain ⟨p, hp, q, h | h, hpq⟩ := hmeet X
      · exact hmem X p hp q hpq h
      · exact False.elim (hnot (hmem Xᶜ p hp q hpq h))
    · intro hx hx'
      apply hproper
      simpa using inter_mem hx hx'
  let U := Ultrafilter.ofComplNotMemIff F hdecide
  refine ⟨U, hmemH, ?_⟩
  intro X hx
  change X ∈ F at hx
  obtain ⟨p, hp, q, h | h, hpq⟩ := hmeet X
  · obtain ⟨b, hb, heq⟩ := q.property.2
    refine ⟨b, hb, ?_, heq ▸ h⟩
    change finiteUnions b ∈ F
    exact hmem _ p hp q hpq heq.le
  · exact False.elim ((hdecide X).mpr hx (hmem Xᶜ p hp q hpq h))

end OMA.R_mo_432388_R1
