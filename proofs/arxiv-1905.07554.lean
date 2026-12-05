import OMAStatements.S_arxiv_1905_07554

-- Problem: The Lie algebra of classical mechanics
-- Upstream: formal-conjectures statements/arxiv-1905.07554.lean:0 (declaration OMA.S_arxiv_1905_07554.main)
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ hbracket habelian n xs hlen hall y hy
  -- Key lemma: folding a list of G-0 elements over z ∈ G(xs'.length + j) lands in G j
  suffices hkey : ∀ (xs' : List L) (j : ℕ),
      (∀ x ∈ xs', x ∈ G 0) →
      ∀ z : L, z ∈ G (xs'.length + j) →
      xs'.foldr (fun x w => ⁅x, w⁆) z ∈ G j by
    -- Split xs into head (x) and tail (xs'), apply abelianness to the head
    match xs, hlen with
    | x :: xs', hlen =>
      simp only [List.foldr_cons]
      apply habelian
      · exact hall x (List.mem_cons.mpr (Or.inl rfl))
      · have hxs'_in : ∀ a ∈ xs', a ∈ G 0 :=
          fun a ha => hall a (List.mem_cons.mpr (Or.inr ha))
        have hlen' : xs'.length = n := by simpa using hlen
        have hy' : y ∈ G (xs'.length + 0) := by simp [hlen']; exact hy
        exact hkey xs' 0 hxs'_in y hy'
  -- Prove hkey by induction on xs'
  intro xs'
  induction xs' with
  | nil =>
    intro j _ z hz
    simpa using hz
  | cons x xs'' ih =>
    intro j hx_in z hz
    simp only [List.foldr_cons]
    have hx0 : x ∈ G 0 := hx_in x (List.mem_cons.mpr (Or.inl rfl))
    have hxs''_in : ∀ a ∈ xs'', a ∈ G 0 :=
      fun a ha => hx_in a (List.mem_cons.mpr (Or.inr ha))
    -- z ∈ G((x::xs'').length + j) = G(xs''.length + (j+1))
    have hz' : z ∈ G (xs''.length + (j + 1)) := by
      convert hz using 2; simp [List.length_cons]; omega
    -- IH gives xs''.foldr ... z ∈ G(j+1)
    have ih_result := ih (j + 1) hxs''_in z hz'
    -- bracket condition: ⁅x, ih_result⁆ ∈ G(0 + (j+1) - 1) = G j
    have hbrack := hbracket 0 (j + 1) (Or.inr (Nat.succ_pos j)) x hx0 _ ih_result
    have : j = 0 + (j + 1) - 1 := by omega
    rw [this]; exact hbrack
