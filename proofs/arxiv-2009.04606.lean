import OMAStatements.S_arxiv_2009_04606

-- Problem: On the abstract chromatic number and its computability for finitely axiomatizable theories
-- Upstream: formal-conjectures statements/arxiv-2009.04606.lean:0 (declaration OMA.S_arxiv_2009_04606.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2009_04606
open scoped ENat

lemma turan_colorable (n k : ℕ) (hk : 0 < k) : (SimpleGraph.turanGraph n k).Colorable k :=
  ⟨SimpleGraph.Coloring.mk (fun v => (⟨v.val % k, Nat.mod_lt _ hk⟩ : Fin k))
    (fun {v w} h e => by
      apply h
      simpa [Fin.ext_iff] using e)⟩

lemma embed_turan (a k : ℕ) (H : SimpleGraph (Fin a)) (hc : H.Colorable k) :
    H.IsContained (SimpleGraph.turanGraph (k * a) k) := by
  obtain ⟨c⟩ := hc
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    exact ⟨⟨⟨fun v => v.elim0, fun {v} _ => v.elim0⟩, fun v => v.elim0⟩⟩
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      exact (c ⟨0, ha⟩).elim0
    · exact h
  have bound : ∀ v : Fin a, (c v).val + k * v.val < k * a := by
    intro v
    have h1 := (c v).isLt
    have h2 : v.val + 1 ≤ a := v.isLt
    calc (c v).val + k * v.val < k + k * v.val := by omega
      _ = k * (v.val + 1) := by ring
      _ ≤ k * a := Nat.mul_le_mul_left k h2
  have hmod : ∀ v : Fin a, ((c v).val + k * v.val) % k = (c v).val := by
    intro v; rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (c v).isLt
  have hdiv : ∀ v : Fin a, ((c v).val + k * v.val) / k = v.val := by
    intro v
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (c v).isLt, zero_add]
  let f : Fin a → Fin (k * a) := fun v => ⟨(c v).val + k * v.val, bound v⟩
  have hf : Function.Injective f := by
    intro v w e
    have := congrArg (fun x : Fin (k * a) => x.val / k) e
    simp only [f, hdiv] at this
    exact Fin.ext this
  let g : H →g SimpleGraph.turanGraph (k * a) k :=
    ⟨f, fun {v w} h => by
      show (f v).val % k ≠ (f w).val % k
      simp only [f, hmod]
      intro e
      exact c.valid h (Fin.ext e)⟩
  exact ⟨⟨g, hf⟩⟩


lemma adm_iff (F : Set FiniteGraph) (k : ℕ) (hk : 0 < k) :
    admissible F k ↔ ∀ H ∈ F, (k : ℕ∞) < H.2.chromaticNumber := by
  constructor
  · intro h H hH
    by_contra hle
    rw [not_lt, SimpleGraph.chromaticNumber_le_iff_colorable] at hle
    obtain ⟨G, hT, hG⟩ := h (k * H.1)
    exact hG H hH ((embed_turan H.1 k H.2 hle).trans hT)
  · intro h n
    refine ⟨SimpleGraph.turanGraph n k, ⟨SimpleGraph.Copy.id _⟩, ?_⟩
    intro H hH hc
    obtain ⟨e⟩ := hc
    have hcol : H.2.Colorable k := (turan_colorable n k hk).of_hom e.toHom
    have := hcol.chromaticNumber_le
    exact absurd (h H hH) (not_lt.mpr this)

lemma lt_sInf_iff' (S : Set ℕ∞) (k : ℕ) : (k : ℕ∞) < sInf S ↔ ∀ s ∈ S, (k : ℕ∞) < s := by
  constructor
  · intro h s hs; exact lt_of_lt_of_le h (sInf_le hs)
  · intro h
    rcases S.eq_empty_or_nonempty with he | hne
    · subst he
      simp only [sInf_empty]
      exact ENat.natCast_lt_top k
    · exact h _ (csInf_mem hne)


theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main := by
  intro F
  set m := sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F) with hm
  have key : ∀ k : ℕ, 0 < k → (admissible F k ↔ (k : ℕ∞) < m) := by
    intro k hk
    rw [adm_iff F k hk, hm, lt_sInf_iff']
    simp only [Set.forall_mem_image]
  unfold abstractChromatic
  set S := {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ admissible F k} with hS
  have memS : ∀ k : ℕ, (k : ℕ∞) < m → (k : ℕ∞) ∈ S := by
    intro k hkm
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · left; simp [h0]
    · right; exact ⟨k, h0, rfl, (key k h0).mpr hkm⟩
  by_cases ht : m = ⊤
  · have hsup : sSup S = ⊤ := by
      by_contra hne
      obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp hne
      have h1 := le_sSup (memS (j + 1) (by rw [ht]; exact ENat.natCast_lt_top _))
      rw [← hj] at h1
      have h2 : j + 1 ≤ j := by exact_mod_cast h1
      omega
    rw [hsup, ht]
    simp
  · obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp ht
    have hsup : sSup S = ((j - 1 : ℕ) : ℕ∞) := by
      apply le_antisymm
      · apply sSup_le
        intro r hr
        rcases hr with h0 | ⟨k, hk, rfl, hadm⟩
        · rw [h0]; exact bot_le
        · have h1 := (key k hk).mp hadm
          rw [← hj] at h1
          have h2 : k < j := by exact_mod_cast h1
          have h3 : k ≤ j - 1 := by omega
          exact_mod_cast h3
      · rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          apply le_sSup
          left; simp
        · apply le_sSup
          apply memS
          rw [← hj]
          have : j - 1 < j := by omega
          exact_mod_cast this
    rw [hsup, ← hj]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp
    · rw [max_eq_left (by exact_mod_cast h0 : (1 : ℕ∞) ≤ j)]
      have : j - 1 + 1 = j := by omega
      exact_mod_cast this
