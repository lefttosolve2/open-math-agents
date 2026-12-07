import OMAStatements.S_mo_12420

-- Reduction mo-12420.R1 of Asymptotic non-distortion of the separable Hilbert space
-- Credit: @xstreck1
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_12420_R1

open OMA.S_mo_12420

/-- For each arity, every subsequence of the chosen block sequence contains
a tuple whose whole span meets the requested distortion bound. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ q : Seminorm ℝ Hilbert, EquivalentNorm q →
    ∃ v : ℕ → Hilbert, SeminormalizedBlocks v ∧
      ∀ (k : ℕ) (g : ℕ ↪o ℕ), ∃ t : Finset ℕ, t.card = k ∧
        ∀ x ∈ Submodule.span ℝ (v '' (↑(t.map g.toEmbedding) : Set ℕ)),
        ∀ y ∈ Submodule.span ℝ (v '' (↑(t.map g.toEmbedding) : Set ℕ)),
          ‖x‖ = 1 → ‖y‖ = 1 → q x / q y ≤ 1 + ε

/-- Diagonal infinite Ramsey selection. When good sets of each cardinality
occur on every subsequence, some subsequence is eventually good at each
fixed cardinality. -/
def H2 : Prop :=
  ∀ P : Finset ℕ → Prop,
    (∀ (k : ℕ) (g : ℕ ↪o ℕ), ∃ t : Finset ℕ, t.card = k ∧ P (t.map g.toEmbedding)) →
    ∃ e : ℕ ↪o ℕ, ∀ k, ∃ N, ∀ t : Finset ℕ, t.card = k →
      (∀ j ∈ t, N ≤ j) → P (t.map e.toEmbedding)

theorem block_subsequence {v : ℕ → Hilbert} (hv : SeminormalizedBlocks v)
    {f : ℕ → ℕ} (hf : StrictMono f) : SeminormalizedBlocks (v ∘ f) := by
  obtain ⟨⟨a,b,ha,hab⟩, c,hc,hv⟩ := hv
  refine ⟨⟨a,b,ha,fun i => hab (f i)⟩, c ∘ f, hc.comp hf, ?_⟩
  intro i j hj
  obtain ⟨hl,hu⟩ := hv (f i) j hj
  exact ⟨hl, lt_of_lt_of_le hu (hc.monotone (hf (Nat.lt_succ_self i)))⟩

theorem schreier_diagonal (P : Finset ℕ → Prop)
    (h : ∀ k, ∃ N, ∀ t : Finset ℕ, t.card = k → (∀ j ∈ t, N ≤ j) → P t) :
    ∃ f : ℕ ↪o ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, s.card ≤ i+1) → P (s.map f.toEmbedding) := by
  classical
  choose N hN using h
  let f (i : ℕ) := i + (Finset.range (i+2)).sup N
  have hf : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    have hle : (Finset.range (i+2)).sup N ≤ (Finset.range (i+1+2)).sup N :=
      Finset.sup_mono (Finset.range_mono (by omega))
    dsimp [f]
    omega
  let e := OrderEmbedding.ofStrictMono f hf
  refine ⟨e, fun s hs => hN s.card _ (Finset.card_map _) ?_⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
  have hlt : s.card < i+2 := by specialize hs i hi; omega
  have hle := Finset.le_sup (f := N) (Finset.mem_range.mpr hlt)
  change N s.card ≤ i + (Finset.range (i+2)).sup N
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_12420.main := by
  intro hgeom hramsey
  have hall (ε : ℝ) (hε : 0 < ε) : AsymptoticallyNondistortable (1 + ε) := by
    intro q hq
    obtain ⟨v,hv,hdense⟩ := hgeom ε hε q hq
    let P (t : Finset ℕ) :=
      ∀ x ∈ Submodule.span ℝ (v '' (t : Set ℕ)),
      ∀ y ∈ Submodule.span ℝ (v '' (t : Set ℕ)),
        ‖x‖ = 1 → ‖y‖ = 1 → q x / q y ≤ 1 + ε
    obtain ⟨e,he⟩ := hramsey P hdense
    obtain ⟨f,hf⟩ := schreier_diagonal (fun t => P (t.map e.toEmbedding)) he
    refine ⟨(v ∘ e) ∘ f, block_subsequence (block_subsequence hv e.strictMono) f.strictMono, ?_⟩
    intro s hadm
    have h := hf s hadm
    dsimp only [P] at h
    have him : v '' (↑((s.map f.toEmbedding).map e.toEmbedding) : Set ℕ) =
        ((v ∘ e) ∘ f) '' (s : Set ℕ) := by
      simp only [Finset.coe_map, Set.image_image]
      rfl
    rw [him] at h
    exact h
  exact ⟨⟨1 + 1, by norm_num, hall 1 zero_lt_one⟩, hall⟩

end OMA.R_mo_12420_R1
