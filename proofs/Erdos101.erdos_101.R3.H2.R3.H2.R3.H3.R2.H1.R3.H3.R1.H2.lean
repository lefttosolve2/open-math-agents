import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1

/-!
# Apex-slice pencil injectivity (`Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H3.R1.H2`)

`def H2` of the parent reduction: let `T` be a finite point set with no five collinear points,
`B ⊆ T` an anchor pool, and `S ⊆ T \ B` a "shared-anchor apex slice" such that every `u ∈ S`
* has its four-point witness set `W u` containing a common anchor `a ∈ B`,
* has a second anchor `b ∈ B`, `b ≠ a`, with `u` on the line `ab`,
* and satisfies the clean-edge disjointness condition on the pencils through `v` and `w`
  (`p ≠ q` in `T \ B` both on the line `⟨v, u⟩` force `Disjoint (W p) (W q)`, likewise for `w`).

Then
* `u ↦ line[ℝ, v, u]` is injective on `S`, and likewise `u ↦ line[ℝ, w, u]`;
* `u ↦ line[ℝ, a, u]` is at most 2-to-1 on `S`, i.e. `S.card ≤ 2 * #(S.image (line[ℝ, a, ·]))`.

Proof. Injectivity at the apex `v`: if `u ≠ u'` in `S` lie on the same pencil line
`L = line[ℝ, v, u] = line[ℝ, v, u']`, then `u` and `u'` are both on `L`, so the disjointness
hypothesis gives `Disjoint (W u) (W u')`, which is impossible because the shared anchor `a`
lies in both `W u` and `W u'`. The same argument at `w`.

At most 2-to-1 at the anchor `a`: suppose three distinct points `u₁, u₂, u₃ ∈ S` span the same
pencil line `L = line[ℝ, a, uᵢ]`. For `u₁` choose the witness anchor `b₁ ∈ B`, `b₁ ≠ a`,
`u₁ ∈ line[ℝ, a, b₁]`. Since `a` and `u₁` (both distinct) lie on `line[ℝ, a, b₁]`, that line
equals `line[ℝ, a, u₁] = L`, hence `b₁ ∈ L`. Thus `a, u₁, u₂, u₃, b₁` are five distinct points
of `T ∩ L` (`b₁ ∈ B` while `uᵢ ∈ T \ B`, and `a ∈ B`), contradicting `NonCollinearFor 5 T`.
The count then follows by partitioning `S` into the fibers of `u ↦ line[ℝ, a, u]`
(`Finset.card_eq_sum_card_image`) and bounding each fiber by `2`.
-/

open EuclideanGeometry Finset
open scoped Classical

private lemma collinear_line_aux (a b : ℝ²) : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
  rw [collinear_iff_rank_le_one, ← AffineSubspace.direction_eq_vectorSpan,
    direction_affineSpan, vectorSpan_pair ℝ]
  simpa using rank_span_le (R := ℝ) ({a -ᵥ b} : Set ℝ²)

/-- Five distinct points of a `NonCollinearFor 5` set cannot all lie on one line. -/
private lemma five_collinear_false {S : Set ℝ²} (h : NonCollinearFor 5 S)
    {p q : ℝ²} {Q : Finset ℝ²} (hQ : (Q : Set ℝ²) ⊆ S) (hcard : Q.card = 5)
    (hline : ∀ x ∈ Q, x ∈ line[ℝ, p, q]) : False := by
  have hcol : Collinear ℝ (Q : Set ℝ²) :=
    Collinear.subset (fun x hx => hline x hx) (collinear_line_aux p q)
  have hncard : (Q : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset]
    exact hcard
  exact h Q hQ Q.finite_toSet hncard hcol

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H2 := by
  classical
  intro T B S W v w a hnc hBT hSU haB hS
  -- Basic consequences of `S ⊆ T \ B` and `a ∈ B`.
  have hmemT : ∀ u ∈ S, u ∈ T := fun u hu => (Finset.mem_sdiff.mp (hSU hu)).1
  have hnotB : ∀ u ∈ S, u ∉ B := fun u hu => (Finset.mem_sdiff.mp (hSU hu)).2
  have hneA : ∀ u ∈ S, a ≠ u := by
    intro u hu h
    exact hnotB u hu (h ▸ haB)
  have hWmem : ∀ u ∈ S, a ∈ W u := fun u hu => (hS u hu).1
  have hwit : ∀ u ∈ S, ∃ b ∈ B, b ≠ a ∧ u ∈ line[ℝ, a, b] := fun u hu => (hS u hu).2.1
  have hdisjV : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' →
      u ∈ line[ℝ, v, u] → u' ∈ line[ℝ, v, u] → Disjoint (W u) (W u') :=
    fun u hu u' hu' hne hp hq => (hS u hu).2.2.1 u (hSU hu) u' (hSU hu') hne hp hq
  have hdisjW : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' →
      u ∈ line[ℝ, w, u] → u' ∈ line[ℝ, w, u] → Disjoint (W u) (W u') :=
    fun u hu u' hu' hne hp hq => (hS u hu).2.2.2 u (hSU hu) u' (hSU hu') hne hp hq
  -- Injectivity of the pencil at `v`.
  have hinjV : ∀ u ∈ S, ∀ u' ∈ S, line[ℝ, v, u] = line[ℝ, v, u'] → u = u' := by
    intro u hu u' hu' heq
    by_contra hne
    have hq : u' ∈ line[ℝ, v, u] := by
      rw [heq]
      exact right_mem_affineSpan_pair ℝ v u'
    have hd := hdisjV u hu u' hu' hne (right_mem_affineSpan_pair ℝ v u) hq
    exact (Finset.disjoint_left.mp hd (hWmem u hu)) (hWmem u' hu')
  -- Injectivity of the pencil at `w`.
  have hinjW : ∀ u ∈ S, ∀ u' ∈ S, line[ℝ, w, u] = line[ℝ, w, u'] → u = u' := by
    intro u hu u' hu' heq
    by_contra hne
    have hq : u' ∈ line[ℝ, w, u] := by
      rw [heq]
      exact right_mem_affineSpan_pair ℝ w u'
    have hd := hdisjW u hu u' hu' hne (right_mem_affineSpan_pair ℝ w u) hq
    exact (Finset.disjoint_left.mp hd (hWmem u hu)) (hWmem u' hu')
  have hcardV : (S.image (fun u => line[ℝ, v, u])).card = S.card :=
    Finset.card_image_of_injOn (fun u hu u' hu' heq => hinjV u hu u' hu' heq)
  have hcardW : (S.image (fun u => line[ℝ, w, u])).card = S.card :=
    Finset.card_image_of_injOn (fun u hu u' hu' heq => hinjW u hu u' hu' heq)
  -- At most 2-to-1 on the anchor pencil at `a`.
  have hfib : ∀ L ∈ S.image (fun u => line[ℝ, a, u]),
      (S.filter (fun u => line[ℝ, a, u] = L)).card ≤ 2 := by
    intro L hL
    by_contra hle
    rw [not_le] at hle
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hle
    obtain ⟨hu₁S, hL1⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨hu₂S, hL2⟩ := Finset.mem_filter.mp hu₂
    obtain ⟨hu₃S, hL3⟩ := Finset.mem_filter.mp hu₃
    obtain ⟨b₁, hb₁B, hb₁ne, hu₁b₁⟩ := hwit u₁ hu₁S
    -- The witness anchor `b₁` lies on the common pencil line through `u₁`.
    have hb₁_on : b₁ ∈ line[ℝ, a, u₁] := by
      have hswap : line[ℝ, a, u₁] = line[ℝ, a, b₁] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a b₁) hu₁b₁
          (hneA u₁ hu₁S)
      rw [hswap]
      exact right_mem_affineSpan_pair ℝ a b₁
    have h21 : line[ℝ, a, u₂] = line[ℝ, a, u₁] := hL2.trans hL1.symm
    have h31 : line[ℝ, a, u₃] = line[ℝ, a, u₁] := hL3.trans hL1.symm
    have hb₁u₁ : b₁ ≠ u₁ := fun h => hnotB u₁ hu₁S (h ▸ hb₁B)
    have hb₁u₂ : b₁ ≠ u₂ := fun h => hnotB u₂ hu₂S (h ▸ hb₁B)
    have hb₁u₃ : b₁ ≠ u₃ := fun h => hnotB u₃ hu₃S (h ▸ hb₁B)
    have hcardQ : ({a, u₁, u₂, u₃, b₁} : Finset ℝ²).card = 5 := by
      have ha : a ∉ ({u₁, u₂, u₃, b₁} : Finset ℝ²) := by
        simp [hneA u₁ hu₁S, hneA u₂ hu₂S, hneA u₃ hu₃S, hb₁ne.symm]
      have h1 : u₁ ∉ ({u₂, u₃, b₁} : Finset ℝ²) := by
        simp [h12, h13, hb₁u₁.symm]
      have h2 : u₂ ∉ ({u₃, b₁} : Finset ℝ²) := by
        simp [h23, hb₁u₂.symm]
      have h3 : u₃ ∉ ({b₁} : Finset ℝ²) := by
        simp [hb₁u₃.symm]
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem h1,
        Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3]
      simp
    have hQsub : (({a, u₁, u₂, u₃, b₁} : Finset ℝ²) : Set ℝ²) ⊆ (T : Set ℝ²) := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with h | h | h | h | h
      · rw [h]
        exact hBT haB
      · rw [h]
        exact hmemT u₁ hu₁S
      · rw [h]
        exact hmemT u₂ hu₂S
      · rw [h]
        exact hmemT u₃ hu₃S
      · rw [h]
        exact hBT hb₁B
    have hlineQ : ∀ x ∈ ({a, u₁, u₂, u₃, b₁} : Finset ℝ²), x ∈ line[ℝ, a, u₁] := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h | h
      · rw [h]
        exact left_mem_affineSpan_pair ℝ a u₁
      · rw [h]
        exact right_mem_affineSpan_pair ℝ a u₁
      · rw [h, ← h21]
        exact right_mem_affineSpan_pair ℝ a u₂
      · rw [h, ← h31]
        exact right_mem_affineSpan_pair ℝ a u₃
      · rw [h]
        exact hb₁_on
    exact five_collinear_false hnc hQsub hcardQ hlineQ
  refine ⟨hcardV, hcardW, ?_⟩
  have hsum := Finset.card_eq_sum_card_image (fun u => line[ℝ, a, u]) S
  calc S.card = ∑ L ∈ S.image (fun u => line[ℝ, a, u]),
        (S.filter (fun u => line[ℝ, a, u] = L)).card := hsum
    _ ≤ ∑ L ∈ S.image (fun u => line[ℝ, a, u]), 2 :=
        Finset.sum_le_sum (fun L hL => hfib L hL)
    _ = 2 * (S.image (fun u => line[ℝ, a, u])).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
