/-
SPDX-License-Identifier: Apache-2.0
Formal statement by lwcfr (upstream commit 6e85d1397c70bacf759245fb0eaa2d8349a1321a).
Proof from @romechenko (PR #256862, commit d3fdfeabd709f81a220cd8d0888aabfc5dd38bcf).
Source: https://github.com/lefttosolve2/open-math-agents/blob/d3fdfeabd709f81a220cd8d0888aabfc5dd38bcf/proofs/mo-207997.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_207997

/-!
A complete third-level Borel ideal obtained from finite unions of tree branches.
Source: https://mathoverflow.net/questions/207997
The branch-ideal construction is the one in Kechris, *Classical Descriptive Set Theory*,
Exercise 23.4, and in the question. Credit for the Lean statement: @lwcfr.
-/

open Set Filter Topology
open OMA.S_mo_207997 (Sigma03 sigma0 codeSet IsIdealOnNat IsSigma03Complete)

namespace CompleteBorelIdeal

abbrev Node := List Bool
abbrev Branch := ℕ → Bool
abbrev Baire := ℕ → ℕ

noncomputable section

private def coord (n k m : ℕ) : ℕ := Nat.pair n (Nat.pair k m)

private def good (b : Branch) : Prop :=
  ∃ n : ℕ, ∀ k : ℕ, ∃ m : ℕ, b (coord n k m) = true

private def bit (s : Node) (i : ℕ) : Bool := s.getD i false

private def follows (s : Node) (b : Branch) : Prop :=
  ∀ i < s.length, bit s i = b i

private def extendsNode (p s : Node) : Prop :=
  p.length ≤ s.length ∧ ∀ i < p.length, bit p i = bit s i

private def stem (b : Branch) (n : ℕ) : Node := List.ofFn fun i : Fin n => b i

@[simp] private theorem stem_length (b : Branch) (n : ℕ) : (stem b n).length = n :=
  List.length_ofFn

private theorem stem_follows (b : Branch) (n : ℕ) : follows (stem b n) b := by
  intro i hi
  rw [bit, List.getD_eq_getElem _ _ hi]
  simp [stem]

private theorem stem_extends_of_follows (b : Branch) (d : ℕ) (s : Node) (hs : d ≤ s.length)
    (h : follows s b) : extendsNode (stem b d) s := by
  refine ⟨by simpa, ?_⟩
  intro i hi
  rw [stem_follows b d i hi, h i (hi.trans_le (by simpa using hs))]

private theorem extends_or_extends {s t : Node} {b : Branch}
    (hs : follows s b) (ht : follows t b) : extendsNode s t ∨ extendsNode t s := by
  rcases le_total s.length t.length with h | h
  · exact Or.inl ⟨h, fun i hi => (hs i hi).trans (ht i (hi.trans_le h)).symm⟩
  · exact Or.inr ⟨h, fun i hi => (ht i hi).trans (hs i (hi.trans_le h)).symm⟩

private theorem finite_separates (w : Finset Branch) :
    ∃ d : ℕ, ∀ b ∈ w, ∀ c ∈ w, (∀ i < d, b i = c i) → b = c := by
  classical
  have h (b c : Branch) : ∃ d : ℕ, (∀ i < d, b i = c i) → b = c := by
    by_cases hbc : b = c
    · exact ⟨0, fun _ => hbc⟩
    · have : ∃ i, b i ≠ c i := by
        by_contra! h
        exact hbc (funext h)
      obtain ⟨i, hi⟩ := this
      exact ⟨i + 1, fun h => (hi (h i (Nat.lt_succ_self i))).elim⟩
  choose d hd using h
  refine ⟨w.sup (fun b => w.sup (d b)), ?_⟩
  intro b hb c hc hagree
  exact hd b c fun i hi =>
    hagree i (hi.trans_le ((Finset.le_sup (f := d b) hc).trans (Finset.le_sup (f := fun z => w.sup (d z)) hb)))

/-- Up to a bounded depth, the selected nodes are covered by finitely many good branches. -/
private def small (t : Set Node) : Prop :=
  ∃ w : Finset Branch, (∀ b ∈ w, good b) ∧
    ∃ d : ℕ, ∀ s ∈ t, d ≤ s.length → ∃ b ∈ w, follows s b

private theorem small_mono {u v : Set Node} (h : u ⊆ v) (hv : small v) : small u := by
  obtain ⟨w, hw, d, hd⟩ := hv
  exact ⟨w, hw, d, fun s hs => hd s (h hs)⟩

private theorem small_union {u v : Set Node} (hu : small u) (hv : small v) : small (u ∪ v) := by
  classical
  obtain ⟨a, ha, d, hd⟩ := hu
  obtain ⟨b, hb, e, he⟩ := hv
  refine ⟨a ∪ b, ?_, max d e, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ha x hx
    · exact hb x hx
  · intro s hs hle
    rcases hs with hs | hs
    · obtain ⟨x, hx, hmatch⟩ := hd s hs ((le_max_left _ _).trans hle)
      exact ⟨x, Finset.mem_union_left _ hx, hmatch⟩
    · obtain ⟨x, hx, hmatch⟩ := he s hs ((le_max_right _ _).trans hle)
      exact ⟨x, Finset.mem_union_right _ hx, hmatch⟩

private theorem finite_small {t : Set Node} (ht : t.Finite) : small t := by
  classical
  refine ⟨∅, by simp, ht.toFinset.sup List.length + 1, ?_⟩
  intro s hs hd
  have h := Finset.le_sup (f := List.length) (ht.mem_toFinset.mpr hs)
  omega

private theorem small_branch_iff (b : Branch) : small {s : Node | follows s b} ↔ good b := by
  classical
  constructor
  · rintro ⟨w, hw, d, hd⟩
    obtain ⟨e, he⟩ := finite_separates (insert b w)
    let s := stem b (max d e)
    have hs : follows s b := stem_follows _ _
    obtain ⟨c, hc, hsc⟩ := hd s hs (by simp [s])
    have hbc : b = c := he b (by simp) c (Finset.mem_insert_of_mem hc) fun i hi => by
      have hi' : i < s.length := by
        simpa [s] using hi.trans_le (le_max_right d e)
      exact (hs i hi').symm.trans (hsc i hi')
    exact hbc ▸ hw c hc
  · intro h
    exact ⟨{b}, by simpa, 0, fun s hs _ => ⟨b, Finset.mem_singleton_self b, hs⟩⟩

private def ideal : Set (Set ℕ) :=
  {a | small (Encodable.encode ⁻¹' a : Set Node)}

private theorem ideal_properties : IsIdealOnNat ideal := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    exact finite_small (ha.preimage Encodable.encode_injective.injOn)
  · intro a b hab hb
    exact small_mono (preimage_mono hab) hb
  · intro a b ha hb
    exact small_union ha hb
  · intro h
    have hbad := (small_branch_iff (fun _ => false)).1 (small_mono (by simp) h)
    obtain ⟨n, h⟩ := hbad
    obtain ⟨m, hm⟩ := h 0
    contradiction

abbrev Label := Node × ℕ
abbrev Descriptor := ℕ × List Label

private def selected (x : Branch) (s : Node) : Prop := x (Encodable.encode s) = true

private def cell (x : Branch) (p s : Node) : Prop := selected x s ∧ extendsNode p s

private def structural (D : Descriptor) (x : Branch) : Prop :=
  (∀ s, D.1 ≤ s.length → (∀ a ∈ D.2, ¬ extendsNode a.1 s) → ¬ selected x s) ∧
  (∀ a ∈ D.2, ∀ s t, extendsNode a.1 s → extendsNode a.1 t →
    ¬ extendsNode s t → ¬ extendsNode t s → ¬ (selected x s ∧ selected x t))

private def nodeTest (a : Label) (l : ℕ) (s : Node) : Prop :=
  extendsNode a.1 s ∧ l ≤ s.length ∧
    ∀ k < l, ∃ m, coord a.2 k m < s.length ∧ bit s (coord a.2 k m) = true

private def test (a : Label) (l : ℕ) (x : Branch) : Prop :=
  ∃ s, nodeTest a l s ∧ selected x s

private def stratum (D : Descriptor) : Set Branch :=
  {x | structural D x ∧ ∀ a ∈ D.2, ∀ l, test a l x}

private def long (x : Branch) (b : Branch) : Prop :=
  ∀ l : ℕ, ∃ s : Node, selected x s ∧ follows s b ∧ l ≤ s.length

private theorem of_stratum {D : Descriptor} {x : Branch} (hx : x ∈ stratum D) :
    small {s | selected x s} := by
  classical
  have localBranch (a : Label) (ha : a ∈ D.2) :
      ∃ b : Branch, good b ∧ ∀ s, cell x a.1 s → follows s b := by
    have htest : ∀ l, ∃ s, nodeTest a l s ∧ selected x s := hx.2 a ha
    choose seq hseq using htest
    let b : Branch := fun i => bit (seq (i + 1)) i
    have hmatch : ∀ s, cell x a.1 s → follows s b := by
      intro s hs i hi
      have hnow := hseq (i + 1)
      have hi' : i < (seq (i + 1)).length := (Nat.lt_succ_self _).trans_le hnow.1.2.1
      change bit s i = bit (seq (i + 1)) i
      by_cases h : extendsNode s (seq (i + 1))
      · exact h.2 i hi
      by_cases h' : extendsNode (seq (i + 1)) s
      · exact (h'.2 i hi').symm
      exact (hx.1.2 a ha s (seq (i + 1)) hs.2 hnow.1.1 h h' ⟨hs.1, hnow.2⟩).elim
    refine ⟨b, ⟨a.2, ?_⟩, hmatch⟩
    intro k
    have hs := hseq (k + 1)
    obtain ⟨m, hm, hbit⟩ := hs.1.2.2 k (Nat.lt_succ_self _)
    exact ⟨m, (hmatch _ ⟨hs.2, hs.1.1⟩ _ hm).symm.trans hbit⟩
  let b (a : {a : Label // a ∈ D.2.toFinset}) := (localBranch a.1
    (List.mem_toFinset.mp a.2)).choose
  let v : Finset Branch := D.2.toFinset.attach.image b
  refine ⟨v, ?_, D.1, ?_⟩
  · intro c hc
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
    exact (localBranch a.1 (List.mem_toFinset.mp a.2)).choose_spec.1
  · intro s hs hd
    have hc : ∃ a ∈ D.2, extendsNode a.1 s := by
      by_contra! h
      exact hx.1.1 s hd h hs
    obtain ⟨a, ha, he⟩ := hc
    let A : {a : Label // a ∈ D.2.toFinset} := ⟨a, List.mem_toFinset.mpr ha⟩
    exact ⟨b A, Finset.mem_image_of_mem b (Finset.mem_attach _ A),
      (localBranch A.1 (List.mem_toFinset.mp A.2)).choose_spec.2 s ⟨hs, he⟩⟩

private theorem to_stratum {x : Branch} (hx : small {s | selected x s}) :
    ∃ D, x ∈ stratum D := by
  classical
  obtain ⟨w, hw, d, hd⟩ := hx
  obtain ⟨e, he⟩ := finite_separates w
  have short (b : Branch) : ∃ j : ℕ, ¬ long x b →
      ∀ s : Node, selected x s → follows s b → s.length < j := by
    by_cases hb : long x b
    · exact ⟨0, fun h => (h hb).elim⟩
    · simp only [long, not_forall, not_exists, not_and, not_le] at hb
      obtain ⟨j, hj⟩ := hb
      exact ⟨j, fun _ s hs hsf => hj s hs hsf⟩
  have index (b : Branch) : ∃ n : ℕ, good b →
      ∀ k, ∃ m, b (coord n k m) = true := by
    by_cases h : good b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose j hj using short
  choose n hn using index
  let cutoff := max d (max e (w.sup j))
  let w' := w.filter (long x)
  let labels := w'.toList.map (fun b => (stem b cutoff, n b))
  have label_source {a : Label} (ha : a ∈ labels) :
      ∃ b ∈ w', a = (stem b cutoff, n b) := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨b, by simpa using hb, rfl⟩
  have hcover (s : Node) (hs : selected x s) (hsd : cutoff ≤ s.length) :
      ∃ b ∈ w', follows s b := by
    obtain ⟨b, hb, hsf⟩ := hd s hs ((le_max_left _ _).trans hsd)
    refine ⟨b, Finset.mem_filter.2 ⟨hb, ?_⟩, hsf⟩
    by_contra h
    have lt := hj b h s hs hsf
    have bound : j b ≤ cutoff :=
      (Finset.le_sup (f := j) hb).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (not_lt_of_ge (bound.trans hsd)) lt
  have hcell (b : Branch) (hb : b ∈ w') (s : Node) (hs : cell x (stem b cutoff) s) :
      follows s b := by
    have hlen : cutoff ≤ s.length := by simpa using hs.2.1
    obtain ⟨c, hc, hsf⟩ := hcover s hs.1 hlen
    have hbc : b = c := he b (Finset.mem_filter.mp hb).1 c (Finset.mem_filter.mp hc).1 (by
      intro i hi
      have hcut : i < cutoff :=
        hi.trans_le ((le_max_left _ _).trans (le_max_right _ _))
      have hstem : i < (stem b cutoff).length := by simpa using hcut
      exact ((stem_follows b cutoff i hstem).symm.trans (hs.2.2 i hstem)).trans
        (hsf i (hcut.trans_le hlen)))
    exact hbc ▸ hsf
  refine ⟨(cutoff, labels), ⟨?_, ?_⟩, ?_⟩
  · intro s hs hnon hsel
    obtain ⟨b, hb, hsf⟩ := hcover s hsel hs
    have hlabel : (stem b cutoff, n b) ∈ labels :=
      List.mem_map.mpr ⟨b, by simpa using hb, rfl⟩
    exact hnon _ hlabel (stem_extends_of_follows b cutoff s hs hsf)
  · intro a ha s t hps hpt hst hts hsel
    obtain ⟨b, hb, rfl⟩ := label_source ha
    exact (extends_or_extends (hcell b hb s ⟨hsel.1, hps⟩)
      (hcell b hb t ⟨hsel.2, hpt⟩)).elim hst hts
  · intro a ha l
    obtain ⟨b, hb, rfl⟩ := label_source ha
    have goodb := hw b (Finset.mem_filter.mp hb).1
    choose m hm using hn b goodb
    let K := Finset.sup (Finset.range l) (fun k => coord (n b) k (m k))
    obtain ⟨s, hs, hsf, hl⟩ := (Finset.mem_filter.mp hb).2 (max cutoff (max l (K + 1)))
    refine ⟨s, ⟨stem_extends_of_follows b cutoff s ((le_max_left _ _).trans hl) hsf,
      (le_max_left _ _).trans ((le_max_right _ _).trans hl), ?_⟩, hs⟩
    intro k hk
    have hh : coord (n b) k (m k) ≤ K :=
      Finset.le_sup (f := fun j => coord (n b) j (m j)) (Finset.mem_range.mpr hk)
    have hj : coord (n b) k (m k) < s.length := (Nat.lt_succ_of_le hh).trans_le
      ((le_max_right _ _).trans ((le_max_right _ _).trans hl))
    exact ⟨m k, hj, (hsf _ hj).trans (hm k)⟩

private theorem selected_clopen (s : Node) : IsClopen {x : Branch | selected x s} :=
  (isClopen_discrete {true}).preimage (continuous_apply (Encodable.encode s))

private theorem structural_closed (D : Descriptor) : IsClosed {x : Branch | structural D x} := by
  let U := {s : Node | D.1 ≤ s.length ∧ ∀ a ∈ D.2, ¬ extendsNode a.1 s}
  let V := {v : Label × Node × Node | v.1 ∈ D.2 ∧ extendsNode v.1.1 v.2.1 ∧
    extendsNode v.1.1 v.2.2 ∧ ¬ extendsNode v.2.1 v.2.2 ∧ ¬ extendsNode v.2.2 v.2.1}
  have H : {x : Branch | structural D x} =
      (⋂ s : U, {x : Branch | selected x s.1}ᶜ) ∩
      (⋂ v : V, ({x : Branch | selected x v.1.2.1} ∩ {x : Branch | selected x v.1.2.2})ᶜ) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · rintro ⟨hc, ho⟩
      exact ⟨fun s => hc s.1 s.2.1 s.2.2,
        fun v => ho v.1.1 v.2.1 v.1.2.1 v.1.2.2 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2⟩
    · rintro ⟨hc, ho⟩
      exact ⟨fun s hs ht => hc ⟨s, hs, ht⟩,
        fun a ha s t hs ht hst hts => ho ⟨(a, s, t), ha, hs, ht, hst, hts⟩⟩
  rw [H]
  exact (isClosed_iInter fun s : U => (selected_clopen s.1).2.isClosed_compl).inter
    (isClosed_iInter fun v : V =>
      ((selected_clopen v.1.2.1).2.inter (selected_clopen v.1.2.2).2).isClosed_compl)

private theorem test_open (a : Label) (l : ℕ) : IsOpen {x : Branch | test a l x} := by
  rw [show {x : Branch | test a l x} =
    ⋃ s : {s : Node // nodeTest a l s}, {x : Branch | selected x s.1} from by
      ext x
      simp only [test, mem_ofPred_eq, mem_iUnion, Subtype.exists]
      exact ⟨fun ⟨s, h, hs⟩ => ⟨s, h, hs⟩, fun ⟨s, h, hs⟩ => ⟨s, h, hs⟩⟩]
  exact isOpen_iUnion fun s => (selected_clopen s.1).2

private theorem stratum_gdelta (D : Descriptor) : IsGδ (stratum D) := by
  let J := {a : Label // a ∈ D.2} × ℕ
  have H : stratum D = {x : Branch | structural D x} ∩
      ⋂ j : J, {x : Branch | test j.1.1 j.2 x} := by
    ext x
    simp only [stratum, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact and_congr_right fun _ =>
      ⟨fun h j => h j.1.1 j.1.2 j.2, fun h a ha l => h (⟨a, ha⟩, l)⟩
  rw [H]
  exact (structural_closed D).isGδ.inter (.iInter_of_isOpen fun j => test_open _ _)

private theorem sigma03_normal {X : Type} [TopologicalSpace X] (S : Set X) :
    S ∈ Sigma03 X ↔ ∃ U : ℕ → ℕ → Set X, (∀ n k, IsOpen (U n k)) ∧ S = ⋃ n, ⋂ k, U n k := by
  classical
  change (∃ B : ℕ → Set X, (∀ n, B n ∈ sigma0 X 1) ∧ S = ⋃ n, (B n)ᶜ) ↔ _
  constructor
  · rintro ⟨B, hB, hS⟩
    have h (n : ℕ) : ∃ U : ℕ → Set X, (∀ k, IsOpen (U k)) ∧ B n = ⋃ k, (U k)ᶜ := hB n
    choose U hU hBU using h
    exact ⟨U, hU, by simp_rw [hS, hBU, compl_iUnion, compl_compl]⟩
  · rintro ⟨U, hU, hS⟩
    exact ⟨fun n => ⋃ k, (U n k)ᶜ, fun n => ⟨U n, hU n, rfl⟩,
      by simp_rw [hS, compl_iUnion, compl_compl]⟩

private theorem ideal_sigma : codeSet ideal ∈ Sigma03 Branch := by
  have h (D : Descriptor) : ∃ U : ℕ → Set Branch,
      (∀ k, IsOpen (U k)) ∧ stratum D = ⋂ k, U k :=
    (stratum_gdelta D).eq_iInter_nat
  choose U hU hEq using h
  obtain ⟨e, he⟩ := exists_surjective_nat Descriptor
  refine (sigma03_normal _).2 ⟨fun n => U (e n), fun n => hU (e n), ?_⟩
  simp_rw [← hEq]
  ext x
  change small {s | selected x s} ↔ x ∈ ⋃ n, stratum (e n)
  rw [mem_iUnion]
  exact ⟨fun hs => by
    obtain ⟨D, hD⟩ := to_stratum hs
    obtain ⟨n, rfl⟩ := he D
    exact ⟨n, hD⟩, fun ⟨_, hs⟩ => of_stratum hs⟩

private def cylinder (x : Baire) (m : ℕ) : Set Baire :=
  {y | ∀ j < m, y j = x j}

private theorem cylinder_open (x : Baire) (m : ℕ) : IsOpen (cylinder x m) := by
  rw [show cylinder x m = ⋂ j : Fin m, (fun y : Baire => y (j : ℕ)) ⁻¹' {x j} from by
    ext y
    simp only [cylinder, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j, hj⟩⟩]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_discrete {x j}).preimage (continuous_apply (j : ℕ))

private theorem cylinder_subset {U : Set Baire} (hU : IsOpen U) (x : Baire) :
    x ∈ U ↔ ∃ m, cylinder x m ⊆ U := by
  classical
  constructor
  · intro hx
    by_contra! hn
    have h (m : ℕ) : ∃ y ∈ cylinder x m, y ∉ U := by
      simpa only [Set.not_subset] using hn m
    choose seq hseq hbad using h
    have hl : Tendsto seq atTop (𝓝 x) := by
      apply tendsto_pi_nhds.2
      intro i
      have heq : (fun m => seq m i) =ᶠ[atTop] fun _ => x i :=
        eventually_atTop.2 ⟨i + 1, fun m hm => hseq m i (Nat.lt_of_succ_le hm)⟩
      exact tendsto_const_nhds.congr' heq.symm
    obtain ⟨m, hm⟩ := (hl.eventually (hU.mem_nhds hx)).exists
    exact hbad m hm
  · rintro ⟨m, hm⟩
    exact hm (fun _ _ => rfl)

private theorem finiteCheck_continuous (U : Set Baire) (m : ℕ) :
    Continuous (fun x : Baire => by classical exact decide (cylinder x m ⊆ U)) := by
  classical
  apply continuous_iff_continuousAt.2
  intro x
  have hm : cylinder x m ∈ 𝓝 x := (cylinder_open x m).mem_nhds (fun _ _ => rfl)
  have heq : (fun y : Baire => decide (cylinder y m ⊆ U)) =ᶠ[𝓝 x]
      fun _ => decide (cylinder x m ⊆ U) := by
    filter_upwards [hm] with y hy
    have H : cylinder y m = cylinder x m := by
      ext z
      exact ⟨fun hz i hi => (hz i hi).trans (hy i hi),
        fun hz i hi => (hz i hi).trans (hy i hi).symm⟩
    simp [H]
  exact tendsto_const_nhds.congr' heq.symm

private def universal (U : ℕ → ℕ → Set Baire) (x : Baire) (j : ℕ) : Bool := by
  classical
  let p := j.unpair
  let q := p.2.unpair
  exact decide (cylinder x q.2 ⊆ U p.1 q.1)

private theorem universal_continuous (U : ℕ → ℕ → Set Baire) : Continuous (universal U) :=
  continuous_pi_iff.2 fun j =>
    finiteCheck_continuous (U j.unpair.1 j.unpair.2.unpair.1) j.unpair.2.unpair.2

private theorem universal_iff (U : ℕ → ℕ → Set Baire) (hU : ∀ n k, IsOpen (U n k))
    (x : Baire) : good (universal U x) ↔ x ∈ ⋃ n, ⋂ k, U n k := by
  classical
  simp only [good, mem_iUnion, mem_iInter]
  refine exists_congr fun n => forall_congr' fun k => ?_
  rw [cylinder_subset (hU n k) x]
  apply exists_congr
  intro m
  unfold universal
  rw [decide_eq_true_eq]
  simp only [coord, Nat.unpair_pair]

private theorem follows_clopen (s : Node) : IsClopen {b : Branch | follows s b} := by
  rw [show {b : Branch | follows s b} =
    ⋂ i : Fin s.length, (fun b : Branch => b (i : ℕ)) ⁻¹' {bit s i} from by
      ext x
      simp only [follows, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
      exact ⟨fun h i => (h i i.isLt).symm, fun h i hi => (h ⟨i, hi⟩).symm⟩]
  exact isClopen_iInter_of_finite fun i => (isClopen_discrete {bit s i}).preimage (continuous_apply (i : ℕ))

private def branchCode (b : Branch) (i : ℕ) : Bool := by
  classical
  exact if h : ∃ s : Node, Encodable.encode s = i then
    {c : Branch | follows h.choose c}.boolIndicator b else false

private theorem branchCode_continuous : Continuous branchCode := by
  classical
  apply continuous_pi_iff.2
  intro i
  by_cases h : ∃ s : Node, Encodable.encode s = i
  · simpa only [branchCode, dif_pos h] using
      (continuous_boolIndicator_iff_isClopen _).2 (follows_clopen h.choose)
  · simpa only [branchCode, dif_neg h] using (continuous_const :
      Continuous (fun _ : Branch => false))

private theorem branchCode_eq (b : Branch) (s : Node) :
    selected (branchCode b) s ↔ follows s b := by
  have h : ∃ t : Node, Encodable.encode t = Encodable.encode s := ⟨s, rfl⟩
  have hs : h.choose = s := Encodable.encode_injective h.choose_spec
  simp only [selected, branchCode, dif_pos h, hs, ← mem_iff_boolIndicator, mem_ofPred_eq]

private theorem branchCode_iff (b : Branch) : branchCode b ∈ codeSet ideal ↔ good b := by
  change small {s | selected (branchCode b) s} ↔ good b
  simp only [branchCode_eq]
  exact small_branch_iff b

theorem result : type_of% @OMA.S_mo_207997.main := by
  refine ⟨ideal, ideal_properties, ideal_sigma, ?_⟩
  intro B hB
  obtain ⟨U, hU, rfl⟩ := (sigma03_normal B).1 hB
  refine ⟨branchCode ∘ universal U, branchCode_continuous.comp (universal_continuous U), ?_⟩
  ext x
  exact (universal_iff U hU x).symm.trans (branchCode_iff (universal U x)).symm

end
end CompleteBorelIdeal

theorem OMA.solution : type_of% @OMA.S_mo_207997.main := CompleteBorelIdeal.result
