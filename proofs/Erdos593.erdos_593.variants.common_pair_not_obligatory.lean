import FormalConjectures.ErdosProblems.«593»

section
open Cardinal Set

private abbrev I : Type := (Order.succ ℵ₀).ord.ToType
private abbrev H : Type := Σ a : I, ({b : I // b < a} → ℕ)
private abbrev X : Type := Set H
private def tr (x y z : X) : Set (Sym2 X) := {s(x, y), s(y, z), s(x, z)}

private lemma mti {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (p : Sym2 X) :
    p ∈ tr x y z ↔ ¬ p.IsDiag ∧ ∀ w ∈ p, w ∈ ({x, y, z} : Set X) := by
  induction p using Sym2.ind with
  | _ a b =>
    simp only [tr, mem_insert_iff, mem_singleton_iff, Sym2.eq_iff, Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all [ne_comm]
    · rintro ⟨hab, ha, hb⟩; rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

private lemma tm {x y z : X} {u v : Sym2 X} (hu : u ∈ tr x y z) (hv : v ∈ tr x y z) (huv : u ≠ v) (w : X) :
    w ∈ ({x, y, z} : Set X) ↔ w ∈ u ∨ w ∈ v := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact absurd rfl huv | (simp only [mem_insert_iff, mem_singleton_iff, Sym2.mem_iff]; tauto)

private def HG : UniformHypergraph (Sym2 X) 3 where
  vertexSet := univ
  edgeSet := {E | ∃ x y z : X, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ E = tr x y z}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => subset_univ _
  vertexSet_eq_univ := rfl
  uniform := by
    rintro _ ⟨x, y, z, hxy, hyz, hxz, rfl⟩
    have h12 : (s(x, y) : Sym2 X) ≠ s(y, z) := by simp [hxy, hxz]
    have h13 : (s(x, y) : Sym2 X) ≠ s(x, z) := by simp [hxz, hyz]
    have h23 : (s(y, z) : Sym2 X) ≠ s(x, z) := by simp [hxy.symm, hyz]
    change ({s(x, y), s(y, z), s(x, z)} : Set (Sym2 X)).encard = 3
    rw [encard_insert_of_notMem (by simp [h12, h13]), encard_insert_of_notMem (by simp [h23]), encard_singleton]; norm_num

private lemma nc : ¬ Erdos593.commonPair.Appears HG := by
  rintro ⟨φ, hinj, hsub⟩
  let A₁ : Finset (Fin 4) := {0, 1, 2}; let A₂ : Finset (Fin 4) := {0, 1, 3}
  have m₁ : (A₁ : Set (Fin 4)) ∈ Erdos593.commonPair.edgeSet := by
    change (A₁ : Set (Fin 4)) ∈ (UniformHypergraph.ofFinset _ _).edgeSet; rw [UniformHypergraph.mem_edgeSet_ofFinset]; decide
  have m₂ : (A₂ : Set (Fin 4)) ∈ Erdos593.commonPair.edgeSet := by
    change (A₂ : Set (Fin 4)) ∈ (UniformHypergraph.ofFinset _ _).edgeSet; rw [UniformHypergraph.mem_edgeSet_ofFinset]; decide
  obtain ⟨x₁, y₁, z₁, hxy₁, hyz₁, hxz₁, h₁⟩ := hsub (Hypergraph.image_mem_edgeSet_image m₁)
  obtain ⟨x₂, y₂, z₂, hxy₂, hyz₂, hxz₂, h₂⟩ := hsub (Hypergraph.image_mem_edgeSet_image m₂)
  have hsup : ({x₁, y₁, z₁} : Set X) = {x₂, y₂, z₂} := by
    have h01 : φ 0 ≠ φ 1 := fun h => absurd (hinj h) (by decide)
    have ha0 : φ 0 ∈ tr x₁ y₁ z₁ := h₁ ▸ ⟨0, by decide, rfl⟩
    have ha1 : φ 1 ∈ tr x₁ y₁ z₁ := h₁ ▸ ⟨1, by decide, rfl⟩
    have hb0 : φ 0 ∈ tr x₂ y₂ z₂ := h₂ ▸ ⟨0, by decide, rfl⟩
    have hb1 : φ 1 ∈ tr x₂ y₂ z₂ := h₂ ▸ ⟨1, by decide, rfl⟩
    ext w; rw [tm ha0 ha1 h01, tm hb0 hb1 h01]
  have heq : φ '' (A₁ : Set (Fin 4)) = φ '' (A₂ : Set (Fin 4)) := by
    rw [h₁, h₂]; ext p; rw [mti hxy₁ hyz₁ hxz₁, mti hxy₂ hyz₂ hxz₂, hsup]
  have hw : φ 2 ∈ φ '' (A₁ : Set (Fin 4)) := ⟨2, by decide, rfl⟩
  rw [heq] at hw; rcases hw with ⟨i, hi, hφ⟩; cases hinj hφ; revert hi; change (2 : Fin 4) ∈ A₂ → False; decide

open Classical in
private noncomputable def sn (col : Sym2 X → ℕ) (a : I) (rec : ∀ b : I, b < a → ({d : I // d < b} → ℕ) → X) (s : {b : I // b < a} → ℕ) : X :=
  if h : ∃ x : X, ∀ (b : I) (hb : b < a), x ≠ rec b hb (fun ⟨d, hd⟩ => s ⟨d, hd.trans hb⟩) ∧
      col s(rec b hb (fun ⟨d, hd⟩ => s ⟨d, hd.trans hb⟩), x) = s ⟨b, hb⟩
  then Classical.choose h else ∅

private noncomputable def nd (col : Sym2 X → ℕ) : (a : I) → ({b : I // b < a} → ℕ) → X :=
  WellFounded.fix (wellFounded_lt (α := I)) (sn col)

private lemma mo (col : Sym2 X → ℕ) :
    ∃ x y w : X, x ≠ y ∧ y ≠ w ∧ x ≠ w ∧ col s(x, y) = col s(y, w) ∧ col s(x, y) = col s(x, w) := by
  classical
  let z : X := {p : H | p ∉ nd col p.1 p.2}
  have hz a s : nd col a s ≠ z := fun he =>
    iff_not_self (show (⟨a, s⟩ : H) ∈ z ↔ (⟨a, s⟩ : H) ∉ z by change (⟨a, s⟩ : H) ∉ nd col a s ↔ _; rw [he])
  let sz : I → ℕ := WellFounded.fix (wellFounded_lt (α := I)) fun a rec => col s(nd col a fun b => rec b.1 b.2, z)
  have hsz a : sz a = col s(nd col a fun b => sz b.1, z) := WellFounded.fix_eq (wellFounded_lt (α := I)) _ a
  let y (a : I) : X := nd col a fun b => sz b.1
  have hy {b a : I} (hba : b < a) : y a ≠ y b ∧ col s(y b, y a) = sz b := by
    have hex : ∃ x : X, ∀ (b : I) (hb : b < a), x ≠ y b ∧ col s(y b, x) = sz b := ⟨z, fun b _ => ⟨(hz b _).symm, (hsz b).symm⟩⟩
    have heq : y a = Classical.choose hex := by
      dsimp only [y, nd]; rw [congrFun (WellFounded.fix_eq (wellFounded_lt (α := I)) (sn col) a) _]; dsimp only [sn]; exact dif_pos hex
    simpa [heq] using Classical.choose_spec hex b hba
  have h3 : ∃ a₀ a₁ a₂ : I, a₀ < a₁ ∧ a₁ < a₂ ∧ sz a₀ = sz a₁ := by
    by_contra hno
    let g (a : I) : ℕ × Bool := (sz a, decide (∃ b < a, sz b = sz a))
    have hinj : Function.Injective g := fun a₁ a₂ hg => by
      have hs := congrArg Prod.fst hg; have hd := congrArg Prod.snd hg
      rcases lt_trichotomy a₁ a₂ with h | rfl | h
      · obtain ⟨a₀, ha₀, hs₀⟩ := of_decide_eq_true (hd.trans (decide_eq_true ⟨a₁, h, hs⟩)); exact (hno ⟨a₀, a₁, a₂, ha₀, h, hs₀⟩).elim
      · rfl
      · obtain ⟨a₀, ha₀, hs₀⟩ := of_decide_eq_true (hd.symm.trans (decide_eq_true ⟨a₂, h, hs.symm⟩)); exact (hno ⟨a₀, a₂, a₁, ha₀, h, hs₀⟩).elim
    have hc : #I ≤ ℵ₀ := @mk_le_aleph0 I (Function.Injective.countable hinj); simp [I] at hc
  obtain ⟨a₀, a₁, a₂, h01, h12, hs01⟩ := h3
  obtain ⟨n01, c01⟩ := hy h01; obtain ⟨n12, c12⟩ := hy h12; obtain ⟨n02, c02⟩ := hy (h01.trans h12)
  exact ⟨y a₀, y a₁, y a₂, n01.symm, n12.symm, n02.symm, by rw [c01, c12, hs01], by rw [c01, c02]⟩

theorem OMA.solution : type_of% @Erdos593.erdos_593.variants.common_pair_not_obligatory := fun h => nc (h _ HG (by
  classical
  by_contra! hle
  obtain ⟨C, hC, f, hf⟩ := csInf_mem (s := {κ : Cardinal.{0} | ∃ C : Type, #C = κ ∧ ∃ f : Sym2 X → C, HG.IsProperColoring f})
    ⟨_, Sym2 X, rfl, id, HG.isProperColoring_of_injective (by decide) Function.injective_id⟩
  have : Countable C := mk_le_aleph0_iff.1 (hC.trans_le hle)
  obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat C
  obtain ⟨x, y, z, hxy, hyz, hxz, hc1, hc2⟩ := mo (emb ∘ f)
  obtain ⟨u, hu, v, hv, huv⟩ := hf (tr x y z) ⟨x, y, z, hxy, hyz, hxz, rfl⟩
  have heq p (hp : p ∈ tr x y z) : emb (f p) = emb (f s(x, y)) := by
    rcases hp with rfl | rfl | rfl
    · rfl
    · exact hc1.symm
    · exact hc2.symm
  exact huv (hemb ((heq u hu).trans (heq v hv).symm))))

end
