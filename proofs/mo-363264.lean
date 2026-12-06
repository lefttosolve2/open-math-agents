import OMAStatements.S_mo_363264

open OMA.S_mo_363264

namespace MO363264Proof

private def seqPoset : ℕ → PartOrd.{0}
  | 0 => PartOrd.of (ℕ → Bool)
  | 1 => PartOrd.of PUnit.{1}
  | 2 => PartOrd.of (OrderDual ℕ)
  | _ + 3 => PartOrd.of PUnit.{1}

private lemma distributive_punit (κ : Cardinal.{0}) :
    distributive PUnit.{1} κ := by
  intro I _ D hD p
  refine ⟨p, le_rfl, ?_⟩
  rw [Set.mem_iInter]
  intro i
  obtain ⟨q, _, hq⟩ := (hD i).1 p
  have hqp : q = p := Subsingleton.elim q p
  rwa [← hqp]

private lemma eq_of_mk_le_one {I : Type 0} (hle : Cardinal.mk I ≤ 1) (a b : I) : a = b := by
  by_contra hne
  let f : Bool → I := fun c => if c then a else b
  have hinj : Function.Injective f := by
    intro c₁ c₂ h
    cases c₁ <;> cases c₂ <;> simp [f] at h ⊢
    · exact False.elim (hne h.symm)
    · exact False.elim (hne h)
  have h2 : Cardinal.mk Bool ≤ Cardinal.mk I := Cardinal.mk_le_of_injective hinj
  have hlt : (1 : Cardinal.{0}) < (2 : Cardinal.{0}) := by norm_num
  have hbool : Cardinal.mk Bool = (2 : Cardinal.{0}) := by simp
  rw [hbool] at h2
  exact not_lt_of_ge (le_trans h2 hle) hlt

private lemma distributive_of_le_succ_one {P : Type 0} [PartialOrder P] :
    distributive P (Order.succ (1 : Cardinal.{0})) := by
  intro I hI D hD p
  have hle : Cardinal.mk I ≤ 1 := Order.lt_succ_iff.mp hI
  by_cases hne : Nonempty I
  · obtain ⟨i₀⟩ := hne
    obtain ⟨q, hqp, hq⟩ := (hD i₀).1 p
    refine ⟨q, hqp, ?_⟩
    rw [Set.mem_iInter]
    intro i
    have hi : i = i₀ := eq_of_mk_le_one hle i i₀
    rwa [hi]
  · refine ⟨p, le_rfl, ?_⟩
    rw [Set.mem_iInter]
    intro i
    exact False.elim (hne ⟨i⟩)

private lemma seq_distributive (n : ℕ) :
    distributive (seqPoset (n + 1)) (Order.succ (Cardinal.mk (seqPoset n))) := by
  match n with
  | 0 => exact distributive_punit _
  | 1 =>
    have hcard : Cardinal.mk (seqPoset 1) = 1 := by
      change Cardinal.mk PUnit.{1} = 1
      simp
    rw [hcard]
    exact distributive_of_le_succ_one
  | n + 2 => exact distributive_punit _

private def toNat (x : seqPoset 2) : ℕ :=
  OrderDual.ofDual (show OrderDual ℕ from x)

private def ofNat (m : ℕ) : seqPoset 2 :=
  show OrderDual ℕ from OrderDual.toDual m

private lemma seq2_le_iff (x y : seqPoset 2) : x ≤ y ↔ toNat y ≤ toNat x := Iff.rfl

private lemma not_distributive_prod :
    ¬ distributive ((n : ℕ) → seqPoset (n + 1)) (Cardinal.mk (seqPoset 0)) := by
  intro hdist
  have hcard : Cardinal.mk ℕ < Cardinal.mk (seqPoset 0) := by
    change Cardinal.mk ℕ < Cardinal.mk (ℕ → Bool)
    have h1 : Cardinal.mk ℕ < (2 : Cardinal.{0}) ^ Cardinal.mk ℕ := Cardinal.cantor (Cardinal.mk ℕ)
    have h2 : Cardinal.mk (ℕ → Bool) = (2 : Cardinal.{0}) ^ Cardinal.mk ℕ := by simp
    rwa [h2]
  let D : ℕ → Set ((n : ℕ) → seqPoset (n + 1)) :=
    fun k => {f | k ≤ toNat (f 1)}
  have hD : ∀ k : ℕ, forcingDense (D k) ∧ IsLowerSet (D k) := by
    intro k
    constructor
    · intro f
      let g : (n : ℕ) → seqPoset (n + 1) := fun n =>
        match n with
        | 0 => f 0
        | 1 => ofNat (max (toNat (f 1)) k)
        | m + 2 => f (m + 2)
      refine ⟨g, ?_, ?_⟩
      · intro n
        match n with
        | 0 => exact le_rfl
        | 1 =>
          rw [seq2_le_iff]
          exact le_max_left (toNat (f 1)) k
        | m + 2 => exact le_rfl
      · change k ≤ max (toNat (f 1)) k
        exact le_max_right (toNat (f 1)) k
    · intro f g hgf hf
      have h1 : g 1 ≤ f 1 := hgf 1
      rw [seq2_le_iff] at h1
      exact le_trans hf h1
  have hdense := hdist ℕ hcard D hD
  let p₀ : (n : ℕ) → seqPoset (n + 1) := fun n =>
    match n with
    | 0 => PUnit.unit
    | 1 => ofNat 0
    | _ + 2 => PUnit.unit
  obtain ⟨q, _, hq⟩ := hdense p₀
  rw [Set.mem_iInter] at hq
  have hbad : toNat (q 1) + 1 ≤ toNat (q 1) := hq (toNat (q 1) + 1)
  omega

end MO363264Proof

theorem OMA.solution : type_of% @OMA.S_mo_363264.main := by
  intro hall
  exact MO363264Proof.not_distributive_prod
    (hall MO363264Proof.seqPoset MO363264Proof.seq_distributive)
