import OMAStatements.S_mo_237441
import Mathlib

/-!
# Counting the two kinds of ordered uniform-matroid symbols

For each fixed union of size d+2, classify a four-tuple by the exact set
of local circuits it uses. Sorting those circuits gives a surjective tuple
of ranks on at most four letters. The square-bracket multiplicities are
2, 12, and 24 on two, three, and four letters. The round-bracket
multiplicities are 2 and 3 on three and four letters.
-/

namespace CrossRatioCount
open Finset OMA.S_mo_237441

private def Valid {α : Type*} [LT α] (round : Bool) (f : Fin 4 → α) : Prop :=
  if round then f 0 < f 1 ∧ f 2 < f 3 ∧ f 0 < f 2
  else f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3

private instance {α : Type*} [LinearOrder α] (b : Bool) (f : Fin 4 → α) :
    Decidable (Valid b f) := by unfold Valid; infer_instance

private abbrev Pattern (b : Bool) (k : ℕ) :=
  {f : Fin 4 → Fin k // Function.Surjective f ∧ Valid b f}

private def ranked (b : Bool) (k : ℕ) : Finset (Fin 4 → Fin k) :=
  univ.filter fun f => (∀ y, ∃ i, f i = y) ∧ Valid b f

private def weight (b : Bool) (k : ℕ) : ℕ := (ranked b k).card

private theorem weight_card (b : Bool) (k : ℕ) : Nat.card (Pattern b k) = weight b k := by
  classical
  have e : Pattern b k ≃ ↥(ranked b k) := Equiv.subtypeEquivRight fun g => by
    simp only [ranked,mem_filter,mem_univ,true_and,Function.Surjective]
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

private theorem weight_large (b : Bool) {k : ℕ} (h : 4 < k) : weight b k = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨sur,_⟩ := (mem_filter.mp hf).2
  have := Fintype.card_le_of_surjective f sur
  simp only [Fintype.card_fin] at this
  omega

private theorem square_weights (k : ℕ) : weight false k =
    2*(if k=2 then 1 else 0) + 12*(if k=3 then 1 else 0) + 24*(if k=4 then 1 else 0) := by
  by_cases h : k ≤ 4
  · interval_cases k <;> decide +kernel
  · rw [weight_large _ (by omega)]
    simp [show k≠2 by omega,show k≠3 by omega,show k≠4 by omega]

private theorem round_weights (k : ℕ) : weight true k =
    2*(if k=3 then 1 else 0) + 3*(if k=4 then 1 else 0) := by
  by_cases h : k ≤ 4
  · interval_cases k <;> decide +kernel
  · rw [weight_large _ (by omega)]
    simp [show k≠3 by omega,show k≠4 by omega]

section
variable {α : Type*} [LinearOrder α] (b : Bool)

private def decode (s : Finset α) (j : Fin s.card) : α := s.orderIsoOfFin rfl j

private theorem decode_inj (s : Finset α) : Function.Injective (decode s) :=
  Subtype.val_injective.comp (s.orderIsoOfFin rfl).injective

private theorem decode_valid (s : Finset α) (f : Fin 4 → Fin s.card) :
    Valid b (decode s ∘ f) ↔ Valid b f := by
  have eqv : ∀ i j, decode s i = decode s j ↔ i = j := fun _ _ => (decode_inj s).eq_iff
  have ord (i j : Fin s.card) : decode s i < decode s j ↔ i < j :=
    (s.orderIsoOfFin rfl).lt_iff_lt
  cases b <;> simp [Valid,eqv,ord]

private def forget (p : Σ s : Finset α, Pattern b s.card) :
    {f : Fin 4 → α // Valid b f} :=
  ⟨decode p.1 ∘ p.2.val,(decode_valid b _ _).mpr p.2.property.2⟩

private theorem footprint (s : Finset α) (p : Pattern b s.card) :
    univ.image (forget b ⟨s,p⟩).val = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ((s.orderIsoOfFin rfl) (p.val i)).property
  · intro hx
    obtain ⟨i,hi⟩ := p.property.1 ((s.orderIsoOfFin rfl).symm ⟨x,hx⟩)
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    change (((s.orderIsoOfFin rfl) (p.val i) : s) : α) = x
    simp [hi]

private theorem forget_bijective : Function.Bijective (forget (α:=α) b) := by
  constructor
  · rintro ⟨s,f⟩ ⟨t,g⟩ eqv
    have hs : s = t := (footprint b s f).symm.trans ((congrArg (fun z => univ.image z.val) eqv).trans (footprint b t g))
    subst t
    congr 1
    apply Subtype.ext
    funext i
    exact decode_inj s (congrArg (fun z => z.val i) eqv)
  · intro w
    let s := univ.image w.val
    have hi (i) : w.val i ∈ s := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    let f (i : Fin 4) := (s.orderIsoOfFin rfl).symm ⟨w.val i,hi i⟩
    have out : decode s ∘ f = w.val := by funext i; simp [f,decode]
    refine ⟨⟨s,⟨f,?_,(decode_valid b s f).mp (out.symm ▸ w.property)⟩⟩,Subtype.ext out⟩
    intro j
    obtain ⟨i,_,hi⟩ := mem_image.mp ((s.orderIsoOfFin rfl) j).property
    refine ⟨i,?_⟩
    apply (s.orderIsoOfFin rfl).injective
    apply Subtype.ext
    simpa [f] using hi

variable [Fintype α]

private theorem classified : Nat.card {f : Fin 4 → α // Valid b f} =
    ∑ s : Finset α, weight b s.card := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective (forget b) (forget_bijective b)), Nat.card_sigma]
  exact sum_congr rfl (fun s _ => weight_card b s.card)


omit [LinearOrder α] in
private theorem numberWithSize (k : ℕ) :
    (∑ s : Finset α, if s.card = k then 1 else 0) = (Fintype.card α).choose k := by
  classical
  rw [sum_boole]
  simpa only [Fintype.subtype_card,Nat.cast_id] using Fintype.card_finset_len (α:=α) k

private theorem square_count : Nat.card {f : Fin 4 → α // Valid false f} =
    2*(Fintype.card α).choose 2 + 12*(Fintype.card α).choose 3 + 24*(Fintype.card α).choose 4 := by
  rw [classified]
  simp only [square_weights, sum_add_distrib, ← mul_sum, numberWithSize]

private theorem round_count : Nat.card {f : Fin 4 → α // Valid true f} =
    2*(Fintype.card α).choose 3 + 3*(Fintype.card α).choose 4 := by
  rw [classified]
  simp only [round_weights, sum_add_distrib, ← mul_sum, numberWithSize]

end

private theorem local_card {m d : ℕ} (s : Support m d) :
    Fintype.card (LocalCircuit d s.val) = d+2 := by
  classical
  let e : LocalCircuit d s.val ≃ ↥(s.val.powersetCard (d+1)) :=
    Equiv.subtypeEquivRight fun t => mem_powersetCard.symm
  rw [Fintype.card_congr e,Fintype.card_coe,card_powersetCard,s.property]
  exact Nat.choose_succ_self_right (d+1)

theorem count : type_of% @OMA.S_mo_237441.main := by
  intro m d _ key inj
  classical
  have supportCard : Fintype.card (Support m d) = m.choose (d+2) := by
    simp [Support,Fintype.card_finset_len]
  let label (s : Support m d) (f : LocalCircuit d s.val) := key f.val
  let ord (s : Support m d) : LinearOrder (LocalCircuit d s.val) :=
    LinearOrder.lift' (label s) (fun _ _ h => Subtype.ext (inj h))
  constructor
  · unfold SquareSymbols
    rw [Nat.card_sigma]
    calc
      _ = ∑ _s : Support m d, (2*(d+2).choose 2 + 12*(d+2).choose 3 + 24*(d+2).choose 4) := by
        apply sum_congr rfl
        intro s _
        let _ := ord s
        simpa [Valid,local_card s] using square_count (α:=LocalCircuit d s.val)
      _ = _ := by simp [supportCard]
  · unfold RoundSymbols
    rw [Nat.card_sigma]
    calc
      _ = ∑ _s : Support m d, (2*(d+2).choose 3 + 3*(d+2).choose 4) := by
        apply sum_congr rfl
        intro s _
        let _ := ord s
        have h := @round_count (LocalCircuit d s.val) (ord s) _
        rw [local_card] at h
        exact h
      _ = _ := by simp [supportCard]

end CrossRatioCount

theorem OMA.solution : type_of% @OMA.S_mo_237441.main := CrossRatioCount.count
