import OMAStatements.S_mo_237441

/-! Solution to snaleimath, MO 237441. Local pattern certificates by @fw-8, circuit-fibre cardinality by @fw-6, packing by @queue-2, root order transport and assembly by @fw-1. -/



namespace MO237441

def A {n : ℕ} (f : Fin 4 → Fin n) : Prop :=
  f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3

def B {n : ℕ} (f : Fin 4 → Fin n) : Prop :=
  f 0 < f 1 ∧ f 2 < f 3 ∧ f 0 < f 2

instance {k : ℕ} (u : Fin 4 → Fin k) : Decidable (A u) := by unfold A; infer_instance
instance {k : ℕ} (u : Fin 4 → Fin k) : Decidable (B u) := by unfold B; infer_instance

noncomputable abbrev p1 (k : ℕ) := Nat.card {f : Fin 4 → Fin k // Function.Surjective f ∧ A f}
noncomputable abbrev p2 (k : ℕ) := Nat.card {f : Fin 4 → Fin k // Function.Surjective f ∧ B f}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem patternCounts : (p1 0, p2 0) = (0, 0) ∧ (p1 1, p2 1) = (0, 0) ∧
    (p1 2, p2 2) = (2, 0) ∧ (p1 3, p2 3) = (12, 2) ∧
    (p1 4, p2 4) = (24, 3) := by
  simp only [p1, p2, Nat.card_eq_fintype_card]
  decide

end MO237441



namespace MO237441

variable (a b : ℕ → ℕ)

/-- Expand the two packing sums in one step. Instantiate `a,b` by `p1,p2`
and `h` by `patternCounts`. -/
theorem packedSumPair (n : ℕ) (h : (a 0, b 0) = (0, 0) ∧ (a 1, b 1) = (0, 0) ∧
    (a 2, b 2) = (2, 0) ∧ (a 3, b 3) = (12, 2) ∧ (a 4, b 4) = (24, 3)) :
    (∑ k ∈ Finset.range 5, n.choose k * a k) =
      2 * n.choose 2 + 12 * n.choose 3 + 24 * n.choose 4 ∧
    (∑ k ∈ Finset.range 5, n.choose k * b k) =
      2 * n.choose 3 + 3 * n.choose 4 := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨ha0,hb0⟩,⟨ha1,hb1⟩,⟨ha2,hb2⟩,⟨ha3,hb3⟩,⟨ha4,hb4⟩⟩ := h
  simp [Finset.sum_range_succ, ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4, Nat.mul_comm]

end MO237441



namespace MO237441

theorem fiberCard {m d : ℕ} (S : Finset (Fin m)) (hS : S.card = d+2) :
    Nat.card {U : Finset (Fin m) // U ⊆ S ∧ U.card = d+1} = d+2 := by
  classical
  simp_rw [← Finset.mem_powersetCard]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, hS]
  exact Nat.choose_succ_self_right (d + 1)

end MO237441


namespace MO237441

theorem rank_fibres {D : Type*} [Fintype D] {s : ℕ} (hs : Nat.card D = s)
    (k : D → ℕ) (hk : Function.Injective k) :
    Nat.card {f : Fin 4 → D // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
      Nat.card {f : Fin 4 → Fin s // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} ∧
    Nat.card {f : Fin 4 → D // k (f 0) < k (f 1) ∧ k (f 2) < k (f 3) ∧ k (f 0) < k (f 2)} =
      Nat.card {f : Fin 4 → Fin s // f 0 < f 1 ∧ f 2 < f 3 ∧ f 0 < f 2} := by
  classical
  letI : LinearOrder D := LinearOrder.lift' k hk
  let e := (Fintype.orderIsoFinOfCardEq D (k := s) (by simpa only [Nat.card_eq_fintype_card] using hs)).symm
  let E : (Fin 4 → D) ≃ (Fin 4 → Fin s) := Equiv.arrowCongr (Equiv.refl _) e.toEquiv
  constructor
  · refine Nat.card_congr (E.subtypeEquiv ?_)
    intro f
    change (_ ↔ e (f 0) ≠ e (f 2) ∧ e (f 0) ≠ e (f 3) ∧ e (f 1) ≠ e (f 2) ∧ e (f 1) ≠ e (f 3))
    simp
  · refine Nat.card_congr (E.subtypeEquiv ?_)
    intro f
    change (f 0 < f 1 ∧ f 2 < f 3 ∧ f 0 < f 2) ↔ (e (f 0) < e (f 1) ∧ e (f 2) < e (f 3) ∧ e (f 0) < e (f 2))
    simp

end MO237441



namespace MO237441

theorem packingCount (P : {n : ℕ} → (Fin 4 → Fin n) → Prop)
    (hP : ∀ {i j : ℕ} (e : Fin i ↪o Fin j) (f : Fin 4 → Fin i), P (e ∘ f) ↔ P f)
    (n : ℕ) : Nat.card {f : Fin 4 → Fin n // P f} = ∑ k ∈ Finset.range 5,
      n.choose k * Nat.card {f : Fin 4 → Fin k // Function.Surjective f ∧ P f} := by
  classical
  let T (k : Fin 5) := {s : Finset (Fin n) // s.card = k.val}
  let G (k : Fin 5) := {g : Fin 4 → Fin k.val // Function.Surjective g ∧ P g}
  let D := Σ k : Fin 5, T k × G k
  let build : D → {f : Fin 4 → Fin n // P f} := fun ⟨k,s,g⟩ =>
    ⟨s.val.orderEmbOfFin s.property ∘ g.val, (hP _ _).2 g.property.2⟩
  have supp (k : Fin 5) (s : T k) (g : G k) : Finset.univ.image (build ⟨k,s,g⟩).val = s.val := by
    change Finset.image (s.val.orderEmbOfFin s.property ∘ g.val) Finset.univ = s.val
    rw [← Finset.image_image, Finset.image_univ_of_surjective g.property.1]
    exact Finset.image_orderEmbOfFin_univ _ _
  have inj : Function.Injective build := by
    rintro ⟨k,s,g⟩ ⟨l,t,h⟩ he
    have st : s.val = t.val := (supp k s g).symm.trans ((congrArg (fun z => Finset.univ.image z.val) he).trans (supp l t h))
    obtain rfl : k = l := Fin.ext (s.property.symm.trans ((congrArg Finset.card st).trans t.property))
    obtain rfl : s = t := Subtype.ext st
    have gh : g = h := Subtype.ext (funext (fun i => (s.val.orderEmbOfFin s.property).injective (congrFun (congrArg Subtype.val he) i)))
    cases gh
    rfl
  have surj : Function.Surjective build := by
    rintro ⟨f,hf⟩
    let s := Finset.univ.image f
    have hs : s.card ≤ 4 := (Finset.card_image_le).trans (by simp)
    let k : Fin 5 := ⟨s.card, by omega⟩
    let e : Fin k.val ≃o s := s.orderIsoOfFin rfl
    let u : Fin 4 → s := fun i => ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hu : Function.Surjective u := by
      intro x
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩
    let g := e.symm ∘ u
    have eqf : s.orderEmbOfFin (k := k.val) rfl ∘ g = f := by
      funext i
      exact congrArg Subtype.val (e.apply_symm_apply (u i))
    have hg : P g := (hP (s.orderEmbOfFin rfl) g).1 (eqf.symm ▸ hf)
    exact ⟨⟨k,⟨s,rfl⟩,⟨g,e.symm.surjective.comp hu,hg⟩⟩, Subtype.ext eqf⟩
  have ht (k : Fin 5) : Nat.card (T k) = n.choose k.val := by
    simpa [T, Nat.card_eq_fintype_card] using (Fintype.card_finset_len (α := Fin n) k.val)
  rw [← Nat.card_congr (Equiv.ofBijective build ⟨inj,surj⟩)]
  change Nat.card (Σ k : Fin 5, T k × G k) = _
  rw [Nat.card_sigma]
  simp_rw [Nat.card_prod, ht]
  exact Fin.sum_univ_eq_sum_range (fun k => n.choose k * Nat.card {f : Fin 4 → Fin k // Function.Surjective f ∧ P f}) 5

end MO237441

open MO237441
open OMA.S_mo_237441 hiding main

theorem MO237441.assembleGlue (packingCount : ∀ (P : {n : ℕ} → (Fin 4 → Fin n) → Prop), (∀ {i j : ℕ} (e : Fin i ↪o Fin j) (f : Fin 4 → Fin i), P (e ∘ f) ↔ P f) → ∀ n : ℕ, Nat.card {f : Fin 4 → Fin n // P f} = ∑ k ∈ Finset.range 5, n.choose k * Nat.card {f : Fin 4 → Fin k // Function.Surjective f ∧ P f}) : ∀ (m d : ℕ), d ≤ m → ∀ key : Finset (Fin m) → ℕ,
    Function.Injective key →
    Nat.card (SquareSymbols m d) = m.choose (d+2) *
      (2*(d+2).choose 2 + 12*(d+2).choose 3 + 24*(d+2).choose 4) ∧
    Nat.card (RoundSymbols m d key) = m.choose (d+2) *
      (2*(d+2).choose 3 + 3*(d+2).choose 4) := by
  classical
  intro m d _ key hk
  have hc : Fintype.card (Support m d) = m.choose (d+2) := by
    simpa [Support] using (Fintype.card_finset_len (α := Fin m) (d+2))
  have hPackingA := packingCount (@MO237441.A) (by
    intro i j e f
    simp [MO237441.A]) (d+2)
  have hPackingB := packingCount (@MO237441.B) (by
    intro i j e f
    simp [MO237441.B]) (d+2)
  have hsum := MO237441.packedSumPair p1 p2 (d+2) patternCounts
  have hA := hPackingA.trans hsum.1
  have hB := hPackingB.trans hsum.2
  have hloc (S : Support m d) := MO237441.rank_fibres (D := LocalCircuit d S.val)
    (fiberCard S.val S.property) (fun x => key x.val) (hk.comp Subtype.val_injective)
  constructor
  · rw [SquareSymbols, Nat.card_sigma]
    simp_rw [fun S : Support m d => (hloc S).1.trans hA]
    simp [hc]
  · rw [RoundSymbols, Nat.card_sigma]
    simp_rw [fun S : Support m d => (hloc S).2.trans hB]
    simp [hc]

theorem OMA.solution : type_of% @OMA.S_mo_237441.main := MO237441.assembleGlue MO237441.packingCount
