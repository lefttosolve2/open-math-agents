import OMAStatements.S_mo_195456
import Mathlib

namespace OMA.S_mo_195456

private lemma filter_append_perm {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p ++ l.filter (fun r => !p r)).Perm l
  | [] => List.Perm.refl []
  | a :: t => by
      have ih := filter_append_perm p t
      cases hpa : p a with
      | true =>
        simp only [List.filter_cons, hpa, Bool.not_true, List.cons_append]
        exact ih.cons a
      | false =>
        simp only [List.filter_cons, hpa, Bool.not_false]
        exact List.perm_middle.trans (ih.cons a)

private lemma word_append {G R : Type*} [Group G] (u : RootMaps G R)
    (l1 l2 : List R) (z : R → ℂ) :
    word u (l1 ++ l2) z = word u l1 z * word u l2 z := by
  simp only [word, List.map_append, List.prod_append]

private lemma word_mem_of_subset {G R : Type*} [Group G] (u : RootMaps G R)
    (B : Subgroup G) (z : R → ℂ) :
    ∀ l : List R, (∀ r ∈ l, (u r).range ≤ B) → word u l z ∈ B
  | [], _ => B.one_mem
  | r :: t, h => by
      simp only [word, List.map_cons, List.prod_cons]
      refine B.mul_mem ?_ (word_mem_of_subset u B z t fun s hs => h s (List.mem_cons_of_mem r hs))
      exact h r (List.mem_cons_self ..) ⟨Multiplicative.ofAdd (z r), rfl⟩

private lemma conj_word_mem_Q {G R : Type*} [Group G] {u : RootMaps G R}
    {B T : Subgroup G} {w : G} (c : Chart u B T w) (Q : Subgroup G)
    (positive levi : R → Bool)
    (hQ : ∀ r, (u r).range ≤ Q ↔ (positive r || levi r) = true) (z : R → ℂ) :
    ∀ l : List R, (∀ r ∈ l, (positive (c.invAct r) || levi (c.invAct r)) = true) →
      w⁻¹ * word u l z * w ∈ Q
  | [], _ => by
      simp only [word, List.map_nil, List.prod_nil, mul_one, inv_mul_cancel]
      exact Q.one_mem
  | r :: t, h => by
      simp only [word, List.map_cons, List.prod_cons]
      have hsplit : w⁻¹ * (u r (Multiplicative.ofAdd (z r)) *
          (t.map fun s => u s (Multiplicative.ofAdd (z s))).prod) * w =
          (w⁻¹ * u r (Multiplicative.ofAdd (z r)) * w) *
          (w⁻¹ * (t.map fun s => u s (Multiplicative.ofAdd (z s))).prod * w) := by
        group
      rw [hsplit]
      refine Q.mul_mem ?_
        (conj_word_mem_Q c Q positive levi hQ z t fun s hs => h s (List.mem_cons_of_mem r hs))
      exact (hQ (c.invAct r)).mpr (h r (List.mem_cons_self ..)) (c.transport r _)

private lemma cell_eq_surviving {G R : Type*} [Group G] (u : RootMaps G R)
    (B T Q : Subgroup G) (w : G) (c : Chart u B T w)
    (positive levi : R → Bool) (hT : T ≤ Q)
    (hQ : ∀ r, (u r).range ≤ Q ↔ (positive r || levi r) = true) :
    cell B Q w =
      {x | ∃ z, (QuotientGroup.mk (word u (surviving c positive levi) z * w) : G ⧸ Q) = x} := by
  ext x
  simp only [cell, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb, rfl⟩
    let p : R → Bool := fun r => !(positive (c.invAct r) || levi (c.invAct r))
    let l1 : List R := c.roots.filter p
    let l2 : List R := c.roots.filter (fun r => !p r)
    have hperm : (l1 ++ l2).Perm c.roots := filter_append_perm p c.roots
    obtain ⟨z, d, hdT, hbfac⟩ := c.factor (l1 ++ l2) hperm b hb
    refine ⟨z, ?_⟩
    change (QuotientGroup.mk (word u l1 z * w) : G ⧸ Q) = QuotientGroup.mk (b * w)
    rw [QuotientGroup.eq]
    have hrew : (word u l1 z * w)⁻¹ * (b * w) =
        (w⁻¹ * word u l2 z * w) * (w⁻¹ * d * w) := by
      rw [hbfac, word_append]
      group
    rw [hrew]
    refine Q.mul_mem ?_ (hT (c.torus d hdT))
    apply conj_word_mem_Q c Q positive levi hQ z l2
    intro r hr
    have hnot : (!p r) = true := (List.mem_filter.mp hr).2
    simpa [p] using hnot
  · rintro ⟨z, rfl⟩
    refine ⟨word u (surviving c positive levi) z, ?_, rfl⟩
    apply word_mem_of_subset u B z (surviving c positive levi)
    intro r hr
    exact c.inside r (List.mem_of_mem_filter hr)

end OMA.S_mo_195456

theorem OMA.solution : type_of% @OMA.S_mo_195456.main := by
  intro G R ι _ _ _ u B Bminus T Q w v c e positive levi ρ block _ hT hQ hQmat
  dsimp only
  have hcellB := OMA.S_mo_195456.cell_eq_surviving u B T Q w c positive levi hT hQ
  have hcellBm := OMA.S_mo_195456.cell_eq_surviving u Bminus T Q v e positive levi hT hQ
  refine ⟨hcellB, ?_⟩
  ext x
  rw [Set.mem_inter_iff, hcellB, hcellBm]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨z, rfl⟩, ⟨y, hy⟩⟩
    refine ⟨z, y, rfl, ?_⟩
    have hmemQ : (OMA.S_mo_195456.word u (OMA.S_mo_195456.surviving e positive levi) y * v)⁻¹ *
        (OMA.S_mo_195456.word u (OMA.S_mo_195456.surviving c positive levi) z * w) ∈ Q :=
      QuotientGroup.eq.mp hy
    intro i j hij
    have hmat := (hQmat _).mp hmemQ i j hij
    simpa [map_mul, map_inv, Units.val_mul, Matrix.mul_apply] using hmat
  · rintro ⟨z, y, rfl, hzero⟩
    refine ⟨⟨z, rfl⟩, ⟨y, ?_⟩⟩
    rw [QuotientGroup.eq, hQmat]
    intro i j hij
    simpa [map_mul, map_inv, Units.val_mul, Matrix.mul_apply] using hzero i j hij
