import OMAStatements.S_mo_141516
open OMA.S_mo_141516
namespace Star141516
private def edge {t : ℕ} (i : Fin t) : Finset (Fin (t+1)) := {0, i.succ}
private theorem edge_inj (t : ℕ) : Function.Injective (@edge t) := by
  intro i j h
  have hm : i.succ ∈ edge j := h ▸ (by simp [edge] : i.succ ∈ edge i)
  simpa [edge, Fin.succ_ne_zero] using hm
private def star (t : ℕ) : Finset (Finset (Fin (t+1))) := Finset.univ.image edge
private theorem star_card (t : ℕ) : (star t).card = t := by
  simp [star, Finset.card_image_of_injective _ (edge_inj t)]
private theorem star_uniform (t : ℕ) : ∀ e ∈ star t, e.card = 2 := by
  intro e he
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
  simp [edge, Finset.card_insert_of_notMem, Ne.symm (Fin.succ_ne_zero i)]
private theorem star_conn (t : ℕ) : IsConnectedHypergraph (star t) := by
  intro u v
  have hc (i : Fin t) : edge i ∈ star t := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hu (x : Fin (t+1)) : Relation.ReflTransGen (fun a b => ∃ e ∈ star t, a ∈ e ∧ b ∈ e) x 0 := by
    refine Fin.cases Relation.ReflTransGen.refl (fun i => ?_) x
    exact Relation.ReflTransGen.single ⟨edge i, hc i, by simp [edge], by simp [edge]⟩
  have hv (x : Fin (t+1)) : Relation.ReflTransGen (fun a b => ∃ e ∈ star t, a ∈ e ∧ b ∈ e) 0 x := by
    refine Fin.cases Relation.ReflTransGen.refl (fun i => ?_) x
    exact Relation.ReflTransGen.single ⟨edge i, hc i, by simp [edge], by simp [edge]⟩
  exact (hu u).trans (hv v)
private theorem union_card {t : ℕ} {F : Finset (Finset (Fin (t+1)))}
    (hF : F ⊆ star t) (hn : F.Nonempty) : (F.biUnion id).card = F.card + 1 := by
  obtain ⟨S, hS, rfl⟩ := Finset.subset_image_iff.mp hF
  have hi : (S.image edge).biUnion id = insert 0 (S.image Fin.succ) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_insert]
    constructor
    · rintro ⟨e, ⟨i, hi, rfl⟩, hx⟩
      rcases (show x = 0 ∨ x = i.succ by simpa [edge] using hx) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · obtain ⟨e, he⟩ := hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        exact ⟨edge i, ⟨i, hi, rfl⟩, by simp [edge]⟩
      · exact ⟨edge i, ⟨i, hi, rfl⟩, by simp [edge]⟩
  have hs : (S.image Fin.succ).card = S.card := by
    rw [Finset.card_image_of_injective _ (Fin.succ_injective t)]
  have he : (S.image edge).card = S.card := by
    rw [Finset.card_image_of_injective _ (edge_inj t)]
  have hz : (0 : Fin (t+1)) ∉ S.image Fin.succ := by
    intro hz
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hz
    exact Fin.succ_ne_zero i heq
  calc
    ((S.image edge).biUnion id).card = (insert 0 (S.image Fin.succ)).card := congrArg Finset.card hi
    _ = (S.image Fin.succ).card + 1 := Finset.card_insert_of_notMem hz
    _ = (S.image edge).card + 1 := by rw [hs, he]
private theorem subgraphs_eq {t r : ℕ} (hr : 0 < r) :
    subgraphs (star t) (r+1) = (star t).powersetCard r := by
  ext F
  rw [subgraphs, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hF, hc⟩
    have hn : F.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hc
      simp at hc
    exact ⟨hF, by have := union_card hF hn; omega⟩
  · rintro ⟨hF, hc⟩
    have hn := Finset.card_pos.mp (hc.symm ▸ hr)
    exact ⟨hF, by rw [union_card hF hn, hc]⟩
private theorem abs_delta {t r : ℕ} (hr : 0 < r) :
    (delta (star t) (r+1)).natAbs = t.choose r := by
  have h := subgraphs_eq (t := t) hr
  have he (F) (hf : F ∈ (star t).powersetCard r) : F.card = r := (Finset.mem_powersetCard.mp hf).2
  have hc : ((star t).powersetCard r).card = t.choose r := by rw [Finset.card_powersetCard, star_card]
  unfold delta oddCount evenCount
  rw [h]
  by_cases hp : r % 2 = 0
  · rw [Finset.filter_false_of_mem (fun F hf => by rw [he F hf, hp]; decide),
        Finset.filter_true_of_mem (fun F hf => by rw [he F hf, hp])]
    simp [hc]
  · have hp' : r % 2 = 1 := by omega
    rw [Finset.filter_true_of_mem (fun F hf => by rw [he F hf, hp']),
        Finset.filter_false_of_mem (fun F hf => by rw [he F hf, hp']; decide)]
    simp [hc]
private theorem exp_le_choose (r : ℕ) : 2^r ≤ (2*r).choose r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have ha : 2^r ≤ (2*r+1).choose r := ih.trans (Nat.choose_le_succ (2*r) r)
    have hs : (2*r+1).choose (r+1) = (2*r+1).choose r := by
      rw [show r+1 = (2*r+1)-r by omega, Nat.choose_symm (by omega)]
    rw [show 2*(r+1) = (2*r+1).succ by omega, Nat.choose_succ_succ, hs, pow_succ]
    omega
end Star141516
open Star141516
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141516.main) := by
  intro h
  obtain ⟨M, hM⟩ := h 2 (1/2 : ℝ) (by norm_num)
  let r := M+1
  have hr : 0 < r := by dsimp [r]; omega
  have hm : M ≤ (Star141516.star (2*r)).card := by rw [star_card]; dsimp [r]; omega
  have hu := hM (2*r+1) (Star141516.star (2*r)) (star_uniform _) (star_conn _) hm
  have hl : r < bits (Star141516.star (2*r)) := by
    apply lt_of_lt_of_le _ (Finset.le_sup (f := fun w => Nat.size (delta (Star141516.star (2*r)) w).natAbs)
      (b := r+1) (s := Finset.range (2*r+1+1)) (Finset.mem_range.mpr (by omega)))
    rw [Nat.lt_size, abs_delta hr]
    exact exp_le_choose r
  have hl' : (r : ℝ) < (bits (Star141516.star (2*r)) : ℝ) := by exact_mod_cast hl
  rw [star_card] at hu
  push_cast at hu
  linarith
