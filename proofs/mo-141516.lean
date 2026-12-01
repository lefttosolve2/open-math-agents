import OMAStatements.S_mo_141516
import Mathlib

namespace OMA.W77_141516

open OMA.S_mo_141516

def g (t : ℕ) (i : Fin t) : Finset (Fin (t+1)) := {0, i.succ}

lemma g_inj (t : ℕ) : Function.Injective (g t) := by
  intro i j h
  have : i.succ ∈ g t j := by rw [← h]; simp [g]
  have h2 : i.succ = j.succ := by simpa [g, Fin.succ_ne_zero] using this
  exact Fin.succ_injective _ h2

def star (t : ℕ) : Finset (Finset (Fin (t+1))) := Finset.univ.image (g t)

lemma card_g (t : ℕ) (i : Fin t) : (g t i).card = 2 := by
  simp [g, Finset.card_insert_of_notMem, (Fin.succ_ne_zero i).symm]

lemma key (t : ℕ) : ∀ F : Finset (Finset (Fin (t+1))), F ⊆ star t → F.Nonempty →
    (F.biUnion id).card = F.card + 1 := by
  intro F
  induction F using Finset.induction_on with
  | empty => intro _ h; simp at h
  | @insert e F he ih =>
    intro hsub _
    have heE : e ∈ star t := hsub (Finset.mem_insert_self _ _)
    have hFs : F ⊆ star t := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp heE
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem he]
    rcases F.eq_empty_or_nonempty with hF | hF
    · subst hF; simp [card_g]
    · have h0 : (0 : Fin (t+1)) ∈ F.biUnion id := by
        obtain ⟨f, hf⟩ := hF
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hFs hf)
        exact Finset.mem_biUnion.mpr ⟨g t j, hf, by simp [g]⟩
      have hi : i.succ ∉ F.biUnion id := by
        intro hmem
        obtain ⟨f, hf, hx⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hFs hf)
        have hij : i.succ = j.succ := by simpa [g, Fin.succ_ne_zero] using hx
        rw [Fin.succ_injective _ hij] at he
        exact he hf
      have : g t i ∪ F.biUnion id = insert i.succ (F.biUnion id) := by
        ext x; simp only [g, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | h)
          · right; exact h0
          · left; rfl
          · right; exact h
        · rintro (rfl | h)
          · left; right; rfl
          · right; exact h
      show (g t i ∪ F.biUnion id).card = _
      rw [this, Finset.card_insert_of_notMem hi, ih hFs hF]

lemma subgraphs_eq (t j : ℕ) (hj : 1 ≤ j) :
    subgraphs (star t) (j+1) = (star t).powersetCard j := by
  ext F
  simp only [subgraphs, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨hs, ?_⟩
    rcases F.eq_empty_or_nonempty with hF | hF
    · subst hF; simp at hc
    · rw [key t F hs hF] at hc; omega
  · rintro ⟨hs, hc⟩
    refine ⟨hs, ?_⟩
    have hF : F.Nonempty := by
      rw [← Finset.card_pos]; omega
    rw [key t F hs hF, hc]

lemma card_star (t : ℕ) : (star t).card = t := by
  simp [star, Finset.card_image_of_injective _ (g_inj t)]

lemma natAbs_delta (t j : ℕ) (hj : 1 ≤ j) :
    (delta (star t) (j+1)).natAbs = t.choose j := by
  have hall : ∀ F ∈ subgraphs (star t) (j+1), F.card = j := by
    intro F hF
    rw [subgraphs_eq t j hj] at hF
    exact (Finset.mem_powersetCard.mp hF).2
  have hcard : (subgraphs (star t) (j+1)).card = t.choose j := by
    rw [subgraphs_eq t j hj, Finset.card_powersetCard, card_star]
  unfold delta oddCount evenCount
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [Finset.filter_false_of_mem, Finset.filter_true_of_mem]
    · simp [hcard]
    · intro F hF; rw [hall F hF]; exact h
    · intro F hF; rw [hall F hF]; omega
  · rw [Finset.filter_true_of_mem, Finset.filter_false_of_mem]
    · simp [hcard]
    · intro F hF; rw [hall F hF]; omega
    · intro F hF; rw [hall F hF]; exact h

lemma connected_star (t : ℕ) : IsConnectedHypergraph (star t) := by
  have h0 : ∀ u : Fin (t+1), Relation.ReflTransGen (fun x y => ∃ e ∈ star t, x ∈ e ∧ y ∈ e) u 0 ∧
      Relation.ReflTransGen (fun x y => ∃ e ∈ star t, x ∈ e ∧ y ∈ e) 0 u := by
    intro u
    cases u using Fin.cases with
    | zero => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | succ i =>
      have hm : g t i ∈ star t := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact ⟨Relation.ReflTransGen.single ⟨g t i, hm, by simp [g], by simp [g]⟩,
        Relation.ReflTransGen.single ⟨g t i, hm, by simp [g], by simp [g]⟩⟩
  intro u v
  exact (h0 u).1.trans (h0 v).2

lemma two_mul_le (a : ℕ) (ha : 1 ≤ a) : 2 * a ≤ 2 ^ a := by
  induction a with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; norm_num
    · have := ih hb; rw [pow_succ]; omega

lemma two_pow_le (a : ℕ) (ha : 1 ≤ a) : 2 ^ a ≤ Nat.centralBinom a := by
  have h1 := Nat.four_pow_le_two_mul_self_mul_centralBinom a (by omega)
  have h2 := two_mul_le a ha
  have h3 : (4:ℕ) ^ a = 2 ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
  rw [h3] at h1
  by_contra hc
  push Not at hc
  have : 2 * a * Nat.centralBinom a < 2 ^ a * 2 ^ a :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ h2) (Nat.mul_lt_mul_of_pos_left hc (by positivity))
  omega

end OMA.W77_141516

open OMA.S_mo_141516 OMA.W77_141516 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141516.main) := by
  intro h
  obtain ⟨M, hM⟩ := h 2 (1/2) (by norm_num)
  set a := M + 1 with ha
  have hb := hM (2*a+1) (star (2*a)) (fun e he => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he; exact card_g _ i)
    (connected_star _) (by rw [card_star]; omega)
  rw [card_star] at hb
  have hsize : a + 1 ≤ bits (star (2*a)) := by
    have hle : Nat.size (delta (star (2*a)) (a+1)).natAbs ≤ bits (star (2*a)) :=
      Finset.le_sup (f := fun w => Nat.size (delta (star (2*a)) w).natAbs)
        (Finset.mem_range.mpr (by omega))
    rw [natAbs_delta _ _ (by omega)] at hle
    have : a < Nat.size ((2*a).choose a) := by
      rw [Nat.lt_size]; exact two_pow_le a (by omega)
    omega
  have : ((a:ℝ) + 1) ≤ (bits (star (2*a)) : ℝ) := by exact_mod_cast hsize
  push_cast at hb
  linarith
