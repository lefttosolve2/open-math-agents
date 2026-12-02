import OMAStatements.S_mo_215932
import Mathlib

namespace OMA.W280

abbrev A5 := alternatingGroup (Fin 5)

lemma gen_top (H : Subgroup A5) (x y z : A5) (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
    (ox : orderOf x = 2) (oy : orderOf y = 3) (oz : orderOf z = 5) : H = ⊤ := by
  have h2 : 2 ∣ Nat.card H := by
    have := Subgroup.orderOf_dvd_natCard H hx; rwa [ox] at this
  have h3 : 3 ∣ Nat.card H := by
    have := Subgroup.orderOf_dvd_natCard H hy; rwa [oy] at this
  have h5 : 5 ∣ Nat.card H := by
    have := Subgroup.orderOf_dvd_natCard H hz; rwa [oz] at this
  have h30 : 30 ∣ Nat.card H := by
    have h6 : 6 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 6) (n := 5) (by norm_num) h6 h5
  have hG : Nat.card A5 = 60 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hci := Subgroup.card_mul_index H
  rw [hG] at hci
  obtain ⟨c, hc⟩ := h30
  rw [hc, mul_assoc] at hci
  have hidx : H.index = 1 ∨ H.index = 2 := by
    have hm : c * H.index = 2 := by omega
    have hc0 : c ≠ 0 := by rintro rfl; simp at hm
    have : H.index ≤ 2 := by
      calc H.index ≤ c * H.index := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc0)
        _ = 2 := hm
    have hi0 : H.index ≠ 0 := by intro h; rw [h] at hm; omega
    omega
  rcases hidx with h | h
  · exact Subgroup.index_eq_one.mp h
  · have hn := Subgroup.normal_of_index_eq_two h
    rcases hn.eq_bot_or_eq_top with hb | ht
    · exfalso
      rw [hb, Subgroup.card_bot] at hc
      omega
    · exact ht

def pa : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 3 4
-- 0->1->3->2->4->0
def pb : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2 * Equiv.swap 2 4
def pd : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 3

lemma pa_mem : pa ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide
lemma pb_mem : pb ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide
lemma pd_mem : pd ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide

def ea : A5 := ⟨pa, pa_mem⟩
def eb : A5 := ⟨pb, pb_mem⟩
def ed : A5 := ⟨pd, pd_mem⟩

lemma ord_of {g : A5} (p : ℕ) [Fact p.Prime] (h1 : g ^ p = 1) (h2 : g ≠ 1) : orderOf g = p :=
  orderOf_eq_prime h1 h2

end OMA.W280

set_option maxRecDepth 100000 in
open OMA.W280 in
theorem OMA.solution : type_of% @OMA.S_mo_215932.main := by
  have hp2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hp3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨ea, eb, ea, ed, ?_, ?_, ?_⟩
  · apply gen_top _ ea (ea * eb * ea⁻¹ * eb⁻¹) eb (Subgroup.subset_closure (by simp))
      (by
        have h1 : ea ∈ Subgroup.closure ({ea, eb} : Set A5) := Subgroup.subset_closure (by simp)
        have h2 : eb ∈ Subgroup.closure ({ea, eb} : Set A5) := Subgroup.subset_closure (by simp)
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2)
          (Subgroup.inv_mem _ h1)) (Subgroup.inv_mem _ h2))
      (Subgroup.subset_closure (by simp))
    · exact ord_of 2 (by decide) (by decide)
    · exact ord_of 3 (by decide) (by decide)
    · exact ord_of 5 (by decide) (by decide)
  · apply gen_top _ ea ed (ea * ed) (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))
      (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    · exact ord_of 2 (by decide) (by decide)
    · exact ord_of 3 (by decide) (by decide)
    · exact ord_of 5 (by decide) (by decide)
  · intro g h
    have := congrArg (fun H : Subgroup A5 => Nat.card H) h
    simp only [MonoidHom.map_zpowers, Nat.card_zpowers] at this
    rw [orderOf_injective _ (MulAut.conj g).injective] at this
    rw [ord_of 3 (by decide) (by decide), ord_of 5 (by decide) (by decide)] at this
    norm_num at this
