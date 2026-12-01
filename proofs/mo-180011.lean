import OMAStatements.S_mo_180011
import Mathlib

namespace OMA.S_mo_180011
open Matrix

abbrev G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
abbrev Q := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3)

def S : G := ⟨!![0,-1;1,0], by decide⟩
def T : G := ⟨!![1,1;0,1], by decide⟩

def H : Subgroup G where
  carrier := {g | g ^ 4 = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    revert a b; decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [inv_pow, ha]; simp

def mk : G →* Q := QuotientGroup.mk' _

lemma mk_eq (a b : G) : mk a = mk b ↔ a⁻¹ * b ∈ Subgroup.center G := by
  exact QuotientGroup.eq

lemma mk_def (g : G) : mk g = (QuotientGroup.mk g : Q) := rfl

lemma Sc : ¬ (S ∈ Subgroup.center G) := by
  rw [Subgroup.mem_center_iff]; decide

lemma Tc : ¬ (T ∈ Subgroup.center G) := by
  rw [Subgroup.mem_center_iff]; decide

lemma S2c : S ^ 2 ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]; decide

lemma T3c : T ^ 3 ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]; decide

lemma hS : orderOf (mk S) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · rw [← map_pow, mk_def]; exact (QuotientGroup.eq_one_iff _).2 S2c
  · intro h; rw [mk_def] at h; exact Sc ((QuotientGroup.eq_one_iff _).1 h)

lemma hT : orderOf (mk T) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply orderOf_eq_prime
  · rw [← map_pow, mk_def]; exact (QuotientGroup.eq_one_iff _).2 T3c
  · intro h; rw [mk_def] at h; exact Tc ((QuotientGroup.eq_one_iff _).1 h)

lemma words : ∀ g : G, ∃ a < 2, ∃ b < 3, ∃ c < 2, ∃ d < 3, ∃ e < 2, ∃ f < 3,
    g = S^a * T^b * S^c * T^d * S^e * T^f := by
  decide

lemma gen : Subgroup.closure ({mk S, mk T} : Set Q) = ⊤ := by
  set K := Subgroup.closure ({mk S, mk T} : Set Q)
  have hSK : mk S ∈ K := Subgroup.subset_closure (by simp)
  have hTK : mk T ∈ K := Subgroup.subset_closure (by simp)
  rw [eq_top_iff]
  intro q _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, -, b, -, c, -, d, -, e, -, f, -, rfl⟩ := words g
  have : mk (S^a * T^b * S^c * T^d * S^e * T^f) ∈ K := by
    simp only [map_mul, map_pow]
    exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.pow_mem hSK _) (K.pow_mem hTK _)) (K.pow_mem hSK _)) (K.pow_mem hTK _)) (K.pow_mem hSK _)) (K.pow_mem hTK _)
  exact this

lemma H4 : ∀ h : G, h ^ 4 = 1 → ¬ (h⁻¹ * T ∈ Subgroup.center G) := by
  intro h hh
  rw [Subgroup.mem_center_iff]
  revert h; decide

lemma notgen : Subgroup.closure ({mk S, mk T * mk S * (mk T)⁻¹, (mk T)⁻¹ * mk S * mk T} : Set Q) ≠ ⊤ := by
  intro htop
  have hle : Subgroup.closure ({mk S, mk T * mk S * (mk T)⁻¹, (mk T)⁻¹ * mk S * mk T} : Set Q) ≤ H.map mk := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨S, (by decide : S ^ 4 = 1), rfl⟩
    · exact ⟨T * S * T⁻¹, (by decide : (T * S * T⁻¹) ^ 4 = 1), by simp [map_mul]⟩
    · exact ⟨T⁻¹ * S * T, (by decide : (T⁻¹ * S * T) ^ 4 = 1), by simp [map_mul]⟩
  rw [htop] at hle
  have : mk T ∈ H.map mk := hle (Subgroup.mem_top _)
  obtain ⟨h, hh, e⟩ := this
  exact H4 h hh ((mk_eq h T).1 e)

end OMA.S_mo_180011

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180011.main) := by
  intro h
  exact OMA.S_mo_180011.notgen ((h (ZMod 3) (OMA.S_mo_180011.mk OMA.S_mo_180011.S) (OMA.S_mo_180011.mk OMA.S_mo_180011.T) OMA.S_mo_180011.hS OMA.S_mo_180011.hT).2 OMA.S_mo_180011.gen)

