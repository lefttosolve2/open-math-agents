import OMAStatements.S_mo_71789
import Mathlib

open CategoryTheory Limits Filter

def OMA.zF : ℕ ⥤ AddCommGrpCat.{0} where
  obj _ := AddCommGrpCat.of ℤ
  map {n m} _ := if n = m then 𝟙 _ else 0
  map_id n := by simp
  map_comp {n m k} f g := by
    have h1 := leOfHom f
    have h2 := leOfHom g
    by_cases hnm : n = m
    · subst hnm; simp
    · by_cases hmk : m = k
      · subst hmk; simp [hnm]
      · have hnk : n ≠ k := by omega
        simp [hnm, hmk, hnk]

def OMA.zC : Cocone OMA.zF where
  pt := AddCommGrpCat.of PUnit
  ι := { app := fun _ => 0, naturality := by intros; simp }

def OMA.zIs : IsColimit OMA.zC where
  desc s := 0
  fac s n := by
    have h := s.w (homOfLE (Nat.le_succ n))
    have h0 : OMA.zF.map (homOfLE (Nat.le_succ n)) = 0 := by
      show (if n = n.succ then 𝟙 (AddCommGrpCat.of ℤ) else 0) = 0
      rw [if_neg (Nat.succ_ne_self n).symm]
    rw [h0, zero_comp] at h
    simp [← h]
  uniq s m _ := by
    have : Subsingleton (OMA.zC.pt) := (inferInstance : Subsingleton PUnit)
    exact (AddCommGrpCat.isZero_of_subsingleton OMA.zC.pt).eq_of_src m 0

theorem OMA.solution : type_of% @OMA.S_mo_71789.main := by
  intro T _ h
  have ht := h OMA.zF OMA.zC OMA.zIs
  have hne : OMA.zC.pt ≠ AddCommGrpCat.of ℤ := by
    intro e
    have hs : Subsingleton (OMA.zC.pt) := (inferInstance : Subsingleton PUnit)
    rw [e] at hs
    exact absurd (hs.elim (0 : ℤ) 1) (by decide)
  have ho : ({AddCommGrpCat.of ℤ}ᶜ : Set AddCommGrpCat.{0}) ∈ @nhds _ T OMA.zC.pt :=
    (@isOpen_compl_singleton _ T _ _).mem_nhds hne
  obtain ⟨n, hn⟩ := (ht.eventually_mem ho).exists
  exact hn rfl
