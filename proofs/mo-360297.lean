import OMAStatements.S_mo_360297
import Mathlib

open OMA.S_mo_360297

private def base : Fin 16 → Bool := fun x => decide (x = 0)

private def flipAt (i : Fin 16) : Fin 16 → Bool :=
  fun x => if x = i then !(base x) else base x

private theorem baseScore : walshNumerator (n := 4) base = 44 := by decide

private theorem flipScore (i : Fin 16) : walshNumerator (n := 4) (flipAt i) ≤ 44 := by
  fin_cases i <;> decide

private theorem noIncrease (g : Fin 16 → Bool) (hg : hamming (n := 4) base g ≤ 1) :
    walshNumerator (n := 4) g ≤ 44 := by
  classical
  let s := Finset.univ.filter fun x => base x ≠ g x
  change s.card ≤ 1 at hg
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    have only (x : Fin 16) (hx : x ∈ s) : x = i :=
      Finset.card_le_one.mp hg x hx i hi
    have hgi : g = flipAt i := by
      funext x
      by_cases hxi : x = i
      · subst x
        have hn : base i ≠ g i := (Finset.mem_filter.mp hi).2
        simp only [flipAt]
        cases h : base i <;> cases h' : g i <;> simp_all
      · have hn : ¬ base x ≠ g x :=
          fun h => hxi (only x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        exact (not_ne_iff.mp hn).symm.trans (if_neg hxi).symm
    rw [hgi]
    exact flipScore i
  · have hgb : g = base := by
      funext x
      exact (not_ne_iff.mp (fun h =>
        hs ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)).symm
    rw [hgb, baseScore]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360297.main) := by
  rintro ⟨c, hc, h⟩
  have hroot : Real.sqrt (↑(2 ^ 4 : ℕ)) = 4 := by norm_num
  have hbase : walshNorm (n := 4) base = (11 / 16 : ℝ) * Real.sqrt (↑(2 ^ 4 : ℕ)) := by
    rw [hroot]
    norm_num [walshNorm, baseScore]
  obtain ⟨g, hd, hg⟩ := h 4 base (11 / 16) (1 / 16) hbase (by norm_num) (by norm_num)
  have hd' : hamming (n := 4) base g ≤ 1 := by
    norm_num at hd
    exact_mod_cast hd
  have hscore : (walshNumerator (n := 4) g : ℝ) ≤ 44 := by exact_mod_cast noIncrease g hd'
  rw [hbase, hroot] at hg
  norm_num [walshNorm] at hg
  linarith
