import OMAStatements.S_mo_186199
import Mathlib

open OMA.S_mo_186199

/- TRUE. Normalise a good coordinate t by subtracting its minimum m: t i - m is at most
d i j0 at most bound d (j0 a place of the minimum), the result is good and has a zero entry, and
it only depends on the shift class (shifted vectors have shifted minima). Two vectors with the same
normalisation differ by the integer constant m t - m u, and an admissible board is its own
normalisation. So normalisation is a bijection from the classes to the admissible boards. -/

lemma hv_min_le {n : ℕ} (t : I n → ℕ) (i : I n) :
    Finset.univ.inf' Finset.univ_nonempty t ≤ t i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma hv_min_eq {n : ℕ} (t : I n → ℕ) : ∃ j, Finset.univ.inf' Finset.univ_nonempty t = t j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty t
  exact ⟨j, hj⟩

lemma hv_d_le {n : ℕ} (d : I n → I n → ℕ) (i j : I n) : d i j ≤ bound d := by
  unfold bound
  exact Finset.le_sup (f := fun p : I n × I n => d p.1 p.2) (Finset.mem_univ (i, j))

theorem OMA.solution : type_of% @OMA.S_mo_186199.main := by
  intro n d _ _ _
  classical
  let mn : (I n → ℕ) → ℕ := fun t => Finset.univ.inf' Finset.univ_nonempty t
  have hlt : ∀ t : GoodCoord d, ∀ i, t.1 i - mn t.1 < bound d + 1 := by
    intro t i
    obtain ⟨j, hj⟩ := hv_min_eq t.1
    have h1 := (t.2 i j).1
    have h2 := hv_d_le d i j
    simp only [mn] at hj ⊢
    omega
  let nm : GoodCoord d → Board d := fun t i => ⟨t.1 i - mn t.1, hlt t i⟩
  have hadm : ∀ t : GoodCoord d, Admissible d (nm t) := by
    intro t
    refine ⟨fun i j => ?_, ?_⟩
    · have h1 := t.2 i j
      have hi := hv_min_le t.1 i
      have hj := hv_min_le t.1 j
      simp only [nm, mn] at hi hj ⊢
      omega
    · obtain ⟨j, hj⟩ := hv_min_eq t.1
      exact ⟨j, by simp only [nm, mn] at hj ⊢; omega⟩
  have hwd : ∀ t u : GoodCoord d, (shiftSetoid d).r t u → nm t = nm u := by
    intro t u ⟨c, hc⟩
    funext i
    apply Fin.ext
    obtain ⟨jt, hjt⟩ := hv_min_eq t.1
    obtain ⟨ju, hju⟩ := hv_min_eq u.1
    have a1 := hv_min_le t.1 ju
    have a2 := hv_min_le u.1 jt
    have a3 := hv_min_le t.1 i
    have a4 := hv_min_le u.1 i
    have c1 := hc i
    have c2 := hc jt
    have c3 := hc ju
    simp only [nm, mn] at hjt hju a1 a2 a3 a4 ⊢
    omega
  let f : Quotient (shiftSetoid d) → {v : Board d // Admissible d v} :=
    Quotient.lift (fun t => ⟨nm t, hadm t⟩) (fun t u h => Subtype.ext (hwd t u h))
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn with
      | h t =>
      induction y using Quotient.inductionOn with
      | h u =>
      apply Quotient.sound
      have h := congrArg Subtype.val hxy
      simp only [f, Quotient.lift_mk] at h
      refine ⟨(mn t.1 : ℤ) - mn u.1, fun i => ?_⟩
      have h1 := congrArg Fin.val (congrFun h i)
      have a3 := hv_min_le t.1 i
      have a4 := hv_min_le u.1 i
      simp only [nm, mn] at h1 a3 a4 ⊢
      omega
    · intro v
      refine ⟨Quotient.mk _ ⟨fun i => (v.1 i).val, v.2.1⟩, ?_⟩
      apply Subtype.ext
      simp only [f, Quotient.lift_mk]
      funext i
      apply Fin.ext
      obtain ⟨j, hj⟩ := v.2.2
      have a := hv_min_le (fun i => (v.1 i).val) j
      simp only [nm, mn] at a ⊢
      omega
  rw [Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold answer
  rfl
