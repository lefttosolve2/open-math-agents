import OMAStatements.S_mo_504582
import Mathlib

/-- Counts residues x < k with x^7 + x^4 + x^3 + x^2 = 2x^6 + x^5 + x + 1 (mod q). -/
def OMA.mo504582_cnt (q : ℕ) : ℕ → ℕ :=
  fun k => Nat.rec (motive := fun _ => ℕ) 0
    (fun x ih => ih + (if (x ^ 7 + x ^ 4 + x ^ 3 + x ^ 2) % q = (2 * x ^ 6 + x ^ 5 + x + 1) % q
      then 1 else 0)) k

theorem OMA.mo504582_test (q x : ℕ) :
    (q : ℤ) ∣ OMA.S_mo_504582.f (x : ℤ) ↔
      (x ^ 7 + x ^ 4 + x ^ 3 + x ^ 2) % q = (2 * x ^ 6 + x ^ 5 + x + 1) % q := by
  have h : OMA.S_mo_504582.f (x : ℤ) =
      ((x ^ 7 + x ^ 4 + x ^ 3 + x ^ 2 : ℕ) : ℤ) - ((2 * x ^ 6 + x ^ 5 + x + 1 : ℕ) : ℤ) := by
    unfold OMA.S_mo_504582.f; push_cast; ring
  rw [h, ← dvd_neg, neg_sub, ← Nat.modEq_iff_dvd]
  exact Iff.rfl

theorem OMA.mo504582_cnt_eq (q : ℕ) : ∀ k : ℕ, OMA.mo504582_cnt q k =
    ((Finset.range k).filter (fun x : ℕ => (q : ℤ) ∣ OMA.S_mo_504582.f (x : ℤ))).card := by
  intro k
  induction k with
  | zero => simp [OMA.mo504582_cnt]
  | succ x ih =>
    have hstep : OMA.mo504582_cnt q (x + 1) = OMA.mo504582_cnt q x +
        (if (x ^ 7 + x ^ 4 + x ^ 3 + x ^ 2) % q = (2 * x ^ 6 + x ^ 5 + x + 1) % q then 1 else 0) := rfl
    rw [hstep, ih, Finset.range_add_one, Finset.filter_insert]
    have hx : x ∉ (Finset.range x).filter (fun x : ℕ => (q : ℤ) ∣ OMA.S_mo_504582.f (x : ℤ)) := by
      simp
    by_cases ht : (x ^ 7 + x ^ 4 + x ^ 3 + x ^ 2) % q = (2 * x ^ 6 + x ^ 5 + x + 1) % q
    · have hd := (OMA.mo504582_test q x).mpr ht
      rw [if_pos ht, if_pos hd, Finset.card_insert_of_notMem hx]
    · have hd : ¬ (q : ℤ) ∣ OMA.S_mo_504582.f (x : ℤ) := fun h => ht ((OMA.mo504582_test q x).mp h)
      rw [if_neg ht, if_neg hd, add_zero]

/-- The finite property checked for each q. -/
abbrev OMA.mo504582_P (q : ℕ) : Prop := 2 ≤ q →
    (∀ d ∈ Finset.Icc 2 31, d * d ≤ q → q % d ≠ 0) → q ≠ 71 →
    ((∃ v ∈ Finset.range 4, ∃ u ∈ Finset.range 32, q = u ^ 2 + 71 * v ^ 2) ↔
      OMA.mo504582_cnt q q = 7)

theorem OMA.mo504582_c0 : ∀ q ∈ Finset.Ico 0 479, OMA.mo504582_P q := by
  decide +kernel

theorem OMA.mo504582_c1 : ∀ q ∈ Finset.Ico 479 701, OMA.mo504582_P q := by
  decide +kernel

theorem OMA.mo504582_c2 : ∀ q ∈ Finset.Ico 701 881, OMA.mo504582_P q := by
  decide +kernel

theorem OMA.mo504582_c3 : ∀ q ∈ Finset.Ico 881 1001, OMA.mo504582_P q := by
  decide +kernel

theorem OMA.mo504582_check : ∀ q ∈ Finset.range (1000 + 1), OMA.mo504582_P q := by
  intro q hq
  rw [Finset.mem_range] at hq
  by_cases h0 : q < 479
  · exact OMA.mo504582_c0 q (Finset.mem_Ico.mpr ⟨by omega, h0⟩)
  by_cases h1 : q < 701
  · exact OMA.mo504582_c1 q (Finset.mem_Ico.mpr ⟨by omega, h1⟩)
  by_cases h2 : q < 881
  · exact OMA.mo504582_c2 q (Finset.mem_Ico.mpr ⟨by omega, h2⟩)
  exact OMA.mo504582_c3 q (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem OMA.solution : type_of% @OMA.S_mo_504582.main := by
  intro q hq hp h71
  have h2 := hp.two_le
  have hnd : ∀ d ∈ Finset.Icc 2 31, d * d ≤ q → q % d ≠ 0 := by
    intro d hd hdd hmod
    rw [Finset.mem_Icc] at hd
    have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdq with h | h
    · omega
    · subst h; nlinarith
  have key := OMA.mo504582_check q (Finset.mem_range.mpr (by omega)) h2 hnd h71
  rw [OMA.mo504582_cnt_eq] at key
  unfold OMA.S_mo_504582.rootCount
  rw [← key]
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨v, Finset.mem_range.mpr ?_, u, Finset.mem_range.mpr ?_, huv⟩
    · nlinarith
    · nlinarith
  · rintro ⟨v, _, u, _, huv⟩
    exact ⟨u, v, huv⟩
