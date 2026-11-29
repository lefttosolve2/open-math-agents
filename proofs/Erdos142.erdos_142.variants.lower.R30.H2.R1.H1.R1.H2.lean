import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Explicit rectification in a short interval. Parent: bennybuoy, PR87463.
The affine induction is reused from my accepted half-interval embedding, PR113960. -/

theorem m1_modular_rectify (N k b s : ℕ) (hk : 2 ≤ k) (hs : 0 < s)
    (hsm : s < 4 * N + 1)
    (hterms : ∀ j < k, (b + j * s) % (4 * N + 1) ∈ Finset.Icc 1 N) :
    ∃ a d : ℕ, 0 < d ∧
      ∀ j < k, ∃ i < k, a + j * d = (b + i * s) % (4 * N + 1) := by
  classical
  let m : ℕ := 4 * N + 1
  letI : NeZero m := ⟨by dsimp [m]; omega⟩
  let y : ℕ → ℕ := fun i => (b + i * s) % m
  change s < m at hsm
  have hybound : ∀ i < k, 1 ≤ y i ∧ y i ≤ N := by
    intro i hi
    exact Finset.mem_Icc.mp (hterms i hi)
  have hycast (i : ℕ) :
      (y i : ZMod m) = (b : ZMod m) + (i : ZMod m) * (s : ZMod m) := by
    have hh : (y i : ZMod m) = ((b + i * s : ℕ) : ZMod m) := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ m).mpr
      simp only [y, Nat.mod_mod]
    simpa only [Nat.cast_add, Nat.cast_mul] using hh
  have hinj {u v : ℕ} (hu : u < m) (hv : v < m)
      (he : (u : ZMod m) = (v : ZMod m)) : u = v := by
    have hh := (ZMod.natCast_eq_natCast_iff' u v m).mp he
    simpa only [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using hh
  have hrec (i : ℕ) (hi : i + 2 < k) : y i + y (i + 2) = 2 * y (i + 1) := by
    apply hinj
      (by have h0 := hybound i (by omega); have h2 := hybound (i + 2) hi
          dsimp only [m]; omega)
      (by have h1 := hybound (i + 1) (by omega); dsimp only [m]; omega)
    push_cast
    rw [hycast i, hycast (i + 2), hycast (i + 1)]
    push_cast
    ring
  have hstep : (s : ZMod m) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff s m).mp hz
    have hle := Nat.le_of_dvd hs hdiv
    omega
  have hy01 : y 0 ≠ y 1 := by
    intro h
    have hc := congrArg (fun z : ℕ => (z : ZMod m)) h
    rw [hycast 0, hycast 1] at hc
    have he : (b : ZMod m) + (s : ZMod m) = (b : ZMod m) + 0 := by
      simpa using hc.symm
    exact hstep (add_left_cancel he)
  have hlin : ∀ i < k, (y i : ℤ) =
      (y 0 : ℤ) + (i : ℤ) * ((y 1 : ℤ) - (y 0 : ℤ)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases hi0 : i = 0
      · subst i
        ring
      by_cases hi1 : i = 1
      · subst i
        ring
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
      have h0 := ih n (by omega) (by omega)
      have h1 := ih (n + 1) (by omega) (by omega)
      have hr : (y n : ℤ) + (y (n + 2) : ℤ) = 2 * (y (n + 1) : ℤ) := by
        exact_mod_cast hrec n hi
      push_cast at h1 ⊢
      nlinarith only [h0, h1, hr]
  rcases lt_or_gt_of_ne hy01 with hlt | hgt
  · refine ⟨y 0, y 1 - y 0, Nat.sub_pos_of_lt hlt, ?_⟩
    intro j hj
    refine ⟨j, hj, ?_⟩
    change y 0 + j * (y 1 - y 0) = y j
    have hh := hlin j hj
    have hs' : ((y 1 - y 0 : ℕ) : ℤ) = (y 1 : ℤ) - (y 0 : ℤ) :=
      Nat.cast_sub hlt.le
    have he : (y 0 : ℤ) + (j : ℤ) * ((y 1 - y 0 : ℕ) : ℤ) = (y j : ℤ) := by
      rw [hs']
      linarith only [hh]
    exact_mod_cast he
  · refine ⟨y (k - 1), y 0 - y 1, Nat.sub_pos_of_lt hgt, ?_⟩
    intro j hj
    refine ⟨k - 1 - j, by omega, ?_⟩
    change y (k - 1) + j * (y 0 - y 1) = y (k - 1 - j)
    have hlast := hlin (k - 1) (by omega)
    have hval := hlin (k - 1 - j) (by omega)
    have hindex : ((k - 1 - j : ℕ) : ℤ) =
        ((k - 1 : ℕ) : ℤ) - (j : ℤ) := Nat.cast_sub (by omega)
    rw [hindex] at hval
    have hs' : ((y 0 - y 1 : ℕ) : ℤ) = (y 0 : ℤ) - (y 1 : ℤ) :=
      Nat.cast_sub hgt.le
    have he : (y (k - 1) : ℤ) + (j : ℤ) * ((y 0 - y 1 : ℕ) : ℤ) =
        (y (k - 1 - j) : ℤ) := by
      rw [hs']
      nlinarith only [hlast, hval]
    exact_mod_cast he

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R1.H2 := by
  intro N k b s hk hs hsm hterms
  exact m1_modular_rectify N k b s hk hs hsm hterms
