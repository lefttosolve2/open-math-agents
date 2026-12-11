import OMAStatements.S_mo_163406

namespace OMA.R_mo_163406_R1

open MeasureTheory Set
open scoped Pointwise Topology

/-- A bounded uncountable set whose sum with every compact perfect null set has empty interior. -/
def H1 : Prop :=
  ∃ (A : Set ℝ) (r : ℝ), ¬ A.Countable ∧ A ⊆ Icc (-r) r ∧
    ∀ P : Set ℝ, IsCompact P → Perfect P → volume P = 0 → interior (A + P) = ∅

/-- Every compact null set can be enlarged to a compact null set without isolated points. -/
def H2 : Prop :=
  ∀ K : Set ℝ, IsCompact K → volume K = 0 →
    ∃ P : Set ℝ, K ⊆ P ∧ IsCompact P ∧ Perfect P ∧ volume P = 0

/-- A compact null set whose sum with `A` contains an interval can be periodized to a
closed null set whose sum with `A` is the whole line. -/
theorem periodize (A K : Set ℝ) (hK : IsCompact K) (hnull : volume K = 0)
    (u v : ℝ) (huv : u < v) (hcover : Ioo u v ⊆ A + K) :
    ∃ B : Set ℝ, IsClosed B ∧ volume B = 0 ∧ A + B = univ := by
  let d : ℝ := (v - u) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let T (n : ℤ) : Set ℝ := (fun x : ℝ => x + -((n : ℝ) * d)) ⁻¹' K
  obtain ⟨p, hp⟩ := hK.bddBelow
  obtain ⟨q, hq⟩ := hK.bddAbove
  have hlocal : LocallyFinite T := by
    intro x
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    refine (Set.finite_Icc ⌊(x - 1 - q) / d⌋ ⌊(x + 1 - p) / d⌋).subset ?_
    rintro n ⟨z, hz, hz'⟩
    change z + -((n : ℝ) * d) ∈ K at hz
    have hp' := hp hz
    have hq' := hq hz
    have hlow : (x - 1 - q) / d ≤ (n : ℝ) :=
      (div_le_iff₀ hd).mpr (by linarith [hz'.1])
    have hupp : (n : ℝ) ≤ (x + 1 - p) / d :=
      (le_div_iff₀ hd).mpr (by linarith [hz'.2])
    exact ⟨by exact_mod_cast (Int.floor_le _).trans hlow, Int.le_floor.mpr hupp⟩
  have hclosed : IsClosed (⋃ n, T n) := hlocal.isClosed_iUnion fun n =>
    hK.isClosed.preimage (continuous_id.add continuous_const)
  have hmeasure : volume (⋃ n, T n) = 0 := by
    apply measure_iUnion_null
    intro n
    simpa only [T, measure_preimage_add_right] using hnull
  refine ⟨⋃ n, T n, hclosed, hmeasure, eq_univ_of_forall ?_⟩
  intro x
  let n : ℤ := ⌊(x - u) / d⌋ - 1
  have hn₁ : ((n : ℝ) + 1) * d ≤ x - u := by
    apply (le_div_iff₀ hd).mp
    simpa [n] using Int.floor_le ((x - u) / d)
  have hn₂ : x - u < ((n : ℝ) + 2) * d := by
    apply (div_lt_iff₀ hd).mp
    have heq : (n : ℝ) + 2 = (⌊(x - u) / d⌋ : ℝ) + 1 := by
      dsimp [n]
      push_cast
      ring
    rw [heq]
    exact Int.lt_floor_add_one ((x - u) / d)
  have hy : x - (n : ℝ) * d ∈ Ioo u v :=
    ⟨by nlinarith, by nlinarith [show 2 * d = v - u by dsimp [d]; ring]⟩
  obtain ⟨a, ha, b, hb, heq⟩ := Set.mem_add.mp (hcover hy)
  refine Set.mem_add.mpr ⟨a, ha, b + (n : ℝ) * d, mem_iUnion.mpr ⟨n, ?_⟩, by linarith⟩
  change b + (n : ℝ) * d + -((n : ℝ) * d) ∈ K
  simpa only [add_assoc, add_neg_cancel, add_zero] using hb

/-- Any witness for the original problem has a bounded uncountable subset satisfying the
empty-interior test for every compact null summand, including the perfect ones. -/
theorem compact_test_necessary (h : type_of% @OMA.S_mo_163406.main) : H1 := by
  classical
  obtain ⟨A, hA, hproper⟩ := h
  have hbounded : ∃ n : ℕ, ¬ (A ∩ Icc (-(n : ℝ)) n).Countable := by
    by_contra! heach
    apply hA
    refine (Set.countable_iUnion heach).mono ?_
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge (|x|)
    exact mem_iUnion.mpr ⟨n, hx, abs_le.mp hn⟩
  obtain ⟨n, hn⟩ := hbounded
  let S := A ∩ Icc (-(n : ℝ)) n
  refine ⟨S, n, hn, inter_subset_right, ?_⟩
  intro P hP _ hp
  by_contra hnonempty
  obtain ⟨u, v, huv, hsub⟩ := isOpen_interior.exists_Ioo_subset (nonempty_iff_ne_empty.mpr hnonempty)
  obtain ⟨B, hB, hnull, heq⟩ := periodize S P hP hp u v huv (hsub.trans interior_subset)
  apply hproper B hB hnull
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ S + B := by rw [heq]; exact mem_univ x
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hx
  exact Set.mem_add.mpr ⟨a, ha.1, b, hb, hab⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_163406.main := by
  rintro ⟨A, r, hA, hbound, htest⟩ henlarge
  refine ⟨A, hA, ?_⟩
  intro B hB hnull hcover
  let K := B ∩ Icc (-r) (1 + r)
  have hK : IsCompact K := isCompact_Icc.inter_left hB
  have hKnull : volume K = 0 := measure_mono_null inter_subset_left hnull
  obtain ⟨P, hKP, hP, hperfect, hPnull⟩ := henlarge K hK hKnull
  have hlocal : Ioo (0 : ℝ) 1 ⊆ A + P := by
    intro x hx
    have hx' : x ∈ A + B := by rw [hcover]; exact mem_univ x
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hx'
    obtain ⟨hlo, hhi⟩ := hbound ha
    exact Set.mem_add.mpr
      ⟨a, ha, b, hKP ⟨hb, by constructor <;> linarith [hx.1, hx.2]⟩, hab⟩
  have hmid : (1 / 2 : ℝ) ∈ interior (A + P) :=
    interior_maximal hlocal isOpen_Ioo (by norm_num)
  rw [htest P hP hperfect hPnull] at hmid
  exact hmid

end OMA.R_mo_163406_R1
