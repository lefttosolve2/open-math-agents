import OMAStatements.S_mo_297680
import Mathlib
open Polynomial
namespace OMA.S_mo_297680

noncomputable abbrev BB := HahnSeries ℚ≥0 ℤ

noncomputable def gg (n : ℕ) : ℤ[X] →+* BB :=
  Polynomial.eval₂RingHom (Int.castRingHom BB) (HahnSeries.single ((1/2 : ℚ≥0)^n) (1:ℤ))

noncomputable def ff : ℤ[X] →+* ℤ[X] := (Polynomial.expand ℤ 2).toRingHom

lemma rr (n : ℕ) : (1/2:ℚ≥0)^(n+1) + (1/2)^(n+1) = (1/2)^n := by
  have h : (1/2:ℚ≥0) * 2 = 1 := by norm_num
  calc (1/2:ℚ≥0)^(n+1) + (1/2)^(n+1) = (1/2)^(n+1) * 2 := (mul_two _).symm
    _ = (1/2)^n * ((1/2) * 2) := by rw [pow_succ, mul_assoc]
    _ = (1/2)^n := by rw [h, mul_one]

lemma gg_ff (n : ℕ) (p : ℤ[X]) : gg (n+1) (ff p) = gg n p := by
  have : (gg (n+1)).comp ff = gg n := by
    apply Polynomial.ringHom_ext
    · intro a; simp [gg, ff]
    · simp [gg, ff, pow_two, HahnSeries.single_mul_single]
      congr 1
      have h : (2:ℚ≥0) ≠ 0 := by norm_num
      rw [pow_succ]
      field_simp
      ring
  exact congrArg (fun h => h p) this

lemma gg_ffpow (i k : ℕ) (p : ℤ[X]) : gg (i+k) ((ff ^ k) p) = gg i p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ← Nat.add_assoc, gg_ff, ih]

lemma sup_add {a b : BB} {q : ℚ≥0} (hq : q ∈ (a+b).support) : q ∈ a.support ∨ q ∈ b.support := by
  by_contra h
  push_neg at h
  simp [HahnSeries.mem_support] at h hq
  simp_all

lemma sup_mul {a b : BB} {q : ℚ≥0} (hq : q ∈ (a*b).support) :
    ∃ x ∈ a.support, ∃ y ∈ b.support, x + y = q := by
  rw [HahnSeries.mem_support, HahnSeries.coeff_mul] at hq
  obtain ⟨⟨x, y⟩, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  rw [Finset.mem_addAntidiagonal] at hxy
  exact ⟨x, hxy.1, y, hxy.2.1, hxy.2.2⟩

def KK (c : ℚ≥0) : Ideal BB where
  carrier := {b | ∀ q ∈ b.support, c ≤ q}
  add_mem' := by
    intro a b ha hb q hq
    rcases sup_add hq with h | h
    · exact ha q h
    · exact hb q h
  zero_mem' := by intro q hq; simp at hq
  smul_mem' := by
    intro a b hb q hq
    rw [smul_eq_mul] at hq
    obtain ⟨x, hx, y, hy, rfl⟩ := sup_mul hq
    exact (hb y hy).trans (le_add_self)

def SS : Subring BB where
  carrier := {b | ∀ q ∈ b.support, ∃ m : ℕ, q = m}
  add_mem' := by
    intro a b ha hb q hq
    rcases sup_add hq with h | h
    · exact ha q h
    · exact hb q h
  zero_mem' := by intro q hq; simp at hq
  mul_mem' := by
    intro a b ha hb q hq
    obtain ⟨x, hx, y, hy, rfl⟩ := sup_mul hq
    obtain ⟨m, rfl⟩ := ha x hx
    obtain ⟨k, rfl⟩ := hb y hy
    exact ⟨m + k, by push_cast; rfl⟩
  one_mem' := by
    intro q hq
    have : q ∈ (HahnSeries.single (0:ℚ≥0) (1:ℤ)).support := hq
    rw [HahnSeries.support_single_of_ne one_ne_zero] at this
    simp at this
    exact ⟨0, by simp [this]⟩
  neg_mem' := by
    intro a ha q hq
    exact ha q (by simpa using hq)

lemma gg_mem (p : ℤ[X]) : gg 0 p ∈ SS := by
  have hX : (HahnSeries.single ((1/2 : ℚ≥0)^0) (1:ℤ)) ∈ SS := by
    intro q hq
    rw [HahnSeries.support_single_of_ne one_ne_zero] at hq
    simp at hq
    exact ⟨1, by simp [hq]⟩
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a
    have : gg 0 (C a) = (a : BB) := by simp [gg]
    rw [this]; exact intCast_mem SS a
  · intro p q hp hq
    rw [map_add]; exact SS.add_mem hp hq
  · intro n a h
    rw [show C a * X ^ (n+1) = C a * X^n * X by ring, map_mul]
    refine SS.mul_mem h ?_
    simpa [gg] using hX

theorem disproof : ¬ (type_of% @main) := by
  intro h
  obtain ⟨I₀, hI⟩ := h (ℤ[X]) ff (Ideal.span {Ring.DirectLimit.of _ (trans ℤ[X] ff) 1 X})
  let φ := Ring.DirectLimit.lift (fun _ : ℕ => ℤ[X]) (trans ℤ[X] ff) BB gg
    (by
      intro i j hij x
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      simp only [trans, Nat.add_sub_cancel_left]
      exact gg_ffpow i k x)
  have hφ : ∀ n x, φ (Ring.DirectLimit.of _ (trans ℤ[X] ff) n x) = gg n x := by
    intro n x; exact Ring.DirectLimit.lift_of _ _ _ _ _
  have key : ∀ n a, Ring.DirectLimit.of _ (trans ℤ[X] ff) n (⇑(ff ^ n) a)
      = Ring.DirectLimit.of _ (trans ℤ[X] ff) 0 a := by
    intro n a
    have := Ring.DirectLimit.of_f (G := fun _ : ℕ => ℤ[X]) (f := trans ℤ[X] ff) (Nat.zero_le n) a
    simpa [trans] using this
  have h1 : Ring.DirectLimit.of _ (trans ℤ[X] ff) 1 X ∈ Ideal.span (⋃ n : ℕ, Ring.DirectLimit.of _ (trans ℤ[X] ff) n '' (⇑(ff ^ n) '' (I₀ : Set ℤ[X]))) := by
    rw [← hI]; exact Ideal.subset_span rfl
  have hhalf : Ideal.span {Ring.DirectLimit.of _ (trans ℤ[X] ff) 1 X} ≤ Ideal.comap φ (KK (1/2)) := by
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    show φ _ ∈ KK (1/2)
    rw [hφ]
    intro q hq
    have : q ∈ (HahnSeries.single ((1/2 : ℚ≥0)^1) (1:ℤ)).support := by
      simpa [gg] using hq
    rw [HahnSeries.support_single_of_ne one_ne_zero] at this
    simp at this
    simp [this]
  have hK : Ideal.span (⋃ n : ℕ, Ring.DirectLimit.of _ (trans ℤ[X] ff) n '' (⇑(ff ^ n) '' (I₀ : Set ℤ[X]))) ≤ Ideal.comap φ (KK 1) := by
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨n, y, ⟨a, ha, rfl⟩, rfl⟩ := hx
    show φ _ ∈ KK 1
    have hmem : Ring.DirectLimit.of _ (trans ℤ[X] ff) 0 a ∈ Ideal.span {Ring.DirectLimit.of _ (trans ℤ[X] ff) 1 X} := by
      rw [hI, ← key n a]
      exact Ideal.subset_span (Set.mem_iUnion.2 ⟨n, ⟨_, ⟨a, ha, rfl⟩, rfl⟩⟩)
    have h2 := hhalf hmem
    rw [Ideal.mem_comap, hφ] at h2
    rw [key, hφ]
    intro q hq
    obtain ⟨m, rfl⟩ := gg_mem a q hq
    have := h2 _ hq
    by_cases hm : m = 0
    · subst hm; simp at this
    · have : (1:ℚ≥0) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
      exact this
  have h3 := hK h1
  rw [Ideal.mem_comap, hφ] at h3
  have h4 : ((1/2:ℚ≥0)^1) ∈ (gg 1 X).support := by
    have : gg 1 X = HahnSeries.single ((1/2:ℚ≥0)^1) (1:ℤ) := by simp [gg]
    rw [this, HahnSeries.support_single_of_ne one_ne_zero]
    exact Set.mem_singleton _
  have h5 := h3 _ h4
  have h6 : ((1:ℚ≥0):ℚ) ≤ (((1/2:ℚ≥0)^1 : ℚ≥0) : ℚ) := NNRat.coe_le_coe.2 h5
  push_cast at h6
  norm_num at h6

end OMA.S_mo_297680
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297680.main) := OMA.S_mo_297680.disproof
