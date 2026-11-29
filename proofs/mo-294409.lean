import OMAStatements.S_mo_294409
import Mathlib

open OMA.S_mo_294409

private theorem tpow_ge {R : Type} [CommRing R] (I : Ideal R) (hI : I ≤ I * I) (α : Ordinal.{0}) :
    I ≤ tpow I α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp only [tpow, Ordinal.limitRecOn_zero]; exact le_top
  | add_one β ih =>
    simp only [tpow, Ordinal.limitRecOn_add_one]
    exact hI.trans (Ideal.mul_mono_right ih)
  | limit β hβ ih =>
    rw [tpow, Ordinal.limitRecOn_limit _ _ _ _ hβ]
    exact le_iInf fun γ => ih γ.1 γ.2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294409.main) := by
  intro h
  let A := AddMonoidAlgebra (ZMod 2) ℚ≥0
  let J : Ideal A := Ideal.span (AddMonoidAlgebra.of' (ZMod 2) ℚ≥0 '' {q | 1 ≤ q})
  let K : Ideal A := Ideal.span (AddMonoidAlgebra.of' (ZMod 2) ℚ≥0 '' {q | 0 < q})
  let I : Ideal (A ⧸ J) := K.map (Ideal.Quotient.mk J)
  have hof : ∀ q : ℚ≥0, AddMonoidAlgebra.of' (ZMod 2) ℚ≥0 q = AddMonoidAlgebra.single q 1 :=
    fun q => rfl
  have hKK : K ≤ K * K := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    have hq' : (0 : ℚ≥0) < q / 2 := by simp at hq ⊢; exact hq
    have hm : AddMonoidAlgebra.of' (ZMod 2) ℚ≥0 (q / 2) ∈ K := Ideal.subset_span ⟨q / 2, hq', rfl⟩
    have := Ideal.mul_mem_mul hm hm
    rw [hof, AddMonoidAlgebra.single_mul_single, add_halves, mul_one] at this
    rw [hof]; exact this
  have hII : I ≤ I * I := by
    rw [← Ideal.map_mul]; exact Ideal.map_mono hKK
  have hjac : I ≤ Ideal.jacobson ⊥ := by
    refine le_trans ?_ Ideal.radical_le_jacobson
    simp only [I, K, Ideal.map_span]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨n, hn⟩ := Archimedean.arch (1 : ℚ≥0) (show (0 : ℚ≥0) < q from hq)
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hof,
      AddMonoidAlgebra.single_pow, one_pow]
    exact Ideal.subset_span ⟨n • q, hn, rfl⟩
  obtain ⟨α, hα⟩ := h (A ⧸ J) I hjac
  have hle := tpow_ge I hII α
  rw [hα] at hle
  have hmem : Ideal.Quotient.mk J (AddMonoidAlgebra.of' (ZMod 2) ℚ≥0 (1 / 2)) ∈ I :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨1 / 2, by norm_num, rfl⟩)
  have h0 := hle hmem
  rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, AddMonoidAlgebra.mem_ideal_span_of'_image] at h0
  have hsupp : (1 / 2 : ℚ≥0) ∈ (AddMonoidAlgebra.of' (ZMod 2) ℚ≥0 (1 / 2)).coeff.support := by
    rw [hof]; simp
  obtain ⟨m', hm', d, hd⟩ := h0 (1 / 2) hsupp
  have h1 : (1 : ℚ≥0) ≤ 1 / 2 := by
    calc (1 : ℚ≥0) ≤ m' := hm'
      _ ≤ d + m' := le_add_self
      _ = 1 / 2 := hd.symm
  have h2 : ((1 : ℚ≥0) : ℚ) ≤ ((1 / 2 : ℚ≥0) : ℚ) := by exact_mod_cast h1
  norm_num at h2
