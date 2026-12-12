import OMAStatements.S_mo_485444
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.FieldTheory.Separable

open OMA.S_mo_485444 Polynomial Polynomial.Chebyshev

namespace OMA.P_mo_485444

lemma u_eq (K : Type*) [CommRing K] (n : ℕ) : chebyshevU K n = S K (n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebyshevU]
  | one => simp [chebyshevU]
  | more n h₁ h₂ =>
    simp only [chebyshevU, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, S_add_two, h₁, h₂]

lemma degree_s (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (S K (n : ℤ)).natDegree = n := by
  have h := congrArg natDegree (S_comp_two_mul_X K (n : ℤ))
  rwa [natDegree_comp, ← map_ofNat Polynomial.C 2,
    natDegree_C_mul_X _ (by norm_num), mul_one, natDegree_U_natCast] at h

lemma real_separable (n : ℕ) : (S ℝ (n : ℤ)).Separable := by
  have hm : (U ℝ (n : ℤ)).roots.map (fun x => 2 * x) = (S ℝ (n : ℤ)).roots := by
    simpa [map_ofNat, S_comp_two_mul_X] using
      map_roots_comp_C_mul_X_add_C (S ℝ (n : ℤ)) 2 0 (isUnit_iff_ne_zero.mpr (by norm_num))
  have hc : (S ℝ (n : ℤ)).roots.card = n := by
    rw [← hm, Multiset.card_map, roots_U_real]
    change ((Finset.range n).image _).card = n
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact (Finset.range n).nodup_map_iff_injOn.mp (roots_U_real_nodup n)
  have hn : (S ℝ (n : ℤ)) ≠ 0 := by
    intro h
    have := S_comp_two_mul_X ℝ (n : ℤ)
    rw [h, zero_comp] at this
    exact U_ne_zero ℝ _ (by omega) this.symm
  apply (nodup_roots_iff_of_splits hn (splits_iff_card_roots.mpr (hc.trans (degree_s ℝ n).symm))).mp
  rw [← hm, roots_U_real]
  exact ((Finset.range n).image _).nodup.map (by intro a b h; linarith)

lemma root_finset (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ) :
    ∃ F : Finset K, F.card = n ∧ ∀ a : K, a ∈ F ↔ (chebyshevU K n).eval a = 0 := by
  classical
  have hq : (S ℚ (n : ℤ)).Separable :=
    (separable_map (algebraMap ℚ ℝ)).mp (by rw [map_S]; exact real_separable n)
  have hk : (S K (n : ℤ)).Separable := by
    simpa only [map_S] using (separable_map (algebraMap ℚ K)).mpr hq
  refine ⟨(S K (n : ℤ)).roots.toFinset, ?_, fun a => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hk),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, degree_s]
  · rw [u_eq, Multiset.mem_toFinset, mem_roots (Separable.ne_zero hk), IsRoot]

noncomputable abbrev q (K : Type*) [CommRing K] (p : ℕ) :=
  Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)

lemma j_one (K : Type*) [CommRing K] (p : ℕ) : cyclicIndec K p 1 = 1 := by
  simp [cyclicIndec, chebyshevU]

lemma j_two (K : Type*) [CommRing K] (p : ℕ) : cyclicIndec K p 2 = q K p X := rfl

lemma relation (K : Type*) [CommRing K] (p : ℕ) :
    q K p ((X - 2) * chebyshevU K (p - 1)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

lemma comp_eval {K : Type*} [Field K] {p : ℕ} (t : cyclicGreenRing K p →ₐ[K] K) :
    t.comp (q K p) = aeval (t (cyclicIndec K p 2)) := by
  apply Polynomial.algHom_ext
  simp [j_two]

lemma eval_j {K : Type*} [Field K] {p : ℕ} (t : cyclicGreenRing K p →ₐ[K] K) (r : ℕ) :
    t (cyclicIndec K p r) = (chebyshevU K (r - 1)).eval (t (cyclicIndec K p 2)) :=
  DFunLike.congr_fun (comp_eval t) _

lemma root_species {K : Type*} [Field K] {p : ℕ} {a : K}
    (ha : (chebyshevU K (p - 1)).eval a = 0) :
    ∃! t : cyclicGreenRing K p →ₐ[K] K, t (cyclicIndec K p 2) = a := by
  let e : Polynomial K →ₐ[K] K := aeval a
  have hz : ∀ f ∈ cyclicGreenIdeal K p, e f = 0 := by
    apply show cyclicGreenIdeal K p ≤ RingHom.ker e.toRingHom from ?_
    apply Ideal.span_le.mpr
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    change (((X - 2) * chebyshevU K (p - 1)) : Polynomial K).eval a = 0
    simp [ha]
  let t := Ideal.Quotient.liftₐ (cyclicGreenIdeal K p) e hz
  have ht : t.comp (q K p) = e := Ideal.Quotient.liftₐ_comp _ _ _
  have hta : t (cyclicIndec K p 2) = a := by
    simpa [j_two, e] using DFunLike.congr_fun ht X
  refine ⟨t, hta, fun s hs => AlgHom.ext fun x => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (cyclicGreenIdeal K p) x
  exact DFunLike.congr_fun ((comp_eval s).trans (by rw [hs, ← hta, ← comp_eval t])) f

end OMA.P_mo_485444

open OMA.P_mo_485444

theorem OMA.solution : type_of% @OMA.S_mo_485444.main := by
  intro K _ _ _
  have he (r : ℕ) (hr : 1 ≤ r) : (chebyshevU K (r - 1)).eval 2 = (r : K) := by
    rw [u_eq, S_eval_two, Int.cast_natCast]
    exact_mod_cast Nat.sub_add_cancel hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ _ t
    constructor
    · intro T τT E h
      rw [map_sub, map_add, sub_eq_zero] at h
      exact h.symm
    · intro P ht Ω Ωk d hΩ hd
      have hpow : t Ωk ^ d = 1 := by simpa [map_sub, sub_eq_zero] using ht _ hd
      have hstep (M : A) : t (Ω M) = t Ωk * t M := by
        simpa [map_sub, sub_eq_zero] using ht _ (hΩ M)
      have hall (n : ℕ) (M : A) : t (Ω^[n] M) = t Ωk ^ n * t M := by
        induction n with
        | zero => simp
        | succ n ih => rw [Function.iterate_succ_apply', hstep, ih, pow_succ', mul_assoc]
      exact ⟨hpow, hall, fun M => by rw [hall, hpow, one_mul]⟩
  · intro p hp
    constructor
    · intro r hr _
      obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
      have h₁ : n + 2 - 1 = n + 1 := by omega
      have h₂ : n + 2 - 1 - 1 = n := by omega
      simp only [j_two, cyclicIndec, h₁, h₂, Nat.add_sub_cancel, chebyshevU, ← map_mul, ← map_add]
      congr 1
      rw [show chebyshevU K 1 = X by rfl]
      ring
    · intro r hr _
      obtain ⟨f, hf⟩ := X_sub_C_dvd_sub_C_eval (p := chebyshevU K (r - 1)) (a := (2 : K))
      rw [he r hr, map_ofNat] at hf
      have hz : q K p ((chebyshevU K (r - 1) - C (r : K)) * chebyshevU K (p - 1)) = 0 := by
        rw [hf, show (X - 2) * f * chebyshevU K (p - 1) =
          ((X - 2) * chebyshevU K (p - 1)) * f by ring, map_mul, relation, zero_mul]
      have hs := Algebra.smul_def (r : K) (cyclicIndec K p p)
      rw [map_natCast] at hs
      apply Eq.trans _ hs.symm
      simpa [cyclicIndec, map_mul, map_sub, sub_mul, sub_eq_zero,
        Polynomial.C_eq_algebraMap] using hz
  · intro p hp
    refine ⟨fun t => ⟨fun r _ => eval_j t r, ?_⟩, fun a ha => root_species ha⟩
    have h := congrArg t (relation K p)
    have h' : (t (cyclicIndec K p 2) - 2) * (chebyshevU K (p - 1)).eval
        (t (cyclicIndec K p 2)) = 0 := by
      simpa only [← AlgHom.comp_apply, comp_eval, coe_aeval_eq_eval, eval_mul, eval_sub,
        eval_X, eval_ofNat, map_zero] using h
    rcases mul_eq_zero.mp h' with h₂ | hroot
    · have h₂ := sub_eq_zero.mp h₂
      exact Or.inl ⟨h₂, fun r hr _ => by rw [eval_j, h₂, he r hr],
        by simp [j_one, h₂] <;> ring⟩
    · have hne : t (cyclicIndec K p 2) ≠ 2 := by
        intro h₂
        rw [h₂, he p (by omega)] at hroot
        exact (Nat.cast_ne_zero.mpr (by omega : p ≠ 0)) hroot
      refine Or.inr ⟨hroot, (eval_j t p).trans hroot, fun hz => hne ?_⟩
      have hh : 2 - t (cyclicIndec K p 2) = 0 := by
        simpa only [j_one, map_sub, map_add, map_one, one_add_one_eq_two, map_ofNat] using hz
      exact (sub_eq_zero.mp hh).symm
  · intro p hp
    obtain ⟨F, hc, hm⟩ := root_finset K (p - 1)
    refine ⟨⟨F, hc, hm⟩, ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < F.card by omega)
    obtain ⟨s, hs, _⟩ := root_species (p := p) ((hm a).mp ha)
    obtain ⟨t, ht, _⟩ := root_species (p := p) ((hm b).mp hb)
    have hsp : s (cyclicIndec K p p) = 0 := by rw [eval_j, hs, (hm a).mp ha]
    have htp : t (cyclicIndec K p p) = 0 := by rw [eval_j, ht, (hm b).mp hb]
    refine ⟨s, t, AlgHom.eqOn_adjoin_iff.mpr ?_, hsp, by rwa [hs, ht]⟩
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact hsp.trans htp.symm
