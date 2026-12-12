import OMAStatements.S_mo_470479
import Mathlib
-- Credit: @pankajarm

open Polynomial

namespace OMA.X170w2

theorem nodal_part (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ t : K, OMA.S_mo_470479.nodalCubic K (OMA.S_mo_470479.nodalNorm t)) ∧
      (∀ p : K × K, OMA.S_mo_470479.nodalCubic K p → p ≠ (0, 0) →
        ∃! t : K, OMA.S_mo_470479.nodalNorm t = p) ∧
      (∀ t : K, OMA.S_mo_470479.nodalNorm t = (0, 0) ↔ t = 1 ∨ t = -1) ∧
      (1 : K) ≠ -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    simp only [OMA.S_mo_470479.nodalCubic, OMA.S_mo_470479.nodalNorm]
    ring
  · rintro ⟨x, y⟩ hp hne
    simp only [OMA.S_mo_470479.nodalCubic] at hp
    have hx : x ≠ 0 := by
      rintro rfl
      apply hne
      have : y ^ 2 = 0 := by simpa using hp
      have hy : y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      rw [hy]
    have key : (y / x) ^ 2 - 1 = x := by
      field_simp
      linear_combination hp
    refine ⟨y / x, ?_, ?_⟩
    · simp only [OMA.S_mo_470479.nodalNorm, key, Prod.mk.injEq, true_and]
      field_simp
    · intro t ht
      simp only [OMA.S_mo_470479.nodalNorm, Prod.mk.injEq] at ht
      obtain ⟨h1, h2'⟩ := ht
      rw [h1] at h2'
      rw [← h2']
      field_simp
  · intro t
    simp only [OMA.S_mo_470479.nodalNorm, Prod.mk.injEq]
    constructor
    · rintro ⟨h, -⟩
      have : (t - 1) * (t + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    · rintro (rfl | rfl) <;> constructor <;> ring
  · intro h
    apply h2
    linear_combination h

theorem separate_pairs {k B Ω : Type*} [Field k] [Infinite k] [CommRing B] [Field Ω]
    (sB : k →+* B) (sΩ : k →+* Ω) (T : Finset ((B →+* Ω) × (B →+* Ω)))
    (hT : ∀ p ∈ T, p.1 ≠ p.2 ∧ p.1.comp sB = sΩ ∧ p.2.comp sB = sΩ) :
    ∃ b : B, ∀ p ∈ T, p.1 b ≠ p.2 b := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert q T hq ih =>
    obtain ⟨b1, hb1⟩ := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
    obtain ⟨hq1, hq2, hq3⟩ := hT q (Finset.mem_insert_self _ _)
    have : ∃ b2 : B, q.1 b2 ≠ q.2 b2 := by
      by_contra hc
      push Not at hc
      exact hq1 (RingHom.ext hc)
    obtain ⟨b2, hb2⟩ := this
    let bad : Set k := ⋃ p ∈ insert q T,
      {l : k | p.1 (b1 + sB l * b2) = p.2 (b1 + sB l * b2) ∧ p.1 b2 ≠ p.2 b2}
    have hbad : bad.Finite := by
      refine Set.Finite.biUnion (Finset.finite_toSet _) ?_
      intro p hp
      obtain ⟨-, h2, h3⟩ := hT p hp
      apply Set.Subsingleton.finite
      intro l1 hl1 l2 hl2
      obtain ⟨e1, n1⟩ := hl1
      obtain ⟨e2, -⟩ := hl2
      have c1 : ∀ l, p.1 (sB l) = sΩ l := fun l => by rw [← h2]; rfl
      have c2 : ∀ l, p.2 (sB l) = sΩ l := fun l => by rw [← h3]; rfl
      simp only [map_add, map_mul, c1, c2] at e1 e2
      have : (sΩ l1 - sΩ l2) * (p.1 b2 - p.2 b2) = 0 := by
        linear_combination e1 - e2
      rcases mul_eq_zero.mp this with h | h
      · exact sΩ.injective (sub_eq_zero.mp h)
      · exact absurd (sub_eq_zero.mp h) n1
    obtain ⟨l, hl⟩ := hbad.infinite_compl.nonempty
    refine ⟨b1 + sB l * b2, ?_⟩
    intro p hp
    intro e
    by_cases hpb : p.1 b2 = p.2 b2
    · rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hb2 hpb
      · obtain ⟨-, h2, h3⟩ := hT p hp
        have c1 : ∀ l, p.1 (sB l) = sΩ l := fun l => by rw [← h2]; rfl
        have c2 : ∀ l, p.2 (sB l) = sΩ l := fun l => by rw [← h3]; rfl
        simp only [map_add, map_mul, c1, c2, hpb] at e
        exact hb1 p hp' (add_right_cancel e)
    · apply hl
      exact Set.mem_biUnion hp ⟨e, hpb⟩

theorem fiber_part (k A B Ω : Type*) [Field k] [Infinite k] [CommRing A] [CommRing B] [Field Ω]
    (ι : A →+* B) (sB : k →+* B) (sΩ : k →+* Ω) (d : ℕ)
    (hM : OMA.S_mo_470479.SatisfiesMonicBound ι d)
    (S : Finset (B →+* Ω)) (hS1 : ∀ φ ∈ S, φ.comp sB = sΩ)
    (hS2 : ∀ φ ∈ S, ∀ ψ ∈ S, φ.comp ι = ψ.comp ι) : S.card ≤ d := by
  classical
  obtain ⟨b, hb⟩ := separate_pairs sB sΩ S.offDiag (by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    exact ⟨hp.2.2, hS1 _ hp.1, hS1 _ hp.2.1⟩)
  rcases S.eq_empty_or_nonempty with hE | ⟨φ0, hφ0⟩
  · simp [hE]
  obtain ⟨P, hPm, hPd, hPe⟩ := hM b
  let Q : Polynomial Ω := P.map (φ0.comp ι)
  have hQm : Q.Monic := hPm.map _
  have hQ0 : Q ≠ 0 := hQm.ne_zero
  have hroot : ∀ φ ∈ S, φ b ∈ Q.roots.toFinset := by
    intro φ hφ
    rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot, eval_map, hS2 φ0 hφ0 φ hφ,
      ← hom_eval₂, hPe, map_zero]
  have hinj : Set.InjOn (fun φ : B →+* Ω => φ b) S := by
    intro φ hφ ψ hψ e
    by_contra hne
    exact hb (φ, ψ) (Finset.mem_offDiag.mpr ⟨hφ, hψ, hne⟩) e
  calc S.card = (S.image (fun φ : B →+* Ω => φ b)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card (by
        intro x hx
        obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hx
        exact hroot φ hφ)
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := card_roots' Q
    _ ≤ P.natDegree := natDegree_map_le
    _ ≤ d := hPd

theorem root_bound (K : Type*) [Field K] [DecidableEq K] (d : ℕ) (f : Polynomial K)
    (hf : f ≠ 0) (hd : f.natDegree ≤ d) (R : Finset K) (hR : ∀ x ∈ R, f.eval x = 0) :
    R.card ≤ d := by
  calc R.card ≤ f.roots.toFinset.card := Finset.card_le_card (by
        intro x hx
        rw [Multiset.mem_toFinset, mem_roots hf]
        exact hR x hx)
    _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := card_roots' f
    _ ≤ d := hd

theorem split_part (K : Type*) [Field K] [DecidableEq K] (d : ℕ) (c : K) (hc : c ≠ 0)
    (r : Fin d → K) :
    (Finset.univ.image r).card = d ↔
      OMA.S_mo_470479.AreCoprimePoly (OMA.S_mo_470479.splitPoly c r)
        (Polynomial.derivative (OMA.S_mo_470479.splitPoly c r)) := by
  have e1 : (Finset.univ.image r).card = d ↔ Function.Injective r := by
    have := Finset.card_image_iff (s := (Finset.univ : Finset (Fin d))) (f := r)
    rw [Finset.card_univ, Fintype.card_fin, Finset.coe_univ, Set.injOn_univ] at this
    exact this
  have e2 : OMA.S_mo_470479.AreCoprimePoly (OMA.S_mo_470479.splitPoly c r)
      (Polynomial.derivative (OMA.S_mo_470479.splitPoly c r)) ↔
      (OMA.S_mo_470479.splitPoly c r).Separable := Iff.rfl
  rw [e1, e2, OMA.S_mo_470479.splitPoly, ← separable_prod_X_sub_C_iff]
  have hu : IsUnit (C c) := isUnit_C.mpr (Ne.isUnit hc)
  constructor
  · intro h
    exact (separable_C c |>.mpr (Ne.isUnit hc)).mul h
      ⟨C c⁻¹, 0, by rw [zero_mul, add_zero, ← C_mul, inv_mul_cancel₀ hc, C_1]⟩
  · intro h
    exact h.of_mul_right

theorem fermat_part (K : Type*) [Field K] [DecidableEq K] (d : ℕ) (hd : 1 ≤ d)
    (hdK : (d : K) ≠ 0) :
    (∀ (c : K), c ^ d ≠ 1 →
      OMA.S_mo_470479.AreCoprimePoly (OMA.S_mo_470479.fermatSlice d c)
        (Polynomial.derivative (OMA.S_mo_470479.fermatSlice d c)) ∧
      ∀ (u ζ : K), u ^ d = 1 - c ^ d → ζ ^ d = 1 →
        (∀ m : ℕ, 0 < m → m < d → ζ ^ m ≠ 1) →
        (∀ x : K, (OMA.S_mo_470479.fermatSlice d c).eval x = 0 ↔
          ∃ i : Fin d, x = u * ζ ^ (i : ℕ)) ∧
        (Finset.univ.image (fun i : Fin d => u * ζ ^ (i : ℕ))).card = d) ∧
    (2 ≤ d → ∀ (c : K), c ^ d = 1 →
      OMA.S_mo_470479.fermatSlice d c ≠ 0 ∧
        ∀ x : K, (OMA.S_mo_470479.fermatSlice d c).eval x = 0 ↔ x = 0) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    have ha : (1 - c ^ d) ≠ 0 := fun h => hc (by linear_combination -h)
    refine ⟨separable_X_pow_sub_C _ hdK ha, ?_⟩
    intro u ζ hu hζ hprim
    have hP : IsPrimitiveRoot ζ d := IsPrimitiveRoot.mk_of_lt ζ (by omega) hζ hprim
    have hu0 : u ≠ 0 := by
      rintro rfl
      apply ha
      rw [← hu, zero_pow (by omega)]
    refine ⟨?_, ?_⟩
    · intro x
      simp only [OMA.S_mo_470479.fermatSlice, eval_sub, eval_pow, eval_X, eval_C]
      constructor
      · intro hx
        have hxu : (x / u) ^ d = 1 := by
          rw [div_pow, hu, div_eq_one_iff_eq ha]
          exact sub_eq_zero.mp hx
        have hnz : NeZero d := ⟨by omega⟩
        obtain ⟨i, hi, hζi⟩ := hP.eq_pow_of_pow_eq_one hxu
        refine ⟨⟨i, hi⟩, ?_⟩
        simp only
        rw [hζi]
        field_simp
      · rintro ⟨i, rfl⟩
        rw [mul_pow, hu, ← pow_mul, mul_comm (i : ℕ) d, pow_mul, hζ, one_pow, mul_one, sub_self]
    · have := Finset.card_image_iff (s := (Finset.univ : Finset (Fin d)))
        (f := fun i : Fin d => u * ζ ^ (i : ℕ))
      rw [Finset.card_univ, Fintype.card_fin] at this
      rw [this]
      intro i _ j _ e
      simp only at e
      exact Fin.ext (hP.pow_inj i.isLt j.isLt (mul_left_cancel₀ hu0 e))
  · intro hd2 c hc
    simp only [OMA.S_mo_470479.fermatSlice, hc, sub_self, map_zero, sub_zero]
    refine ⟨pow_ne_zero _ X_ne_zero, ?_⟩
    intro x
    simp only [eval_pow, eval_X]
    exact pow_eq_zero_iff (by omega)

end OMA.X170w2

theorem OMA.solution : type_of% @OMA.S_mo_470479.main := by
  refine ⟨fun K _ h2 => OMA.X170w2.nodal_part K h2, ?_, ?_, ?_⟩
  · intro k A B Ω _ _ _ _ _ ι sB sΩ d hM S h1 h2
    exact OMA.X170w2.fiber_part k A B Ω ι sB sΩ d hM S h1 h2
  · intro K _ _ d
    exact ⟨fun f hf hd R hR => OMA.X170w2.root_bound K d f hf hd R hR,
      fun c hc r => OMA.X170w2.split_part K d c hc r⟩
  · intro K _ _ d hd hdK
    exact OMA.X170w2.fermat_part K d hd hdK
