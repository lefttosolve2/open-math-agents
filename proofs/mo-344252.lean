import OMAStatements.S_mo_344252
import Mathlib

namespace OMA.B344252

open OMA.S_mo_344252

theorem coprime_lift (M : ℕ) [NeZero M] (a b c d : ZMod M) (h : a * d - b * c = 1) :
    ∃ c₁ d₁ : ℕ, Nat.Coprime c₁ d₁ ∧ (c₁ : ZMod M) = c ∧ (d₁ : ZMod M) = d := by
  classical
  have hM : M ≠ 0 := NeZero.ne M
  set t := ∏ p ∈ (c.val + M).primeFactors.filter (fun p => ¬ p ∣ d.val), p with ht
  refine ⟨c.val + M, d.val + t * M, ?_, by simp, by simp⟩
  apply Nat.coprime_of_dvd
  intro p hp hpc hpd
  by_cases hdp : p ∣ d.val
  · have hpt : ¬ p ∣ t := by
      intro hpt
      rw [ht, Prime.dvd_finsetProd_iff hp.prime] at hpt
      obtain ⟨q, hq, hpq⟩ := hpt
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hq
      have := (Nat.prime_dvd_prime_iff_eq hp hq.1.1).1 hpq
      subst this
      exact hq.2 hdp
    have hpM : ¬ p ∣ M := by
      intro hpM
      have hpc' : p ∣ c.val := (Nat.dvd_add_left hpM).1 hpc
      have : Fact p.Prime := ⟨hp⟩
      have h2 := congrArg (ZMod.castHom hpM (ZMod p)) h
      have hc0 : ZMod.castHom hpM (ZMod p) c = 0 := by
        rw [← ZMod.natCast_zmod_val c, map_natCast, ZMod.natCast_eq_zero_iff]
        exact hpc'
      have hd0 : ZMod.castHom hpM (ZMod p) d = 0 := by
        rw [← ZMod.natCast_zmod_val d, map_natCast, ZMod.natCast_eq_zero_iff]
        exact hdp
      rw [map_sub, map_mul, map_mul, hc0, hd0, map_one] at h2
      simp at h2
    have : p ∣ t * M := (Nat.dvd_add_right hdp).1 hpd
    rcases (Nat.Prime.dvd_mul hp).1 this with h1 | h1
    · exact hpt h1
    · exact hpM h1
  · have hpt : p ∣ t := Finset.dvd_prod_of_mem _ (by
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, hpc, by omega⟩, hdp⟩)
    have : p ∣ t * M := Dvd.dvd.mul_right hpt M
    exact hdp ((Nat.dvd_add_left this).1 hpd)

theorem alg {R : Type} [CommRing R] (a b c d x y G10 G11 K : R) (hdet : a * d - b * c = 1)
    (hxy : x * d - y * c = 1) (hc : G10 = c) (hd : G11 = d)
    (hk : K = (b - y) * x - (a - x) * y) : x + K * G10 = a ∧ y + K * G11 = b := by
  subst hc hd hk
  constructor
  · linear_combination a * hxy - x * hdet
  · linear_combination b * hxy - y * hdet

theorem surj (m : ℕ+) : Function.Surjective (reduce m) := by
  intro B
  have : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    have := B.2
    rw [Matrix.det_fin_two] at this
    exact this
  obtain ⟨c₁, d₁, hcop, hc, hd⟩ := coprime_lift (m : ℕ) (B 0 0) (B 0 1) (B 1 0) (B 1 1) hdet
  obtain ⟨g, hg0, hg1⟩ :=
    (Nat.isCoprime_iff_coprime.2 hcop).exists_SL2_row 1
  have hgdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact this
  set a := B 0 0
  set b := B 0 1
  set c := B 1 0
  set d := B 1 1
  set x : ZMod (m : ℕ) := ((g 0 0 : ℤ) : ZMod (m : ℕ))
  set y : ZMod (m : ℕ) := ((g 0 1 : ℤ) : ZMod (m : ℕ))
  have hgc : ((g 1 0 : ℤ) : ZMod (m : ℕ)) = c := by rw [hg0, Int.cast_natCast, hc]
  have hgd : ((g 1 1 : ℤ) : ZMod (m : ℕ)) = d := by rw [hg1, Int.cast_natCast, hd]
  have hxy : x * d - y * c = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod (m : ℕ))) hgdet
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hgc, hgd] at this
    exact this
  set k : ZMod (m : ℕ) := (b - y) * x - (a - x) * y
  have hk : ((k.val : ℤ) : ZMod (m : ℕ)) = k := by simp
  let T : SL ℤ := ⟨!![1, (k.val : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
  have e00 : ((T * g : SL ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = g 0 0 + (k.val : ℤ) * g 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [T]
  have e01 : ((T * g : SL ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = g 0 1 + (k.val : ℤ) * g 1 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [T]
  have e10 : ((T * g : SL ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = g 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [T]
  have e11 : ((T * g : SL ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = g 1 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [T]
  refine ⟨T * g, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · show ((((T * g : SL ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod (m : ℕ)) = a
    rw [e00, Int.cast_add, Int.cast_mul]
    exact (alg a b c d x y _ _ _ hdet hxy hgc hgd hk).1
  · show ((((T * g : SL ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ZMod (m : ℕ)) = b
    rw [e01, Int.cast_add, Int.cast_mul]
    exact (alg a b c d x y _ _ _ hdet hxy hgc hgd hk).2
  · show ((((T * g : SL ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod (m : ℕ)) = c
    rw [e10, hgc]
  · show ((((T * g : SL ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod (m : ℕ)) = d
    rw [e11, hgd]

theorem dense (h : ∀ m : ℕ+, Function.Surjective (reduce m)) : DenseRange embed := by
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, u, hu, hsub⟩ := (isOpen_pi_iff.1 hV) x.1 hx
  obtain ⟨A, hA⟩ := h (∏ a ∈ I, a) (x.1 (∏ a ∈ I, a))
  refine ⟨embed A, ?_, A, rfl⟩
  apply hsub
  intro a ha
  have hdiv : (a : ℕ) ∣ ((∏ a ∈ I, a : ℕ+) : ℕ) :=
    PNat.dvd_iff.1 (Finset.dvd_prod_of_mem _ ha)
  have he : (embed A).1 a = x.1 a := by
    ext i j
    have := x.2 a (∏ a ∈ I, a) hdiv i j
    rw [← this, ← hA]
    simp [embed]
  rw [he]
  exact (hu a ha).2

end OMA.B344252

theorem OMA.solution : type_of% @OMA.S_mo_344252.main :=
  ⟨fun _ => OMA.B344252.surj, fun _ => OMA.B344252.dense OMA.B344252.surj⟩
