import OMAStatements.S_mo_455499

open OMA.S_mo_455499 LieModule

namespace OMA.P_mo_455499

variable {K L V : Type} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- A subspace stable under `x` is stable under every power of `toEnd x`. -/
lemma pow_mem_of_stable (U : Submodule K V) (x : L) (hU : ∀ u ∈ U, ⁅x, u⁆ ∈ U) (m : ℕ) :
    ∀ u ∈ U, ((toEnd K L V x) ^ m) u ∈ U := by
  induction m with
  | zero => intro u hu; simpa using hu
  | succ m ih =>
    intro u hu
    rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
    exact hU _ (ih u hu)

/-- `e^(j+1)` kills `f^j • v` for a primitive vector `v`. -/
lemma e_pow_succ_f_pow {h e f : L} {t : IsSl2Triple h e f} {v : V} {μ : K}
    (P : t.HasPrimitiveVectorWith v μ) (j : ℕ) :
    ((toEnd K L V e) ^ (j + 1)) (((toEnd K L V f) ^ j) v) = 0 := by
  induction j with
  | zero => simpa using P.lie_e
  | succ j ih =>
    rw [pow_succ (toEnd K L V e) (j + 1), Module.End.mul_apply, toEnd_apply_apply,
      P.lie_e_pow_succ_toEnd_f, map_smul, ih, smul_zero]

/-- `e^m (f^m • v)` is an explicit multiple of `v`. -/
lemma e_pow_f_pow {h e f : L} {t : IsSl2Triple h e f} {v : V} {μ : K}
    (P : t.HasPrimitiveVectorWith v μ) (m : ℕ) :
    ((toEnd K L V e) ^ m) (((toEnd K L V f) ^ m) v) =
      (∏ k ∈ Finset.range m, (((k : K) + 1) * (μ - k))) • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (toEnd K L V e) m, Module.End.mul_apply, toEnd_apply_apply,
      P.lie_e_pow_succ_toEnd_f, map_smul, ih, smul_smul, Finset.prod_range_succ]
    congr 1
    ring

end OMA.P_mo_455499

open OMA.P_mo_455499

theorem OMA.solution : type_of% @OMA.S_mo_455499.main := by
  intro K _ _ L _ _ V _ _ _ _ _ h e f t v μ hv he hh
  have P : t.HasPrimitiveVectorWith v μ := ⟨hv, hh, he⟩
  obtain ⟨n, hn⟩ := P.exists_nat
  have hψzero : ∀ k, n < k → ((toEnd K L V f) ^ k) v = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + (n + 1) := ⟨k - (n + 1), by omega⟩
    rw [pow_add, Module.End.mul_apply, P.pow_toEnd_f_eq_zero_of_eq_nat hn, map_zero]
  -- the span of the `f^k • v` is stable under `h`, `e`, `f`
  have hstab : ∀ x ∈ ({h, e, f} : Set L), ∀ w ∈ fOrbitSpan K L V f v,
      ⁅x, w⁆ ∈ fOrbitSpan K L V f v := by
    intro x hx w hw
    unfold fOrbitSpan at hw ⊢
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · rw [P.lie_h_pow_toEnd_f]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      · cases k with
        | zero => simp [he]
        | succ k =>
          rw [P.lie_e_pow_succ_toEnd_f]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      · rw [P.lie_f_pow_toEnd_f]
        exact Submodule.subset_span ⟨k + 1, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
    | smul c a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha
  -- it is the smallest stable subspace containing `v`
  have hmin : ∀ U : Submodule K V, v ∈ U → (∀ x ∈ ({h, e, f} : Set L), ∀ u ∈ U, ⁅x, u⁆ ∈ U) →
      fOrbitSpan K L V f v ≤ U := by
    intro U hvU hU
    unfold fOrbitSpan
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact pow_mem_of_stable U f (hU f (by simp)) k v hvU
  refine ⟨hstab, hmin, ?_⟩
  -- irreducibility
  intro U hU0 hUW hU
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  have huW : u ∈ Submodule.span K ((fun k => ((toEnd K L V f) ^ k) v) '' Set.Iio (n + 1)) := by
    have hle : fOrbitSpan K L V f v ≤
        Submodule.span K ((fun k => ((toEnd K L V f) ^ k) v) '' Set.Iio (n + 1)) := by
      unfold fOrbitSpan
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      by_cases hk : k < n + 1
      · exact Submodule.subset_span ⟨k, hk, rfl⟩
      · simp only [SetLike.mem_coe, hψzero k (by omega), Submodule.zero_mem]
    exact hle (hUW huU)
  classical
  have hex : ∃ m, u ∈ Submodule.span K ((fun k => ((toEnd K L V f) ^ k) v) '' Set.Iio m) :=
    ⟨n + 1, huW⟩
  obtain ⟨m, hm, hmin'⟩ : ∃ m, u ∈ Submodule.span K ((fun k => ((toEnd K L V f) ^ k) v) ''
      Set.Iio m) ∧ ∀ m' < m,
        u ∉ Submodule.span K ((fun k => ((toEnd K L V f) ^ k) v) '' Set.Iio m') :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m' hm' => Nat.find_min hex hm'⟩
  rcases m with _ | m
  · have h0 : Set.Iio (0 : ℕ) = ∅ := by
      ext k
      simp
    rw [h0, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hm
    exact absurd hm hu0
  · have himg : (fun k => ((toEnd K L V f) ^ k) v) '' Set.Iio (m + 1) =
        insert (((toEnd K L V f) ^ m) v) ((fun k => ((toEnd K L V f) ^ k) v) '' Set.Iio m) := by
      ext y
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact Or.inr ⟨k, hk, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨m, Nat.lt_succ_self m, rfl⟩
        · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    rw [himg] at hm
    obtain ⟨a, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hm
    have hnot : a • ((toEnd K L V f) ^ m) v + z ∉
        Submodule.span K ((fun k => ((toEnd K L V f) ^ k) v) '' Set.Iio m) :=
      hmin' m (Nat.lt_succ_self m)
    have ha : a ≠ 0 := by
      rintro rfl
      apply hnot
      rw [zero_smul, zero_add]
      exact hz
    have hψm : ((toEnd K L V f) ^ m) v ≠ 0 := by
      intro h0
      apply hnot
      rw [h0, smul_zero, zero_add]
      exact hz
    have hmn : m ≤ n := by
      by_contra hc
      exact hψm (hψzero m (by omega))
    have hkill : ((toEnd K L V e) ^ m) z = 0 := by
      have hle : Submodule.span K ((fun k => ((toEnd K L V f) ^ k) v) '' Set.Iio m) ≤
          LinearMap.ker ((toEnd K L V e) ^ m) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        have hj' : j < m := hj
        obtain ⟨i, hi⟩ : ∃ i, m = i + (j + 1) := ⟨m - (j + 1), by omega⟩
        rw [hi, pow_add, Module.End.mul_apply, e_pow_succ_f_pow P j, map_zero]
      exact hle hz
    have hc : (a * ∏ k ∈ Finset.range m, (((k : K) + 1) * (μ - k))) ≠ 0 := by
      refine mul_ne_zero ha ?_
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      rw [Finset.mem_range] at hk
      refine mul_ne_zero (Nat.cast_add_one_ne_zero k) ?_
      rw [hn, sub_ne_zero, Ne, Nat.cast_inj]
      omega
    have h1 := pow_mem_of_stable U e (hU e (by simp)) m _ huU
    rw [map_add, map_smul, e_pow_f_pow P m, hkill, add_zero, smul_smul] at h1
    have hvU : v ∈ U := by
      have h2 := U.smul_mem (a * ∏ k ∈ Finset.range m, (((k : K) + 1) * (μ - k)))⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
    exact le_antisymm hUW (hmin U hvU hU)
