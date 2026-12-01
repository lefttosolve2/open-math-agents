import OMAStatements.S_mo_304307

open Module Submodule EuclideanGeometry

namespace OMA.Miquel

section Dimension

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem intersect_of_le_three {H L M : Submodule ℝ V}
    (hH : finrank ℝ H ≤ 3) (hL : finrank ℝ L = 2) (hM : finrank ℝ M = 2)
    (hLH : L ≤ H) (hMH : M ≤ H) :
    ∃ u ∈ L, u ∈ M ∧ u ≠ 0 := by
  have hs := Submodule.finrank_mono (sup_le hLH hMH)
  have hi := L.finrank_sup_add_finrank_inf_eq M
  have hn : L ⊓ M ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hi
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨u, hu.1, hu.2, hu0⟩

theorem eq_inf_of_ne {H K L : Submodule ℝ V}
    (hH : finrank ℝ H ≤ 3) (hK : finrank ℝ K ≤ 3)
    (hL : finrank ℝ L = 2) (hLH : L ≤ H) (hLK : L ≤ K) (hne : H ≠ K) :
    L = H ⊓ K := by
  have hle : L ≤ H ⊓ K := le_inf hLH hLK
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [hL]
  by_contra! h
  have heH : H ⊓ K = H := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have heK : H ⊓ K = K := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  exact hne (heH.symm.trans heK)

theorem concurrent_lifts {H K J L M N : Submodule ℝ V}
    (hH : finrank ℝ H ≤ 3) (hK : finrank ℝ K ≤ 3) (hJ : finrank ℝ J ≤ 3)
    (hL : finrank ℝ L = 2) (hM : finrank ℝ M = 2) (hN : finrank ℝ N = 2)
    (hLH : L ≤ H) (hLK : L ≤ K) (hMK : M ≤ K) (hMJ : M ≤ J)
    (hNJ : N ≤ J) (hNH : N ≤ H) (hne : H = J → H ≠ K) :
    ∃ u ∈ L, u ∈ M ∧ u ∈ N ∧ u ≠ 0 := by
  -- Distinct lifted circle planes determine the lifted line they share.
  by_cases he : H = J
  · subst J
    have hLM : L = M := (eq_inf_of_ne hH hK hL hLH hLK (hne rfl)).trans
      ((eq_inf_of_ne hK hH hM hMK hMJ (Ne.symm (hne rfl))).trans (inf_comm _ _)).symm
    obtain ⟨u, huL, huN, hu0⟩ := intersect_of_le_three hH hL hN hLH hNH
    exact ⟨u, huL, hLM ▸ huL, huN, hu0⟩
  · obtain ⟨u, huL, huM, hu0⟩ := intersect_of_le_three hK hL hM hLK hMK
    have hN' := eq_inf_of_ne hJ hH hN hNJ hNH (Ne.symm he)
    exact ⟨u, huL, huM, hN'.symm ▸ ⟨hMJ huM, hLH huL⟩, hu0⟩

end Dimension

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def lift (p : V) : V × ℝ := (p, 1)

theorem span_pair_le {p q : V} {S : Submodule ℝ V} (hp : p ∈ S) (hq : q ∈ S) :
    span ℝ {p, q} ≤ S :=
  span_le.mpr (Set.insert_subset_iff.mpr ⟨hp, Set.singleton_subset_iff.mpr hq⟩)

theorem span_triple_le {p q r : V} {S : Submodule ℝ V}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) : span ℝ {p, q, r} ≤ S :=
  span_le.mpr (Set.insert_subset_iff.mpr ⟨hp,
    Set.insert_subset_iff.mpr ⟨hq, Set.singleton_subset_iff.mpr hr⟩⟩)

theorem range_pair {T : Type*} (p q : T) : Set.range ![p, q] = {p, q} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem range_triple {T : Type*} (p q r : T) : Set.range ![p, q, r] = {p, q, r} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem triple_rank_le (p q r : V) : finrank ℝ (span ℝ {p, q, r}) ≤ 3 := by
  change ({p, q, r} : Set V).finrank ℝ ≤ 3
  rw [← range_triple p q r]
  simpa using (finrank_range_le_card (R := ℝ) ![p, q, r])

theorem lift_mem_triple {p q r x : V} (hx : x ∈ affineSpan ℝ {p, q, r}) :
    lift x ∈ span ℝ {lift p, lift q, lift r} := by
  let S : Submodule ℝ (V × ℝ) := span ℝ {lift p, lift q, lift r}
  let f : V →ᵃ[ℝ] V × ℝ := (AffineMap.id ℝ V).prod (AffineMap.const ℝ V (1 : ℝ))
  have hf : ({p, q, r} : Set V) ⊆ ↑(S.toAffineSubspace.comap f) := by
    intro y hy
    change lift y ∈ S
    apply subset_span
    rcases hy with (rfl | rfl | hy)
    · simp
    · simp
    · have hy' : y = r := hy
      simp [hy']
  exact (affineSpan_le.mpr hf) hx

theorem lift_pair_rank {p q : V} (hpq : p ≠ q) :
    finrank ℝ (span ℝ {lift p, lift q}) = 2 := by
  have h : LinearIndependent ℝ ![lift p, lift q] := by
    rw [linearIndependent_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h0
      simpa [lift] using congrArg Prod.snd h0
    · intro a ha
      have h1 : a = 1 := by simpa [lift] using congrArg Prod.snd ha
      exact hpq (by simpa [h1, lift] using (congrArg Prod.fst ha).symm)
  change ({lift p, lift q} : Set (V × ℝ)).finrank ℝ = 2
  rw [← range_pair (lift p) (lift q)]
  simpa only [Set.finrank, Fintype.card_fin] using finrank_span_eq_card h

theorem fst_mem_span_pair {p q : V} {u : V × ℝ}
    (hu : u ∈ span ℝ {lift p, lift q}) : u.1 ∈ span ℝ {p, q} := by
  obtain ⟨a, b, hab⟩ := mem_span_pair.mp hu
  exact mem_span_pair.mpr ⟨a, b, congrArg Prod.fst hab⟩

end Algebra

section Sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem fst_ne_zero_of_mem_lift_pair {p q : V} {u : V × ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : q ≠ p) (hneg : q ≠ -p)
    (hu : u ∈ span ℝ {lift p, lift q}) (hu0 : u ≠ 0) : u.1 ≠ 0 := by
  have hi : LinearIndependent ℝ ![q, p] := by
    rw [linearIndependent_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨by aesop, fun a h => ?_⟩
    have ha : |a| = |(1 : ℝ)| := by
      simpa [norm_smul, hp, hq, Real.norm_eq_abs] using congrArg norm h
    rcases abs_eq_abs.mp ha with (rfl | ha)
    · exact hne (by simpa using h.symm)
    · exact hneg (by simpa [ha] using h.symm)
  obtain ⟨a, b, hab⟩ := mem_span_pair.mp hu
  intro hf
  have hsum : b • q + a • p = 0 := by
    simpa [lift, add_comm, hf] using congrArg Prod.fst hab
  obtain ⟨rfl, rfl⟩ := LinearIndependent.pair_iff.mp hi b a hsum
  exact hu0 (by simpa using hab.symm)

theorem side_not_chord {B C D : V}
    (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hD : ‖D‖ = 1)
    (hBC : B ≠ C) (hDB : D ≠ B) (hDC : D ≠ C) :
    D ∉ affineSpan ℝ {B, C} := by
  let s : Sphere V := ⟨0, 1⟩
  have hsB : B ∈ s := by simpa [s, EuclideanGeometry.mem_sphere] using hB
  have hsC : C ∈ s := by simpa [s, EuclideanGeometry.mem_sphere] using hC
  have hsD : D ∈ s := by simpa [s, EuclideanGeometry.mem_sphere] using hD
  intro h
  have hc := (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair hsB
    (right_mem_affineSpan_pair ℝ B C)).mpr hsC
  have hd := (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair hsB h).mpr hsD
  exact hDC ((hd.resolve_left hDB).trans (hc.resolve_left hBC.symm).symm)

theorem lifted_triangle_rank [FiniteDimensional ℝ V] {A B C D : V} {H : Submodule ℝ (V × ℝ)}
    (hABC : LinearIndependent ℝ ![A, B, C]) (hD : D ∈ span ℝ {B, C})
    (hD' : D ∉ affineSpan ℝ {B, C})
    (hA : lift A ∈ H) (hB : lift B ∈ H) (hC : lift C ∈ H) (hDH : lift D ∈ H) :
    4 ≤ finrank ℝ H := by
  -- The side point provides a nonzero vector in the extra coordinate.
  obtain ⟨a, b, hab⟩ := mem_span_pair.mp hD
  have hn : 1 - (a + b) ≠ 0 := by
    intro hz
    apply hD'
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨b, ?_⟩
    rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
    exact hab
  have hv : ((0 : V), 1 - (a + b)) ∈ H := by
    convert H.sub_mem hDH (H.add_mem (H.smul_mem a hB) (H.smul_mem b hC)) using 1
    apply Prod.ext
    · change 0 = D - (a • B + b • C)
      rw [hab, sub_self]
    · simp [lift]
  have h01 : ((0 : V), (1 : ℝ)) ∈ H := by
    simpa [hn] using H.smul_mem (1 - (a + b))⁻¹ hv
  let W : Submodule ℝ V := span ℝ {A, B, C}
  have hW : finrank ℝ W = 3 := by
    change ({A, B, C} : Set V).finrank ℝ = 3
    rw [← range_triple A B C]
    simpa only [Set.finrank, Fintype.card_fin] using finrank_span_eq_card hABC
  have hbase : W ≤ H.comap (LinearMap.inl ℝ V ℝ) := by
    apply span_triple_le
    · simpa [lift] using H.sub_mem hA h01
    · simpa [lift] using H.sub_mem hB h01
    · simpa [lift] using H.sub_mem hC h01
  let f : W × ℝ →ₗ[ℝ] H :=
    (W.subtype.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).codRestrict H (fun p => by
      have hx : ((p.1 : V), (0 : ℝ)) ∈ H := hbase p.1.property
      convert H.add_mem hx (H.smul_mem p.2 h01) using 1
      simp)
  have hf : Function.Injective f := by
    intro p q h
    have he : ((p.1 : V), p.2) = ((q.1 : V), q.2) := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (Prod.snd : V × ℝ → ℝ) he)
  have hr := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_prod, hW, Module.finrank_self] at hr

end Sphere

end OMA.Miquel

open OMA.Miquel

theorem OMA.solution : type_of% @OMA.S_mo_304307.main := by
  intro n A B C D E F X Y Z _ hB hC hABC hD hE hF hDBC _ _
    _ _ _ _ _ hDB hCD _ _ hX _ _ hXB hXC hXD hXD' hYC hYA hYE _
    hZA hZB hZF _
  let V := EuclideanSpace ℝ (Fin (n + 1))
  let H : Submodule ℝ (V × ℝ) := span ℝ {lift B, lift F, lift D}
  let K : Submodule ℝ (V × ℝ) := span ℝ {lift C, lift D, lift E}
  let J : Submodule ℝ (V × ℝ) := span ℝ {lift A, lift E, lift F}
  let L : Submodule ℝ (V × ℝ) := span ℝ {lift D, lift X}
  let M : Submodule ℝ (V × ℝ) := span ℝ {lift E, lift Y}
  let N : Submodule ℝ (V × ℝ) := span ℝ {lift F, lift Z}
  have hLH : L ≤ H := span_pair_le (subset_span (by simp)) (lift_mem_triple hXB)
  have hLK : L ≤ K := span_pair_le (subset_span (by simp)) (lift_mem_triple hXC)
  have hMK : M ≤ K := span_pair_le (subset_span (by simp)) (lift_mem_triple hYC)
  have hMJ : M ≤ J := span_pair_le (subset_span (by simp)) (lift_mem_triple hYA)
  have hNJ : N ≤ J := span_pair_le (subset_span (by simp)) (lift_mem_triple hZA)
  have hNH : N ≤ H := span_pair_le (subset_span (by simp)) (lift_mem_triple hZB)
  have hH : finrank ℝ H ≤ 3 := triple_rank_le _ _ _
  have hne : H = J → H ≠ K := by
    intro hHJ hHK
    have hBC : B ≠ C := by
      intro h
      have he : (![A, B, C] : Fin 3 → V) 1 = (![A, B, C] : Fin 3 → V) 2 := h
      exact (by decide : (1 : Fin 3) ≠ 2) (hABC.injective he)
    have ha : lift A ∈ J := subset_span (by simp)
    have hb : lift B ∈ H := subset_span (by simp)
    have hc : lift C ∈ K := subset_span (by simp)
    have hd : lift D ∈ H := subset_span (by simp)
    have hr : 4 ≤ finrank ℝ H :=
      lifted_triangle_rank hABC hDBC (side_not_chord hB hC hD hBC hDB hCD.symm)
        (hHJ.symm ▸ ha) hb (hHK.symm ▸ hc) hd
    exact Nat.not_succ_le_self 3 (hr.trans hH)
  obtain ⟨u, huL, huM, huN, hu0⟩ := concurrent_lifts hH (triple_rank_le _ _ _)
    (triple_rank_le _ _ _) (lift_pair_rank hXD.symm) (lift_pair_rank hYE.symm)
    (lift_pair_rank hZF.symm) hLH hLK hMK hMJ hNJ hNH hne
  have hp := fst_ne_zero_of_mem_lift_pair hD hX hXD hXD' huL hu0
  refine ⟨‖u.1‖⁻¹ • u.1, ?_, ?_, ?_, ?_⟩
  · simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u.1),
      norm_ne_zero_iff.mpr hp]
  · exact (span ℝ {D, X}).smul_mem _ (fst_mem_span_pair huL)
  · exact (span ℝ {E, Y}).smul_mem _ (fst_mem_span_pair huM)
  · exact (span ℝ {F, Z}).smul_mem _ (fst_mem_span_pair huN)
