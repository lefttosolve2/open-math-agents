import OMAReductions.R_dales_zelazko_conjecture_R1_H2_R1
import Mathlib

/-!
# Proof of Dales–Żelazko (2012) Lemma 1.9 (`dales-zelazko-conjecture.R1.H2.R1.H1`)

Credit: @faddat

Proves that for any unital `ℂ`-algebra `A` with `Module.Finite ℂ (A ⧸ Ring.jacobson A)` in which
every maximal left ideal is finitely generated, the Jacobson radical `Ring.jacobson A` is finitely
generated as a left ideal of `A`.

Method:
1. `B := A ⧸ Ring.jacobson A` is finite-dimensional over `ℂ` and has zero Jacobson radical, hence
   is a semisimple Artinian `ℂ`-algebra (`IsSemisimpleRing B`).
2. By Wedderburn–Artin over `ℂ` (`IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed`),
   `B ≃ₐ[ℂ] Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ`.
3. For each diagonal matrix unit `E k` (`k : Σ i : Fin n, Fin (d i)`), the left ideal
   `Ideal.span {1 - E k}` is maximal in the matrix product, so its pullback to `A` is a maximal
   left ideal `M k`, hence finitely generated.
4. Lifting `E k` to `p k : A` and setting `q k := 1 - p k`, we get a single finite subset `F ⊆ J`
   such that `J ⊆ J * q k + Ideal.span F` for every `k`.
5. Iterating over all `k` in `Finset.univ.toList` yields `J ⊆ J * P + Ideal.span T` where
   `P = ∏ (1 - p k) ∈ J` (since `∏ (1 - E k) = 1 - ∑ E k = 0` in the matrix product), hence
   `J = Ideal.span (insert P T)` is finitely generated as a left ideal of `A`.
-/

namespace OMA.P_dales_zelazko_lemma_1_9

section MatrixProduct

variable {n : ℕ} {d : Fin n → ℕ}

private abbrev MatProd (d : Fin n → ℕ) :=
  Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ

private abbrev Idx (d : Fin n → ℕ) :=
  Σ i : Fin n, Fin (d i)

private noncomputable def diagUnit (k : Idx d) : MatProd d :=
  Pi.single k.1 (Matrix.single k.2 k.2 (1 : ℂ))

private lemma diagUnit_mul_self (k : Idx d) : diagUnit k * diagUnit k = diagUnit k := by
  ext j a b
  change (diagUnit k j * diagUnit k j) a b = diagUnit k j a b
  by_cases hj : j = k.1
  · subst hj
    simp only [diagUnit, Pi.single_eq_same, Matrix.mul_apply, Matrix.single]
    by_cases ha : a = k.2 <;> by_cases hb : b = k.2
    · subst ha; subst hb; simp
    · simp [ha, Ne.symm hb]
    · simp [Ne.symm ha, hb]
    · simp [Ne.symm ha, Ne.symm hb]
  · simp [diagUnit, Pi.single_eq_of_ne hj]

private lemma isMaximal_span_one_sub_diagUnit (k : Idx d) :
    (Ideal.span ({1 - diagUnit k} : Set (MatProd d))).IsMaximal := by
  let N : Ideal (MatProd d) := Ideal.span {1 - diagUnit k}
  have hmemN : ∀ X : MatProd d, X ∈ N ↔ ∀ a : Fin (d k.1), X k.1 a k.2 = 0 := by
    intro X
    constructor
    · intro hX
      rw [Submodule.mem_span_singleton] at hX
      obtain ⟨Y, rfl⟩ := hX
      intro a
      change (Y k.1 * (1 - diagUnit k k.1)) a k.2 = 0
      simp only [Matrix.mul_apply, Matrix.sub_apply, diagUnit, Pi.single_eq_same, Matrix.single]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x = k.2
      · subst hx; simp [Matrix.one_apply]
      · simp [Matrix.one_apply, hx, Ne.symm hx]
    · intro hcol
      rw [Submodule.mem_span_singleton]
      refine ⟨X, ?_⟩
      ext j a b
      change (X j * (1 - diagUnit k j)) a b = X j a b
      by_cases hj : j = k.1
      · subst hj
        simp only [Matrix.mul_apply, Matrix.sub_apply, diagUnit, Pi.single_eq_same, Matrix.single]
        by_cases hb : b = k.2
        · subst hb
          rw [hcol a]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx : x = k.2
          · subst hx; simp [Matrix.one_apply]
          · simp [Matrix.one_apply, hx, Ne.symm hx]
        · rw [Finset.sum_eq_single b]
          · simp [Matrix.one_apply, Ne.symm hb]
          · intro x _ hxb
            simp [Matrix.one_apply, hxb, Ne.symm hb]
          · intro hb'; exact absurd (Finset.mem_univ b) hb'
      · simp [diagUnit, Pi.single_eq_of_ne hj]
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have h0 := (hmemN 1).mp h1 k.2
    change (1 : Matrix (Fin (d k.1)) (Fin (d k.1)) ℂ) k.2 k.2 = 0 at h0
    simp at h0
  · intro K Y hNK hYN hYK
    have hex : ∃ a₀ : Fin (d k.1), Y k.1 a₀ k.2 ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hYN ((hmemN Y).mpr hall)
    obtain ⟨a₀, ha₀⟩ := hex
    let M : MatProd d := Pi.single k.1 (Matrix.single k.2 a₀ ((Y k.1 a₀ k.2)⁻¹))
    have hMY : M * Y ∈ K := K.mul_mem_left M hYK
    have hsub : (M * Y) * (1 - diagUnit k) ∈ K :=
      hNK (Ideal.mul_mem_left N (M * Y) (Ideal.subset_span (Set.mem_singleton _)))
    have hEk : M * Y - (M * Y) * (1 - diagUnit k) = diagUnit k := by
      have hrew : M * Y - (M * Y) * (1 - diagUnit k) = M * Y * diagUnit k := by
        rw [mul_sub, mul_one, sub_sub_cancel]
      rw [hrew]
      ext j a b
      change (M j * Y j * diagUnit k j) a b = diagUnit k j a b
      by_cases hj : j = k.1
      · subst hj
        simp only [M, diagUnit, Pi.single_eq_same, Matrix.mul_apply, Matrix.single]
        by_cases ha : a = k.2 <;> by_cases hb : b = k.2
        · subst ha; subst hb
          simp [inv_mul_cancel₀ ha₀]
        · simp [ha, Ne.symm hb]
        · simp [Ne.symm ha, hb]
        · simp [Ne.symm ha, Ne.symm hb]
      · simp [M, diagUnit, Pi.single_eq_of_ne hj]
    have hEkK : diagUnit k ∈ K := hEk ▸ K.sub_mem hMY hsub
    have h1subK : 1 - diagUnit k ∈ K := hNK (Ideal.subset_span (Set.mem_singleton _))
    simpa using K.add_mem hEkK h1subK

private lemma prod_one_sub_diagUnit_eq_zero (l : List (Idx d)) (hl : ∀ k : Idx d, k ∈ l) :
    (l.map (fun k => (1 : MatProd d) - diagUnit k)).prod = 0 := by
  ext j a b
  have hdiag : ∀ (L : List (Idx d)) (u v : Fin (d j)),
      (L.map (fun k => (1 : MatProd d) - diagUnit k)).prod j u v =
        if u = v then (if (⟨j, u⟩ : Idx d) ∈ L then 0 else 1) else 0 := by
    intro L
    induction L with
    | nil =>
      intro u v
      simp [Matrix.one_apply]
    | cons y ys ihy =>
      intro u v
      simp only [List.map_cons, List.prod_cons]
      change (((1 : MatProd d) - diagUnit y) j * (ys.map (fun k => (1 : MatProd d) - diagUnit k)).prod j) u v = _
      rw [Matrix.mul_apply]
      have h1 : ∀ w, ((1 : MatProd d) - diagUnit y) j u w =
          if u = w then (if y = ⟨j, u⟩ then 0 else 1) else 0 := by
        intro w
        change (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ) u w - diagUnit y j u w = _
        by_cases huw : u = w
        · subst huw
          rw [Matrix.one_apply_eq]
          by_cases hy : y = ⟨j, u⟩
          · subst hy; simp [diagUnit, Pi.single_eq_same, Matrix.single]
          · have h0 : diagUnit y j u u = 0 := by
              rcases y with ⟨yj, yr⟩
              by_cases hyj : j = yj
              · subst hyj
                have hyr : yr ≠ u := fun h => hy (by subst h; rfl)
                simp [diagUnit, Pi.single_eq_same, Matrix.single, hyr]
              · simp [diagUnit, Pi.single_eq_of_ne hyj]
            simp [h0, hy]
        · rw [Matrix.one_apply_ne huw]
          have h0 : diagUnit y j u w = 0 := by
            rcases y with ⟨yj, yr⟩
            by_cases hyj : j = yj
            · subst hyj
              simp only [diagUnit, Pi.single_eq_same, Matrix.single]
              by_cases hu : yr = u
              · subst hu; simp [huw]
              · simp [hu]
            · simp [diagUnit, Pi.single_eq_of_ne hyj]
          simp [h0, huw]
      simp_rw [h1, ihy]
      rw [Finset.sum_eq_single u]
      · by_cases huv : u = v
        · subst huv
          by_cases hy : y = ⟨j, u⟩
          · simp [hy]
          · by_cases hys : (⟨j, u⟩ : Idx d) ∈ ys
            · simp [hy, hys]
            · have hne : (⟨j, u⟩ : Idx d) ≠ y := Ne.symm hy
              simp [hy, hys, hne]
        · simp [huv]
      · intro w _ hwu
        simp [Ne.symm hwu]
      · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [hdiag l a b]
  simp [hl ⟨j, a⟩]

end MatrixProduct

end OMA.P_dales_zelazko_lemma_1_9

theorem OMA.solution : OMA.R_dales_zelazko_conjecture_R1_H2_R1.H1 := by
  classical
  intro A _ _ hfin hDZ
  let J : Ideal A := Ring.jacobson A
  let B := A ⧸ J
  have : IsArtinianRing B := IsArtinianRing.of_finite ℂ B
  have : IsSemisimpleRing B :=
    (IsArtinianRing.isSemisimpleRing_iff_jacobson (R := B)).mpr (Ring.jacobson_quotient_jacobson A)
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ B
  let π : A →+* OMA.P_dales_zelazko_lemma_1_9.MatProd d := e.toRingHom.comp (Ideal.Quotient.mk J)
  have hπ_surj : Function.Surjective π := e.surjective.comp Ideal.Quotient.mk_surjective
  have hπ_ker : ∀ x : A, π x = 0 ↔ x ∈ J := by
    intro x
    change e (Ideal.Quotient.mk J x) = 0 ↔ x ∈ J
    rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]
  -- Choose lifts p k ∈ A of diagUnit k, and set q k = 1 - p k
  have hlift : ∀ k : OMA.P_dales_zelazko_lemma_1_9.Idx d,
      ∃ a : A, π a = OMA.P_dales_zelazko_lemma_1_9.diagUnit k :=
    fun k => hπ_surj _
  choose p hp using hlift
  let q : OMA.P_dales_zelazko_lemma_1_9.Idx d → A := fun k => 1 - p k
  have hq : ∀ k, π (q k) = 1 - OMA.P_dales_zelazko_lemma_1_9.diagUnit k := fun k => by
    simp [q, map_sub, map_one, hp]
  -- For each k, M k = comap π (span {1 - diagUnit k}) is maximal, hence FG
  have hFk : ∀ k : OMA.P_dales_zelazko_lemma_1_9.Idx d,
      ∃ Fk : Finset A, (Fk : Set A) ⊆ (J : Set A) ∧
        ∀ x ∈ J, ∃ a : A, x - a * q k ∈ Ideal.span (Fk : Set A) := by
    intro k
    let Nk : Ideal (OMA.P_dales_zelazko_lemma_1_9.MatProd d) :=
      Ideal.span {1 - OMA.P_dales_zelazko_lemma_1_9.diagUnit k}
    have hNk : Nk.IsMaximal := OMA.P_dales_zelazko_lemma_1_9.isMaximal_span_one_sub_diagUnit k
    let Mk : Ideal A := Nk.comap π
    have hMk : Mk.IsMaximal := Ideal.comap_isMaximal_of_surjective π hπ_surj
    obtain ⟨S, hS⟩ := hDZ Mk hMk
    -- Every s ∈ S lies in Mk, so π s = Y * (1 - diagUnit k) = π (c * q k), hence s - c * q k ∈ J
    have hdecomp : ∀ s : A, s ∈ S → ∃ c : A, s - c * q k ∈ J := by
      intro s hs
      have hsMk : s ∈ Mk := hS ▸ Ideal.subset_span hs
      have hπs : π s ∈ Ideal.span ({1 - OMA.P_dales_zelazko_lemma_1_9.diagUnit k} : Set _) := hsMk
      rw [Submodule.mem_span_singleton] at hπs
      obtain ⟨Y, hY⟩ := hπs
      obtain ⟨c, hc⟩ := hπ_surj Y
      refine ⟨c, ?_⟩
      rw [← hπ_ker, map_sub, map_mul, hc, hq]
      change π s - Y * (1 - OMA.P_dales_zelazko_lemma_1_9.diagUnit k) = 0
      rw [← show Y • (1 - OMA.P_dales_zelazko_lemma_1_9.diagUnit k) = π s from hY]
      exact sub_self _
    choose c hc using fun s : S => hdecomp s.1 s.2
    let Fk : Finset A := S.attach.image (fun s => s.1 - c s * q k)
    refine ⟨Fk, ?_, ?_⟩
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_image] at hu
      obtain ⟨s, _, rfl⟩ := hu
      exact hc s
    · intro x hxJ
      have hxMk : x ∈ Mk := by
        change π x ∈ Nk
        rw [(hπ_ker x).mpr hxJ]
        exact Nk.zero_mem
      have hxspan : x ∈ Ideal.span (S : Set A) := hS.symm ▸ hxMk
      -- Show Ideal.span S ≤ Ideal.span {q k} ⊔ Ideal.span Fk
      have hle : Ideal.span (S : Set A) ≤ Ideal.span {q k} ⊔ Ideal.span (Fk : Set A) := by
        rw [Ideal.span_le]
        intro s hs
        have h1 : c ⟨s, hs⟩ * q k ∈ Ideal.span {q k} :=
          Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
        have h2 : s - c ⟨s, hs⟩ * q k ∈ Ideal.span (Fk : Set A) :=
          Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩))
        have hsum : c ⟨s, hs⟩ * q k + (s - c ⟨s, hs⟩ * q k) ∈ Ideal.span {q k} ⊔ Ideal.span (Fk : Set A) :=
          Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
        simpa using hsum
      have hxsup := hle hxspan
      rw [Submodule.mem_sup] at hxsup
      obtain ⟨y, hy, z, hz, rfl⟩ := hxsup
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨a, rfl⟩ := hy
      exact ⟨a, by simpa using hz⟩
  choose Fk hFk_sub hFk_step using hFk
  -- Combine all Fk and {p k * q k} into a single finite subset F ⊆ J
  let F : Finset A :=
    Finset.univ.biUnion Fk ∪ Finset.univ.image (fun k => p k * q k)
  have hF_sub : (F : Set A) ⊆ (J : Set A) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_union] at hu
    rcases hu with hu | hu
    · rw [Finset.mem_biUnion] at hu
      obtain ⟨k, _, huk⟩ := hu
      exact hFk_sub k huk
    · rw [Finset.mem_image] at hu
      obtain ⟨k, _, rfl⟩ := hu
      change p k * q k ∈ J
      rw [← hπ_ker, map_mul, hp, hq, mul_sub, mul_one,
        OMA.P_dales_zelazko_lemma_1_9.diagUnit_mul_self, sub_self]
  -- Key step: for every k and every x ∈ J, ∃ j ∈ J, x - j * q k ∈ Ideal.span F
  have hstep : ∀ (k : OMA.P_dales_zelazko_lemma_1_9.Idx d) (x : A), x ∈ J →
      ∃ j ∈ J, x - j * q k ∈ Ideal.span (F : Set A) := by
    intro k x hxJ
    obtain ⟨a, ha⟩ := hFk_step k x hxJ
    have hFkF : Ideal.span (Fk k : Set A) ≤ Ideal.span (F : Set A) := by
      apply Ideal.span_mono
      intro u hu
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hu⟩))
    have haF : x - a * q k ∈ Ideal.span (F : Set A) := hFkF ha
    have haqJ : a * q k ∈ J := by
      have huJ : x - a * q k ∈ J := (Ideal.span_le.mpr hF_sub) haF
      simpa using J.sub_mem hxJ huJ
    -- Since a * q k ∈ J, π(a) * (1 - E k) = 0, so π(a - a * p k) = 0, hence j := a - a * p k ∈ J
    let j : A := a - a * p k
    have hjJ : j ∈ J := by
      rw [← hπ_ker]
      have h0 : π (a * q k) = 0 := (hπ_ker _).mpr haqJ
      rw [map_mul, hq, mul_sub, mul_one] at h0
      simpa [j, map_sub, map_mul, hp] using h0
    refine ⟨j, hjJ, ?_⟩
    have hpqF : p k * q k ∈ Ideal.span (F : Set A) :=
      Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
    have hapqF : a * (p k * q k) ∈ Ideal.span (F : Set A) :=
      Ideal.mul_mem_left _ a hpqF
    have heq : x - j * q k = (x - a * q k) + a * (p k * q k) := by
      simp only [j, sub_mul, mul_assoc]
      abel
    rw [heq]
    exact Submodule.add_mem _ haF hapqF
  -- Iterate over any list l of indices
  have hiter : ∀ (l : List (OMA.P_dales_zelazko_lemma_1_9.Idx d)),
      ∃ T : Finset A, (T : Set A) ⊆ (J : Set A) ∧
        ∀ x ∈ J, ∃ j ∈ J, x - j * (l.map q).prod ∈ Ideal.span (T : Set A) := by
    intro l
    induction l with
    | nil =>
      refine ⟨∅, by simp, fun x hx => ⟨x, hx, by simp⟩⟩
    | cons k tl ih =>
      obtain ⟨T_tl, hT_sub, hT_prop⟩ := ih
      let P_tl : A := (tl.map q).prod
      let T' : Finset A := T_tl ∪ F.image (fun f => f * P_tl)
      refine ⟨T', ?_, ?_⟩
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_union] at hu
        rcases hu with hu | hu
        · exact hT_sub hu
        · rw [Finset.mem_image] at hu
          obtain ⟨f, hfF, rfl⟩ := hu
          exact J.mul_mem_right P_tl (hF_sub hfF)
      · intro x hxJ
        obtain ⟨j1, hj1J, hx1⟩ := hT_prop x hxJ
        obtain ⟨j2, hj2J, hj12⟩ := hstep k j1 hj1J
        refine ⟨j2, hj2J, ?_⟩
        have h1 : x - j1 * P_tl ∈ Ideal.span (T' : Set A) :=
          Ideal.span_mono (by intro u hu; exact Finset.mem_coe.mpr (Finset.mem_union_left _ hu)) hx1
        -- Show (j1 - j2 * q k) * P_tl ∈ Ideal.span T'
        have h2 : (j1 - j2 * q k) * P_tl ∈ Ideal.span (T' : Set A) := by
          have hmem : j1 - j2 * q k ∈ Ideal.span (F : Set A) := hj12
          rw [Ideal.mem_span] at hmem
          let Q : Ideal A :=
            { carrier := {y : A | y * P_tl ∈ Ideal.span (T' : Set A)}
              add_mem' := fun {a b} ha hb => by
                simpa [add_mul] using Submodule.add_mem (Ideal.span (T' : Set A)) ha hb
              zero_mem' := by
                simpa [zero_mul] using (Ideal.span (T' : Set A)).zero_mem
              smul_mem' := fun r {y} hy => by
                simpa [smul_eq_mul, mul_assoc] using Ideal.mul_mem_left (Ideal.span (T' : Set A)) r hy }
          exact hmem Q fun f hfF =>
            Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hfF)))
        have heq : x - j2 * ((k :: tl).map q).prod = (x - j1 * P_tl) + (j1 - j2 * q k) * P_tl := by
          simp only [List.map_cons, List.prod_cons, P_tl, sub_mul, mul_assoc]
          abel
        rw [heq]
        exact Submodule.add_mem _ h1 h2
  -- Apply to l = Finset.univ.toList
  let l := (Finset.univ : Finset (OMA.P_dales_zelazko_lemma_1_9.Idx d)).toList
  obtain ⟨T, hT_sub, hT_prop⟩ := hiter l
  let P : A := (l.map q).prod
  have hPJ : P ∈ J := by
    rw [← hπ_ker]
    have hmap : π P = (l.map (fun k => (1 : OMA.P_dales_zelazko_lemma_1_9.MatProd d) -
        OMA.P_dales_zelazko_lemma_1_9.diagUnit k)).prod := by
      simp only [P, map_list_prod, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      exact hq k
    rw [hmap]
    exact OMA.P_dales_zelazko_lemma_1_9.prod_one_sub_diagUnit_eq_zero l
      (fun k => Finset.mem_toList.mpr (Finset.mem_univ k))
  refine ⟨insert P T, ?_⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    intro u hu
    rw [Finset.coe_insert, Set.mem_insert_iff] at hu
    rcases hu with rfl | hu
    · exact hPJ
    · exact hT_sub hu
  · intro x hxJ
    obtain ⟨j, _, hxj⟩ := hT_prop x hxJ
    have h1 : x - j * P ∈ Ideal.span ((insert P T : Finset A) : Set A) :=
      Ideal.span_mono (by rw [Finset.coe_insert]; exact Set.subset_insert P _) hxj
    have h2 : j * P ∈ Ideal.span ((insert P T : Finset A) : Set A) :=
      Ideal.mul_mem_left _ j (Ideal.subset_span (by rw [Finset.coe_insert]; exact Set.mem_insert P _))
    simpa using Submodule.add_mem _ h1 h2
