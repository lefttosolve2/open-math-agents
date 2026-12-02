import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2

/-! Proof of `Erdos101.erdos_101.R9.H2.R5.H2.R1.H1.R2.H1`. -/

open scoped Classical

private lemma quad_at_most_two_roots (w : Fin 3 → ℝ) (hw : w ≠ 0)
    (T : Finset ℕ)
    (hT : ∀ n ∈ T, w 0 + w 1 * (n : ℝ) + w 2 * (n : ℝ) ^ 2 = 0) :
    T.card ≤ 2 := by
  by_contra hlt
  have h3 : 2 < T.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have h1 : 0 < ((T.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h1
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcT : c ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  have ha0 := hT a ha
  have hb0 := hT b hb
  have hc0 := hT c hcT
  have habr : (a : ℝ) ≠ (b : ℝ) := Nat.cast_injective.ne hab
  have hcar : (c : ℝ) ≠ (a : ℝ) := Nat.cast_injective.ne hca
  have hcbr : (c : ℝ) ≠ (b : ℝ) := Nat.cast_injective.ne hcb
  have hw2 : w 2 = 0 := by
    have h12 : w 1 * ((b : ℝ) - a) + w 2 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) = 0 := by linarith
    have h13 : w 1 * ((c : ℝ) - a) + w 2 * ((c : ℝ) ^ 2 - (a : ℝ) ^ 2) = 0 := by linarith
    have hprod : ((b : ℝ) - a) * ((c : ℝ) - a) * ((c : ℝ) - b) * w 2 = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hprod with hprod | hw2
    · exfalso
      rcases mul_eq_zero.mp hprod with hprod | hcb0
      · rcases mul_eq_zero.mp hprod with hba0 | hca0
        · exact habr (sub_eq_zero.mp hba0).symm
        · exact hcar (sub_eq_zero.mp hca0)
      · exact hcbr (sub_eq_zero.mp hcb0)
    · exact hw2
  have hw1 : w 1 = 0 := by
    have h12 : w 1 * ((b : ℝ) - a) = 0 := by rw [hw2] at ha0 hb0; linarith
    rcases mul_eq_zero.mp h12 with hw1 | hba0
    · exact hw1
    · exact False.elim (habr (sub_eq_zero.mp hba0).symm)
  have hw0 : w 0 = 0 := by rw [hw1, hw2] at ha0; linarith
  apply hw
  ext i
  fin_cases i <;> simp [hw0, hw1, hw2]

private lemma exists_eval_ne_zero (S : Finset (Fin 3 → ℝ)) (hS : ∀ w ∈ S, w ≠ 0) :
    ∃ t : ℝ, ∀ w ∈ S, w 0 + w 1 * t + w 2 * t ^ 2 ≠ 0 := by
  let R := Finset.range (2 * S.card + 1)
  let bad := S.biUnion fun w => R.filter (fun n : ℕ => w 0 + w 1 * (n : ℝ) + w 2 * (n : ℝ) ^ 2 = 0)
  have hcard : bad.card ≤ 2 * S.card := by
    calc bad.card
        ≤ ∑ w ∈ S, (R.filter (fun n : ℕ => w 0 + w 1 * (n : ℝ) + w 2 * (n : ℝ) ^ 2 = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ S, 2 := by
          refine Finset.sum_le_sum fun w hw => ?_
          exact quad_at_most_two_roots w (hS w hw) _ fun n hn => (Finset.mem_filter.mp hn).2
      _ = 2 * S.card := by simp [mul_comm]
  have hlt : bad.card < R.card := by
    rw [Finset.card_range]
    omega
  have hne : (R \ bad).Nonempty := Finset.card_pos.mp (by
    have hsub : bad ⊆ R := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub]
    omega)
  obtain ⟨n, hn⟩ := hne
  rw [Finset.mem_sdiff] at hn
  refine ⟨(n : ℝ), fun w hw hzero => hn.2 ?_⟩
  exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨hn.1, hzero⟩⟩

private noncomputable def evalLinear (t : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 * t + x 2 * t ^ 2
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H1 := by
  intro V hV0 hVindep
  obtain ⟨tg, htg⟩ := exists_eval_ne_zero V hV0
  let g := evalLinear tg
  have hg : ∀ v ∈ V, g v ≠ 0 := htg
  let pairs := (V ×ˢ V).filter (fun p => p.1 ≠ p.2)
  let diffs := pairs.image (fun p => g p.2 • p.1 - g p.1 • p.2)
  have hdiffs : ∀ w ∈ diffs, w ≠ 0 := by
    intro w hw hzero
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hpV, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hpV
    have hgv := hg p.2 hv
    have heq : g p.2 • p.1 = g p.1 • p.2 := sub_eq_zero.mp hzero
    have hrel : p.1 = (g p.1 / g p.2) • p.2 := by
      calc p.1 = (g p.2)⁻¹ • (g p.2 • p.1) := by rw [smul_smul, inv_mul_cancel₀ hgv, one_smul]
        _ = (g p.2)⁻¹ • (g p.1 • p.2) := by rw [heq]
        _ = (g p.1 / g p.2) • p.2 := by rw [smul_smul, div_eq_inv_mul]
    exact hVindep p.1 hu p.2 hv hne (g p.1 / g p.2) hrel
  obtain ⟨tf, htf⟩ := exists_eval_ne_zero diffs hdiffs
  let f := evalLinear tf
  refine ⟨f, g, hg, ?_⟩
  intro u hu v hv heq
  by_contra huv
  have hmem : g v • u - g u • v ∈ diffs :=
    Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩, rfl⟩
  have hnz : f (g v • u - g u • v) ≠ 0 := htf _ hmem
  apply hnz
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hgu := hg u hu
  have hgv := hg v hv
  have heq' : f u * g v = f v * g u := by
    field_simp [hgu, hgv] at heq
    linarith
  linarith
