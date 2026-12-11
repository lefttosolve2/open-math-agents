import OMAStatements.S_mo_180976

namespace OMA.P_mo_180976

open BigOperators OMA.S_mo_180976

private lemma minor_eq_of_ne {k N : ℕ} (G : SimpleGraph (V k)) [DecidableRel G.Adj]
    (v : Fin k) (w : Other G v → Fin N) (t : ℤ) (i j : Fin k) (h : ¬ (i = v ∧ j = v)) :
    minor G v w t i j = minor G v w 0 i j := by
  unfold minor
  split_ifs with hij hiv
  · exfalso; exact h ⟨hiv, hij ▸ hiv⟩
  · rfl
  · rfl

private lemma minor_vv {k N : ℕ} (G : SimpleGraph (V k)) [DecidableRel G.Adj]
    (v : Fin k) (w : Other G v → Fin N) (t : ℤ) :
    minor G v w t v v = minor G v w 0 v v + t := by
  unfold minor
  simp

private lemma minor_det_affine {k N : ℕ} (G : SimpleGraph (V k)) [DecidableRel G.Adj]
    (v : Fin k) (w : Other G v → Fin N) (t : ℤ) :
    (minor G v w t).det =
      (minor G v w 0).det + t * ((minor G v w 1).det - (minor G v w 0).det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ v = v
  · have hprod : ∀ s : ℤ,
        ∏ i : Fin k, minor G v w s (σ i) i =
          minor G v w s v v * ∏ i ∈ Finset.univ.erase v, minor G v w 0 (σ i) i := by
      intro s
      rw [← Finset.mul_prod_erase Finset.univ (fun i => minor G v w s (σ i) i) (Finset.mem_univ v),
        hσ]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      exact minor_eq_of_ne G v w s (σ i) i (fun h => (Finset.mem_erase.mp hi).1 h.2)
    rw [hprod t, hprod 0, hprod 1, minor_vv G v w t, minor_vv G v w 1]
    ring
  · have hprod : ∀ s : ℤ,
        ∏ i : Fin k, minor G v w s (σ i) i = ∏ i : Fin k, minor G v w 0 (σ i) i := by
      intro s
      refine Finset.prod_congr rfl fun i _ => ?_
      refine minor_eq_of_ne G v w s (σ i) i (fun h => ?_)
      exact hσ (h.2 ▸ h.1)
    rw [hprod t, hprod 1]
    ring

private lemma hits_eq_card (N : ℕ) (b a x : ℤ) :
    hits N b a x =
      (Finset.univ.filter fun u : Fin N => b + ((u.val : ℤ) + 1) * a = x).card := by
  unfold hits
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte, mul_zero, add_zero]
    by_cases hxb : x = b
    · subst hxb; simp
    · have hne : b ≠ x := fun h => hxb h.symm
      simp [hxb, hne]
  · simp only [ha, ↓reduceIte]
    split_ifs with hcond
    · rcases hcond with ⟨⟨q, hq⟩, h1, h2⟩
      have hdiv : (x - b) / a = q := by
        rw [hq, Int.mul_ediv_cancel_left _ ha]
      rw [hdiv] at h1 h2
      have hm_lt : (q - 1).toNat < N := by omega
      have hfilter :
          (Finset.univ.filter fun u : Fin N => b + ((u.val : ℤ) + 1) * a = x) =
            {⟨(q - 1).toNat, hm_lt⟩} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · intro hu
          have hmul : ((u.val : ℤ) + 1) * a = q * a := by linarith
          have heq : (u.val : ℤ) + 1 = q := mul_right_cancel₀ ha hmul
          omega
        · intro hu
          have heq : (u.val : ℤ) + 1 = q := by omega
          rw [heq]
          linarith
      rw [hfilter, Finset.card_singleton]
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hu
      apply hcond
      have hmul : x - b = a * ((u.val : ℤ) + 1) := by linarith
      have hdvd : a ∣ x - b := ⟨(u.val : ℤ) + 1, hmul⟩
      have hdiv : (x - b) / a = (u.val : ℤ) + 1 := by
        rw [hmul, Int.mul_ediv_cancel_left _ ha]
      refine ⟨hdvd, ?_, ?_⟩ <;> omega

private lemma card_other_succ {k : ℕ} (G : SimpleGraph (V k)) [DecidableRel G.Adj]
    (v : Fin k) (hv : G.Adj none (some v)) :
    Fintype.card (Other G v) + 1 = G.edgeFinset.card := by
  have hmem : d v ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    exact hv
  have hcard : Fintype.card (Other G v) = (G.edgeFinset.erase (d v)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun e => ⟨e.1, Finset.mem_erase.mpr ⟨e.2.2, SimpleGraph.mem_edgeFinset.mpr e.2.1⟩⟩
        invFun := fun e => ⟨e.1, SimpleGraph.mem_edgeFinset.mp (Finset.mem_erase.mp e.2).2,
          (Finset.mem_erase.mp e.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard, Finset.card_erase_of_mem hmem]
  have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨d v, hmem⟩
  omega

end OMA.P_mo_180976

theorem OMA.solution : type_of% @OMA.S_mo_180976.main := by
  intro k N _ _ G _ _ _ v hv
  have hval : ∀ x : ℤ, x ∈ OMA.S_mo_180976.values (N := N) G v ↔
      ∃ (w : OMA.S_mo_180976.Other G v → Fin N) (u : Fin N),
        (OMA.S_mo_180976.minor G v w (u.val + 1)).det = x := by
    intro x
    simp only [OMA.S_mo_180976.values, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨w, u, hu⟩
      exact ⟨w, u, by rw [OMA.P_mo_180976.minor_det_affine G v w ((u.val : ℤ) + 1)]; exact hu⟩
    · rintro ⟨w, u, hu⟩
      exact ⟨w, u, by rw [← OMA.P_mo_180976.minor_det_affine G v w ((u.val : ℤ) + 1)]; exact hu⟩
  have hfreq : ∀ x : ℤ, OMA.S_mo_180976.freq (N := N) G v x =
      (Finset.univ.filter fun p : (OMA.S_mo_180976.Other G v → Fin N) × Fin N =>
        (OMA.S_mo_180976.minor G v p.1 (p.2.val + 1)).det = x).card := by
    intro x
    unfold OMA.S_mo_180976.freq
    have h1 : ∀ w : OMA.S_mo_180976.Other G v → Fin N,
        OMA.S_mo_180976.hits N (OMA.S_mo_180976.minor G v w 0).det
          ((OMA.S_mo_180976.minor G v w 1).det - (OMA.S_mo_180976.minor G v w 0).det) x =
        (Finset.univ.filter fun u : Fin N =>
          (OMA.S_mo_180976.minor G v w (u.val + 1)).det = x).card := by
      intro w
      rw [OMA.P_mo_180976.hits_eq_card]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [OMA.P_mo_180976.minor_det_affine G v w ((u.val : ℤ) + 1)]
    simp_rw [h1]
    have hcard_prod :
        (Finset.univ.filter fun p : (OMA.S_mo_180976.Other G v → Fin N) × Fin N =>
          (OMA.S_mo_180976.minor G v p.1 (p.2.val + 1)).det = x).card =
        ∑ w : OMA.S_mo_180976.Other G v → Fin N,
          (Finset.univ.filter fun u : Fin N =>
            (OMA.S_mo_180976.minor G v w (u.val + 1)).det = x).card := by
      simp_rw [Finset.card_eq_sum_ones]
      rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_filter]
    exact hcard_prod.symm
  refine ⟨hval, hfreq, ?_⟩
  simp_rw [hfreq]
  have hsum :
      ∑ x ∈ OMA.S_mo_180976.values (N := N) G v,
        (Finset.univ.filter fun p : (OMA.S_mo_180976.Other G v → Fin N) × Fin N =>
          (OMA.S_mo_180976.minor G v p.1 (p.2.val + 1)).det = x).card =
      (Finset.univ : Finset ((OMA.S_mo_180976.Other G v → Fin N) × Fin N)).card := by
    rw [← Finset.card_eq_sum_card_fiberwise]
    intro p _
    exact (hval _).mpr ⟨p.1, p.2, rfl⟩
  rw [hsum, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ← pow_succ, OMA.P_mo_180976.card_other_succ G v hv]
