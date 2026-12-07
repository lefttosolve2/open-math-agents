import OMAStatements.S_mo_169123

namespace OMA.S_mo_169123.Proof

open OMA.S_mo_169123 Finset
open scoped BigOperators

-- Elementary binomial upper bound: (a.choose b : ℝ) ≤ (Real.exp 1 * a / b) ^ b for b ≥ 1
private lemma choose_le_exp_pow (a b : ℕ) (hb : 1 ≤ b) :
    (a.choose b : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1 : (a.choose b : ℝ) * (b.factorial : ℝ) = (a.descFactorial b : ℝ) := by
    have hnat : a.choose b * b.factorial = a.descFactorial b := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast hnat
  have hdesc : (a.descFactorial b : ℝ) ≤ (a : ℝ) ^ b := by
    exact_mod_cast Nat.descFactorial_le_pow a b
  have hexp_ge : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ Real.exp (b : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ)) (b + 1)
    have hterm : (b : ℝ) ^ b / (b.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (b + 1), (b : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (b : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self b))
    exact le_trans hterm hsum
  have hfac_pos : (0 : ℝ) < (b.factorial : ℝ) := by positivity
  have hpow_exp : Real.exp (b : ℝ) = Real.exp 1 ^ b := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hpow_exp] at hexp_ge
  have h2 : (a.choose b : ℝ) ≤ (a : ℝ) ^ b / (b.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, h1]; exact hdesc
  calc (a.choose b : ℝ)
      ≤ (a : ℝ) ^ b / (b.factorial : ℝ) := h2
    _ = ((b : ℝ) ^ b / (b.factorial : ℝ)) * ((a : ℝ) / (b : ℝ)) ^ b := by
        rw [div_pow]; field_simp [hbpos.ne']
    _ ≤ Real.exp 1 ^ b * ((a : ℝ) / (b : ℝ)) ^ b :=
        mul_le_mul_of_nonneg_right hexp_ge (by positivity)
    _ = (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
        rw [← mul_pow, mul_div_assoc]

-- Counting partial sequences of length L ≤ s * d with repeats on R and block-injectivity
private def GoodSeq {s d m : ℕ} (R : Finset (Fin (s * d))) :
    (L : ℕ) → L ≤ s * d → Finset (Fin L → Fin m)
  | L, hL =>
    Finset.univ.filter fun g : Fin L → Fin m =>
      (∀ t₁ t₂ : Fin L, t₁ ≠ t₂ →
        (finProdFinEquiv.symm ⟨t₁.val, lt_of_lt_of_le t₁.isLt hL⟩).1 =
        (finProdFinEquiv.symm ⟨t₂.val, lt_of_lt_of_le t₂.isLt hL⟩).1 → g t₁ ≠ g t₂) ∧
      (∀ t : Fin L, ⟨t.val, lt_of_lt_of_le t.isLt hL⟩ ∈ R →
        ∃ t' : Fin L, t' < t ∧ g t' = g t)

private lemma card_goodSeq_le {s d m : ℕ} (R : Finset (Fin (s * d))) (L : ℕ) (hL : L ≤ s * d) :
    (GoodSeq (m := m) R L hL).card ≤
      ∏ t : Fin L,
        if ⟨t.val, lt_of_lt_of_le t.isLt hL⟩ ∈ R then s * d
        else m - (finProdFinEquiv.symm ⟨t.val, lt_of_lt_of_le t.isLt hL⟩).2.val := by
  induction L with
  | zero =>
    rw [Fin.prod_univ_zero]
    calc (GoodSeq (m := m) R 0 hL).card
        ≤ (Finset.univ : Finset (Fin 0 → Fin m)).card := Finset.card_filter_le _ _
      _ = 1 := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
  | succ L ih =>
    have hL' : L ≤ s * d := Nat.le_of_succ_le hL
    have hLlt : L < s * d := hL
    let restrict : (Fin (L + 1) → Fin m) → (Fin L → Fin m) := fun g t => g t.castSucc
    -- Every g ∈ GoodSeq R (L+1) restricts to GoodSeq R L
    have hres_mem : ∀ g ∈ GoodSeq (m := m) R (L + 1) hL, restrict g ∈ GoodSeq (m := m) R L hL' := by
      intro g hg
      simp only [GoodSeq, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      refine ⟨fun t₁ t₂ hne hblk => hg.1 t₁.castSucc t₂.castSucc (fun h => hne (Fin.castSucc_inj.mp h)) hblk, ?_⟩
      intro t ht
      obtain ⟨t', ht'lt, ht'eq⟩ := hg.2 t.castSucc ht
      have ht'_lt_L : t'.val < L := lt_trans ht'lt t.isLt
      exact ⟨⟨t'.val, ht'_lt_L⟩, ht'lt, ht'eq⟩
    -- Fiber size bound for each g₀ ∈ GoodSeq R L
    let stepBound : ℕ :=
      if ⟨L, hLlt⟩ ∈ R then s * d
      else m - (finProdFinEquiv.symm ⟨L, hLlt⟩).2.val
    have hfiber : ∀ g₀ ∈ GoodSeq (m := m) R L hL',
        ((GoodSeq (m := m) R (L + 1) hL).filter fun g => restrict g = g₀).card ≤ stepBound := by
      intro g₀ hg₀
      -- Map each g in the fiber to its last coordinate g (Fin.last L) : Fin m (injective!)
      let lastVal : (Fin (L + 1) → Fin m) → Fin m := fun g => g (Fin.last L)
      have hinj_fiber : Set.InjOn lastVal
          ((GoodSeq (m := m) R (L + 1) hL).filter fun g => restrict g = g₀ : Set (Fin (L + 1) → Fin m)) := by
        intro g₁ hg₁ g₂ hg₂ hlast
        have hr1 : restrict g₁ = g₀ := (Finset.mem_filter.mp hg₁).2
        have hr2 : restrict g₂ = g₀ := (Finset.mem_filter.mp hg₂).2
        funext i
        refine Fin.lastCases hlast (fun j => ?_) i
        have := congrFun (hr1.trans hr2.symm) j
        exact this
      have hcard_img := Finset.card_image_of_injOn hinj_fiber
      rw [← hcard_img]
      dsimp only [stepBound]
      split_ifs with hR
      · -- L ∈ R: every g (Fin.last L) is in Finset.univ.image g₀, which has card ≤ L ≤ s * d
        have hsub : ((GoodSeq (m := m) R (L + 1) hL).filter fun g => restrict g = g₀).image lastVal ⊆
            Finset.univ.image g₀ := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨g, hg, rfl⟩
          have hg_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
          have hrg : restrict g = g₀ := (Finset.mem_filter.mp hg).2
          obtain ⟨t', ht'lt, ht'eq⟩ := hg_good.2 (Fin.last L) hR
          have ht'ltL : t'.val < L := ht'lt
          refine Finset.mem_image.mpr ⟨⟨t'.val, ht'ltL⟩, Finset.mem_univ _, ?_⟩
          have : g₀ ⟨t'.val, ht'ltL⟩ = g t' := by
            rw [← hrg]; rfl
          rw [this, ht'eq]
        calc (((GoodSeq (m := m) R (L + 1) hL).filter fun g => restrict g = g₀).image lastVal).card
            ≤ (Finset.univ.image g₀).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
          _ = L := by simp
          _ ≤ s * d := hL'
      · -- L ∉ R: g (Fin.last L) avoids all g₀ t' in the same block as L, of which there are exactly b!
        let ab := finProdFinEquiv.symm ⟨L, hLlt⟩
        let sameBlk : Finset (Fin L) := Finset.univ.filter fun t' : Fin L =>
          (finProdFinEquiv.symm ⟨t'.val, lt_of_lt_of_le t'.isLt hL'⟩).1 = ab.1
        have hsub : ((GoodSeq (m := m) R (L + 1) hL).filter fun g => restrict g = g₀).image lastVal ⊆
            Finset.univ \ sameBlk.image g₀ := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨g, hg, rfl⟩
          have hg_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
          have hrg : restrict g = g₀ := (Finset.mem_filter.mp hg).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨t', ht', ht'eq⟩
          have hblk : (finProdFinEquiv.symm ⟨t'.val, lt_of_lt_of_le t'.isLt hL'⟩).1 = ab.1 :=
            (Finset.mem_filter.mp ht').2
          have hne : g t'.castSucc ≠ g (Fin.last L) :=
            hg_good.1 t'.castSucc (Fin.last L) (Fin.castSucc_ne_last t') hblk
          have hval : g t'.castSucc = g₀ t' := by rw [← hrg]
          exact hne (hval.trans ht'eq)
        have hcard_sdiff : (Finset.univ \ sameBlk.image g₀).card = m - (sameBlk.image g₀).card := by
          simp [Finset.card_sdiff]
        -- Since g₀ ∈ GoodSeq R L, g₀ is injective on sameBlk, so (sameBlk.image g₀).card = sameBlk.card
        have hinj_blk : Set.InjOn g₀ (sameBlk : Set (Fin L)) := by
          intro t₁ ht₁ t₂ ht₂ heq
          by_contra hne
          have h1 : (finProdFinEquiv.symm ⟨t₁.val, lt_of_lt_of_le t₁.isLt hL'⟩).1 = ab.1 :=
            (Finset.mem_filter.mp ht₁).2
          have h2 : (finProdFinEquiv.symm ⟨t₂.val, lt_of_lt_of_le t₂.isLt hL'⟩).1 = ab.1 :=
            (Finset.mem_filter.mp ht₂).2
          exact (Finset.mem_filter.mp hg₀).2.1 t₁ t₂ hne (h1.trans h2.symm) heq
        have himg_card : (sameBlk.image g₀).card = sameBlk.card :=
          Finset.card_image_of_injOn hinj_blk
        -- Compute sameBlk.card = ab.2.val!
        have hblk_card : sameBlk.card = ab.2.val := by
          have hd_pos : 0 < d := by
            by_contra hd0; have : d = 0 := by omega
            subst this; simp at hLlt
          have hL_eq : L = ab.1.val * d + ab.2.val := by
            have h1 : finProdFinEquiv ab = ⟨L, hLlt⟩ := Equiv.apply_symm_apply _ _
            have h2 := congrArg Fin.val h1
            simp only [finProdFinEquiv, Equiv.coe_fn_mk] at h2
            linarith
          let emb : Fin ab.2.val ↪ Fin L :=
            ⟨fun j => ⟨ab.1.val * d + j.val, by omega⟩, fun j₁ j₂ h => by
              ext; have := congrArg Fin.val h; dsimp only at this; omega⟩
          have hsame_eq : sameBlk = Finset.univ.map emb := by
            ext t
            simp only [sameBlk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
            have hdiv : (finProdFinEquiv.symm ⟨t.val, lt_of_lt_of_le t.isLt hL'⟩).1.val = t.val / d := by
              simp [finProdFinEquiv]
            constructor
            · intro h1
              have hdiv_eq : t.val / d = ab.1.val := by rw [← hdiv, h1]
              have htlt : t.val < L := t.isLt
              have hdm := Nat.div_add_mod t.val d
              have hmod : t.val % d < ab.2.val := by
                have : d * (t.val / d) = ab.1.val * d := by rw [hdiv_eq, mul_comm]
                omega
              refine ⟨⟨t.val % d, hmod⟩, ?_⟩
              ext
              change ab.1.val * d + t.val % d = t.val
              have : d * (t.val / d) = ab.1.val * d := by rw [hdiv_eq, mul_comm]
              omega
            · rintro ⟨j, hj⟩
              have htval : t.val = ab.1.val * d + j.val := (congrArg Fin.val hj).symm
              ext
              rw [hdiv, htval]
              have hjlt : j.val < d := lt_trans j.isLt ab.2.isLt
              rw [mul_comm ab.1.val d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hjlt, add_zero]
          rw [hsame_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        calc (((GoodSeq (m := m) R (L + 1) hL).filter fun g => restrict g = g₀).image lastVal).card
            ≤ (Finset.univ \ sameBlk.image g₀).card := Finset.card_le_card hsub
          _ = m - ab.2.val := by rw [hcard_sdiff, himg_card, hblk_card]
    -- Sum fiber sizes over g₀ ∈ GoodSeq R L
    have hcard_total : (GoodSeq (m := m) R (L + 1) hL).card ≤
        (GoodSeq (m := m) R L hL').card * stepBound := by
      have hpart : (GoodSeq (m := m) R (L + 1) hL).card =
          ∑ g₀ ∈ GoodSeq (m := m) R L hL',
            ((GoodSeq (m := m) R (L + 1) hL).filter fun g => restrict g = g₀).card :=
        Finset.card_eq_sum_card_fiberwise hres_mem
      rw [hpart]
      calc ∑ g₀ ∈ GoodSeq (m := m) R L hL',
              ((GoodSeq (m := m) R (L + 1) hL).filter fun g => restrict g = g₀).card
          ≤ ∑ _g₀ ∈ GoodSeq (m := m) R L hL', stepBound := Finset.sum_le_sum hfiber
        _ = (GoodSeq (m := m) R L hL').card * stepBound := by simp
    rw [Fin.prod_univ_castSucc]
    exact le_trans hcard_total (Nat.mul_le_mul_right stepBound (ih hL'))

-- Relate product of (m - b) to (m.descFactorial d) ^ s
private lemma prod_sub_fin (d m : ℕ) : ∏ b : Fin d, (m - b.val) = m.descFactorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, Nat.descFactorial_succ, mul_comm]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

private lemma prod_sub_eq_descFactorial_pow (s d m : ℕ) :
    ∏ t : Fin (s * d), (m - (finProdFinEquiv.symm t).2.val) = (m.descFactorial d) ^ s := by
  have heq : ∏ t : Fin (s * d), (m - (finProdFinEquiv.symm t).2.val) =
      ∏ p : Fin s × Fin d, (m - p.2.val) :=
    Fintype.prod_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  rw [heq, Fintype.prod_prod_type]
  simp [prod_sub_fin]

-- Ratio bound for GoodSeq at full length s * d
private lemma card_goodSeq_ratio {s d m : ℕ} (R : Finset (Fin (s * d))) (hm : 2 * d ≤ m) :
    ((GoodSeq (m := m) R (s * d) le_rfl).card : ℝ) / ((m.descFactorial d : ℝ) ^ s) ≤
      ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ R.card := by
  have hcard := card_goodSeq_le (m := m) R (s * d) le_rfl
  have hden_eq : ((m.descFactorial d : ℝ) ^ s) =
      ∏ t : Fin (s * d), ((m - (finProdFinEquiv.symm t).2.val : ℕ) : ℝ) := by
    exact_mod_cast (prod_sub_eq_descFactorial_pow s d m).symm
  have hcard_r : ((GoodSeq (m := m) R (s * d) le_rfl).card : ℝ) ≤
      ∏ t : Fin (s * d),
        if t ∈ R then ((s * d : ℕ) : ℝ)
        else ((m - (finProdFinEquiv.symm t).2.val : ℕ) : ℝ) := by
    have h1 : ((GoodSeq (m := m) R (s * d) le_rfl).card : ℝ) ≤
        ((∏ t : Fin (s * d),
          if t ∈ R then s * d else m - (finProdFinEquiv.symm t).2.val : ℕ) : ℝ) := by
      exact_mod_cast hcard
    refine le_trans h1 ?_
    rw [Nat.cast_prod]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun t _ => ?_
    split_ifs <;> simp
  rw [hden_eq]
  have hpos_den : ∀ t : Fin (s * d), (0 : ℝ) < ((m - (finProdFinEquiv.symm t).2.val : ℕ) : ℝ) := by
    intro t
    have hlt : (finProdFinEquiv.symm t).2.val < d := (finProdFinEquiv.symm t).2.isLt
    exact_mod_cast (show 0 < m - (finProdFinEquiv.symm t).2.val by omega)
  have hprod_pos : 0 < ∏ t : Fin (s * d), ((m - (finProdFinEquiv.symm t).2.val : ℕ) : ℝ) :=
    Finset.prod_pos fun t _ => hpos_den t
  calc ((GoodSeq (m := m) R (s * d) le_rfl).card : ℝ) /
        ∏ t : Fin (s * d), ((m - (finProdFinEquiv.symm t).2.val : ℕ) : ℝ)
      ≤ (∏ t : Fin (s * d),
          if t ∈ R then ((s * d : ℕ) : ℝ)
          else ((m - (finProdFinEquiv.symm t).2.val : ℕ) : ℝ)) /
        ∏ t : Fin (s * d), ((m - (finProdFinEquiv.symm t).2.val : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hcard_r hprod_pos.le
    _ = ∏ t : Fin (s * d),
          (if t ∈ R then ((s * d : ℕ) : ℝ) / ((m - (finProdFinEquiv.symm t).2.val : ℕ) : ℝ) else 1) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        split_ifs
        · rfl
        · exact div_self (hpos_den t).ne'
    _ = ∏ t ∈ R, (((s * d : ℕ) : ℝ) / ((m - (finProdFinEquiv.symm t).2.val : ℕ) : ℝ)) := by
        rw [← Finset.prod_filter]
        congr 1; ext t; simp
    _ ≤ ∏ _t ∈ R, ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) := by
        refine Finset.prod_le_prod (fun t _ => div_nonneg (by positivity) (hpos_den t).le) fun t _ => ?_
        have hlt : (finProdFinEquiv.symm t).2.val < d := (finProdFinEquiv.symm t).2.isLt
        have hhalf : (m : ℝ) / 2 ≤ ((m - (finProdFinEquiv.symm t).2.val : ℕ) : ℝ) := by
          have : m ≤ 2 * (m - (finProdFinEquiv.symm t).2.val) := by omega
          have hr : (m : ℝ) ≤ 2 * ((m - (finProdFinEquiv.symm t).2.val : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hmpos : (0 : ℝ) < (m : ℝ) := by
          have : 0 < m := by omega
          exact_mod_cast this
        rw [div_le_div_iff₀ (hpos_den t) hmpos]
        push_cast
        have hsd_nn : (0 : ℝ) ≤ (s : ℝ) * (d : ℝ) := by positivity
        nlinarith
    _ = ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ R.card := by
        rw [Finset.prod_const]

-- Count bad f : Fin n → (Fin d ↪ Fin m) for a fixed nonempty S ⊆ Fin n of size s
private lemma card_bad_for_S {n m d : ℕ} {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1)
    (hm : 2 * d ≤ m) (hd1 : 1 ≤ d) (S : Finset (Fin n)) (hs1 : 1 ≤ S.card) :
    let s := S.card
    let r := Nat.ceil (ε * (d : ℝ) * (s : ℝ))
    ((Finset.univ.filter fun f : Fin n → (Fin d ↪ Fin m) =>
        ¬ (1 - ε) * (d : ℝ) * (s : ℝ) < ((neighbors (fun u v => v ∈ Set.range (f u)) (S : Set (Fin n))).ncard : ℝ)).card : ℝ) /
      ((m.descFactorial d : ℝ) ^ n) ≤
      ((s * d).choose r : ℝ) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r := by
  intro s r
  have hrs_le : r ≤ s * d := by
    dsimp only [r]
    refine Nat.ceil_le.mpr ?_
    have hds_nn : (0 : ℝ) ≤ (d : ℝ) * (s : ℝ) := by positivity
    have : ε * ((d : ℝ) * (s : ℝ)) ≤ 1 * ((d : ℝ) * (s : ℝ)) := mul_le_mul_of_nonneg_right hε1.le hds_nn
    push_cast; linarith
  let eS : Fin s ≃ S := (S.equivFin).symm
  -- Map each f : Fin n → (Fin d ↪ Fin m) to its restriction on S as a sequence Fin (s * d) → Fin m
  let toSeq : (Fin n → (Fin d ↪ Fin m)) → (Fin (s * d) → Fin m) := fun f t =>
    f (eS (finProdFinEquiv.symm t).1).1 (finProdFinEquiv.symm t).2
  let BadS := Finset.univ.filter fun f : Fin n → (Fin d ↪ Fin m) =>
    ¬ (1 - ε) * (d : ℝ) * (s : ℝ) < ((neighbors (fun u v => v ∈ Set.range (f u)) (S : Set (Fin n))).ncard : ℝ)
  -- Every f ∈ BadS has toSeq f ∈ GoodSeq R (s * d) for some R of card r!
  have hcover : BadS ⊆ (Finset.powersetCard r (Finset.univ : Finset (Fin (s * d)))).biUnion fun R =>
      Finset.univ.filter fun f : Fin n → (Fin d ↪ Fin m) => toSeq f ∈ GoodSeq (m := m) R (s * d) le_rfl := by
    intro f hf
    have hnot : ((neighbors (fun u v => v ∈ Set.range (f u)) (S : Set (Fin n))).ncard : ℝ) ≤
        (1 - ε) * (d : ℝ) * (s : ℝ) := not_lt.mp (Finset.mem_filter.mp hf).2
    -- Identify neighbors with Finset.univ.image (toSeq f)
    have hnb_eq : (neighbors (fun u v => v ∈ Set.range (f u)) (S : Set (Fin n))) =
        ((Finset.univ.image (toSeq f) : Finset (Fin m)) : Set (Fin m)) := by
      ext v
      simp only [neighbors, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
        true_and, Set.mem_range, toSeq]
      constructor
      · rintro ⟨u, hu, b, rfl⟩
        refine ⟨finProdFinEquiv (eS.symm ⟨u, hu⟩, b), ?_⟩
        simp
      · rintro ⟨t, rfl⟩
        exact ⟨(eS (finProdFinEquiv.symm t).1).1, (eS (finProdFinEquiv.symm t).1).2,
          (finProdFinEquiv.symm t).2, rfl⟩
    have himg_card : ((Finset.univ.image (toSeq f)).card : ℝ) ≤ (1 - ε) * (d : ℝ) * (s : ℝ) := by
      rwa [hnb_eq, Set.ncard_coe_finset] at hnot
    -- Let Rep be the set of repeat indices t : Fin (s * d)
    let Rep : Finset (Fin (s * d)) := Finset.univ.filter fun t : Fin (s * d) =>
      ∃ t' : Fin (s * d), t' < t ∧ toSeq f t' = toSeq f t
    let NonRep : Finset (Fin (s * d)) := Finset.univ.filter fun t : Fin (s * d) =>
      ¬ ∃ t' : Fin (s * d), t' < t ∧ toSeq f t' = toSeq f t
    -- NonRep maps injectively into Finset.univ.image (toSeq f), so NonRep.card ≤ (image (toSeq f)).card
    have hnonrep_le : NonRep.card ≤ (Finset.univ.image (toSeq f)).card := by
      have hinj : Set.InjOn (toSeq f) (NonRep : Set (Fin (s * d))) := by
        intro t₁ ht₁ t₂ ht₂ heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (Finset.mem_filter.mp ht₂).2 ⟨t₁, hlt, heq⟩
        · exact (Finset.mem_filter.mp ht₁).2 ⟨t₂, hgt, heq.symm⟩
      calc NonRep.card = (NonRep.image (toSeq f)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.image (toSeq f)).card := Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
    have hsplit : Rep.card + NonRep.card = s * d := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (s * d)))
        (fun t => ∃ t' : Fin (s * d), t' < t ∧ toSeq f t' = toSeq f t) (fun _ => (1 : ℕ))
      simpa [Rep, NonRep] using h1
    have hr_le_rep : r ≤ Rep.card := by
      dsimp only [r]
      refine Nat.ceil_le.mpr ?_
      have h1 : (Rep.card : ℝ) + (NonRep.card : ℝ) = (s : ℝ) * (d : ℝ) := by exact_mod_cast hsplit
      have h2 : (NonRep.card : ℝ) ≤ (Finset.univ.image (toSeq f)).card := by exact_mod_cast hnonrep_le
      linarith
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hr_le_rep
    refine Finset.mem_biUnion.mpr ⟨R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hRcard⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodSeq]
    constructor
    · intro t₁ t₂ hne hblk heq
      have h12 : (finProdFinEquiv.symm t₁).2 ≠ (finProdFinEquiv.symm t₂).2 := by
        intro h2
        apply hne
        have hp : finProdFinEquiv.symm t₁ = finProdFinEquiv.symm t₂ := Prod.ext hblk h2
        exact finProdFinEquiv.symm.injective hp
      dsimp only [toSeq] at heq
      rw [hblk] at heq
      exact h12 ((f (eS (finProdFinEquiv.symm t₂).1).1).injective heq)
    · intro t ht
      exact (Finset.mem_filter.mp (hRsub ht)).2
  -- For each R of card r, count f with toSeq f ∈ GoodSeq R (s * d)
  have hper_R : ∀ R ∈ Finset.powersetCard r (Finset.univ : Finset (Fin (s * d))),
      ((Finset.univ.filter fun f : Fin n → (Fin d ↪ Fin m) =>
          toSeq f ∈ GoodSeq (m := m) R (s * d) le_rfl).card : ℝ) / ((m.descFactorial d : ℝ) ^ n) ≤
        ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r := by
    intro R hR
    have hRcard : R.card = r := (Finset.mem_powersetCard.mp hR).2
    -- Split f into (toSeq f, f|_{Sᶜ})
    let splitF : (Fin n → (Fin d ↪ Fin m)) →
        (Fin (s * d) → Fin m) × ((u : {x : Fin n // x ∉ S}) → (Fin d ↪ Fin m)) :=
      fun f => (toSeq f, fun u => f u.1)
    have hsplit_inj : Function.Injective splitF := by
      intro f₁ f₂ heq
      have h1 : toSeq f₁ = toSeq f₂ := congrArg Prod.fst heq
      have h2 : (fun u : {x : Fin n // x ∉ S} => f₁ u.1) = (fun u => f₂ u.1) := congrArg Prod.snd heq
      funext u
      by_cases hu : u ∈ S
      · ext b
        have ht := congrFun h1 (finProdFinEquiv (eS.symm ⟨u, hu⟩, b))
        dsimp only [toSeq] at ht
        rw [Equiv.symm_apply_apply] at ht
        exact congrArg Fin.val (by simpa using ht)
      · exact congrFun h2 ⟨u, hu⟩
    have hcard_le : (Finset.univ.filter fun f : Fin n → (Fin d ↪ Fin m) =>
          toSeq f ∈ GoodSeq (m := m) R (s * d) le_rfl).card ≤
        (GoodSeq (m := m) R (s * d) le_rfl).card * (m.descFactorial d) ^ (n - s) := by
      let A := Finset.univ.filter fun f : Fin n → (Fin d ↪ Fin m) =>
        toSeq f ∈ GoodSeq (m := m) R (s * d) le_rfl
      have hsub : A.image splitF ⊆ (GoodSeq (m := m) R (s * d) le_rfl) ×ˢ Finset.univ := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hf).2, Finset.mem_univ _⟩
      have h1 : A.card ≤ ((GoodSeq (m := m) R (s * d) le_rfl) ×ˢ
          (Finset.univ : Finset ((u : {x : Fin n // x ∉ S}) → (Fin d ↪ Fin m)))).card := by
        rw [← Finset.card_image_of_injective A hsplit_inj]
        exact Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_embedding_eq,
        Fintype.card_fin, Fintype.card_fin] at h1
      have hcompl : Fintype.card {x : Fin n // x ∉ S} = n - s := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      rwa [hcompl] at h1
    have hsn : s ≤ n := by
      calc s = S.card := rfl
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    have hdesc_pos : (0 : ℝ) < (m.descFactorial d : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    have hpow_split : (m.descFactorial d : ℝ) ^ n =
        (m.descFactorial d : ℝ) ^ s * (m.descFactorial d : ℝ) ^ (n - s) := by
      rw [← pow_add, Nat.add_sub_of_le hsn]
    have hcard_r : ((Finset.univ.filter fun f : Fin n → (Fin d ↪ Fin m) =>
          toSeq f ∈ GoodSeq (m := m) R (s * d) le_rfl).card : ℝ) ≤
        ((GoodSeq (m := m) R (s * d) le_rfl).card : ℝ) * ((m.descFactorial d : ℝ) ^ (n - s)) := by
      exact_mod_cast hcard_le
    rw [hpow_split]
    calc ((Finset.univ.filter fun f : Fin n → (Fin d ↪ Fin m) =>
            toSeq f ∈ GoodSeq (m := m) R (s * d) le_rfl).card : ℝ) /
          ((m.descFactorial d : ℝ) ^ s * (m.descFactorial d : ℝ) ^ (n - s))
        ≤ (((GoodSeq (m := m) R (s * d) le_rfl).card : ℝ) * ((m.descFactorial d : ℝ) ^ (n - s))) /
          ((m.descFactorial d : ℝ) ^ s * (m.descFactorial d : ℝ) ^ (n - s)) :=
          div_le_div_of_nonneg_right hcard_r (by positivity)
      _ = ((GoodSeq (m := m) R (s * d) le_rfl).card : ℝ) / ((m.descFactorial d : ℝ) ^ s) := by
          rw [mul_div_mul_right _ _ (by positivity)]
      _ ≤ ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ R.card := card_goodSeq_ratio R hm
      _ = ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r := by rw [hRcard]
  have hdesc_pos : (0 : ℝ) < (m.descFactorial d : ℝ) ^ n := by
    have : 0 < m.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
    positivity
  have hbiu : (BadS.card : ℝ) ≤ ∑ R ∈ Finset.powersetCard r (Finset.univ : Finset (Fin (s * d))),
      ((Finset.univ.filter fun f : Fin n → (Fin d ↪ Fin m) =>
        toSeq f ∈ GoodSeq (m := m) R (s * d) le_rfl).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  calc (BadS.card : ℝ) / ((m.descFactorial d : ℝ) ^ n)
      ≤ (∑ R ∈ Finset.powersetCard r (Finset.univ : Finset (Fin (s * d))),
          ((Finset.univ.filter fun f : Fin n → (Fin d ↪ Fin m) =>
            toSeq f ∈ GoodSeq (m := m) R (s * d) le_rfl).card : ℝ)) / ((m.descFactorial d : ℝ) ^ n) :=
        div_le_div_of_nonneg_right hbiu hdesc_pos.le
    _ = ∑ R ∈ Finset.powersetCard r (Finset.univ : Finset (Fin (s * d))),
          (((Finset.univ.filter fun f : Fin n → (Fin d ↪ Fin m) =>
            toSeq f ∈ GoodSeq (m := m) R (s * d) le_rfl).card : ℝ) / ((m.descFactorial d : ℝ) ^ n)) :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _R ∈ Finset.powersetCard r (Finset.univ : Finset (Fin (s * d))),
          ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r := Finset.sum_le_sum hper_R
    _ = ((s * d).choose r : ℝ) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

-- Pure real inequality for the s-th union bound term
private lemma term_s_bound {n k m d s : ℕ} {ε : ℝ}
    (hkn : 2 * k ≤ n) (hε0 : 0 < ε) (hs1 : 1 ≤ s) (hsk : s ≤ k)
    (hεd_ge : Real.log ((n : ℝ) / (k : ℝ)) + 2 ≤ ε * (d : ℝ))
    (hεd_ge1 : 1 ≤ ε * (d : ℝ)) (hd1 : 1 ≤ d)
    (hm_ge : 20 * (k : ℝ) * (d : ℝ) / ε ≤ (m : ℝ)) (hm_2d : 2 * d ≤ m) :
    let r := Nat.ceil (ε * (d : ℝ) * (s : ℝ))
    (n.choose s : ℝ) * (((s * d).choose r : ℝ) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r) ≤
      (Real.exp (-1)) ^ s := by
  intro r
  have hk1 : 1 ≤ k := le_trans hs1 hsk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hr_ge : ε * (d : ℝ) * (s : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr1 : 1 ≤ r := by
    have hpos : (0 : ℝ) < ε * (d : ℝ) * (s : ℝ) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hcn := choose_le_exp_pow n s hs1
  have hcsd := choose_le_exp_pow (s * d) r hr1
  have hsd_r : Real.exp 1 * ((s * d : ℕ) : ℝ) / (r : ℝ) ≤ Real.exp 1 / ε := by
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    rw [div_le_div_iff₀ hrpos hε0]
    push_cast
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hprod_r : ((s * d).choose r : ℝ) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r ≤
      ((s : ℝ) / (k : ℝ) * Real.exp (-1)) ^ r := by
    have hbase_le : (Real.exp 1 * ((s * d : ℕ) : ℝ) / (r : ℝ)) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ≤
        (s : ℝ) / (k : ℝ) * Real.exp (-1) := by
      have h1 : (Real.exp 1 * ((s * d : ℕ) : ℝ) / (r : ℝ)) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ≤
          (Real.exp 1 / ε) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hsd_r (by positivity)
      have h2 : (Real.exp 1 / ε) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ≤
          (s : ℝ) / (k : ℝ) * (Real.exp 1 / 10) := by
        have hεm : 20 * (k : ℝ) * (d : ℝ) ≤ ε * (m : ℝ) := by
          have := mul_le_mul_of_nonneg_left hm_ge hε0.le
          rwa [mul_div_cancel₀ _ hε0.ne'] at this
        have hlhs : (Real.exp 1 / ε) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) =
            (2 * Real.exp 1 * (s : ℝ) * (d : ℝ)) / (ε * (m : ℝ)) := by ring
        have hrhs : (s : ℝ) / (k : ℝ) * (Real.exp 1 / 10) =
            (Real.exp 1 * (s : ℝ)) / (10 * (k : ℝ)) := by ring
        rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < Real.exp 1 * (s : ℝ) := by positivity
        nlinarith
      have h3 : Real.exp 1 / 10 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp 1 * Real.exp 1 < 9 := by nlinarith [Real.exp_pos 1]
        have hinv : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos 1).ne'
        have : Real.exp 1 * (Real.exp 1 * (Real.exp 1)⁻¹) = Real.exp 1 := by rw [hinv, mul_one]
        nlinarith [inv_pos.mpr (Real.exp_pos 1)]
      exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left h3 (by positivity))
    calc ((s * d).choose r : ℝ) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r
        ≤ (Real.exp 1 * ((s * d : ℕ) : ℝ) / (r : ℝ)) ^ r * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r :=
          mul_le_mul_of_nonneg_right hcsd (by positivity)
      _ = ((Real.exp 1 * ((s * d : ℕ) : ℝ) / (r : ℝ)) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ))) ^ r :=
          (mul_pow _ _ _).symm
      _ ≤ ((s : ℝ) / (k : ℝ) * Real.exp (-1)) ^ r :=
          pow_le_pow_left₀ (by positivity) hbase_le r
  have hbase_le1 : (s : ℝ) / (k : ℝ) * Real.exp (-1) ≤ 1 := by
    have hsk_le1 : (s : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (by exact_mod_cast hsk)
    have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith [Real.exp_pos (-1)]
  have hbase_pos : 0 < (s : ℝ) / (k : ℝ) * Real.exp (-1) := by positivity
  have hrpow_le : ((s : ℝ) / (k : ℝ) * Real.exp (-1)) ^ r ≤
      ((s : ℝ) / (k : ℝ) * Real.exp (-1)) ^ (ε * (d : ℝ) * (s : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 hr_ge
  have hrpow_split : ((s : ℝ) / (k : ℝ) * Real.exp (-1)) ^ (ε * (d : ℝ) * (s : ℝ)) =
      (((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ)) * Real.exp (-(ε * (d : ℝ)))) ^ s := by
    rw [← Real.rpow_natCast, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.exp_mul, ← Real.exp_mul]
    congr 2; ring
  have hsk_pow : ((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ)) ≤ (s : ℝ) / (k : ℝ) := by
    have hsk_le1 : (s : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (by exact_mod_cast hsk)
    calc ((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ))
        ≤ ((s : ℝ) / (k : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) hsk_le1 hεd_ge1
      _ = (s : ℝ) / (k : ℝ) := Real.rpow_one _
  have hexp_bound : Real.exp (-(ε * (d : ℝ))) ≤ ((k : ℝ) / (n : ℝ)) * Real.exp (-2) := by
    have hneg : -(ε * (d : ℝ)) ≤ -(Real.log ((n : ℝ) / (k : ℝ))) + (-2) := by linarith
    calc Real.exp (-(ε * (d : ℝ)))
        ≤ Real.exp (-(Real.log ((n : ℝ) / (k : ℝ))) + (-2)) := Real.exp_le_exp.mpr hneg
      _ = Real.exp (-(Real.log ((n : ℝ) / (k : ℝ)))) * Real.exp (-2) := Real.exp_add _ _
      _ = ((k : ℝ) / (n : ℝ)) * Real.exp (-2) := by
          rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) / (k : ℝ)), inv_div]
  have hcomb_base : (Real.exp 1 * (n : ℝ) / (s : ℝ)) *
      (((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ)) * Real.exp (-(ε * (d : ℝ)))) ≤ Real.exp (-1) := by
    have h1 : ((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ)) * Real.exp (-(ε * (d : ℝ))) ≤
        ((s : ℝ) / (k : ℝ)) * (((k : ℝ) / (n : ℝ)) * Real.exp (-2)) :=
      mul_le_mul hsk_pow hexp_bound (Real.exp_pos _).le (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.exp 1 * (n : ℝ) / (s : ℝ))
    have heq : (Real.exp 1 * (n : ℝ) / (s : ℝ)) *
        (((s : ℝ) / (k : ℝ)) * (((k : ℝ) / (n : ℝ)) * Real.exp (-2))) = Real.exp (-1) := by
      have hsimp : (Real.exp 1 * (n : ℝ) / (s : ℝ)) * (((s : ℝ) / (k : ℝ)) * (((k : ℝ) / (n : ℝ)) * Real.exp (-2))) =
          Real.exp 1 * Real.exp (-2) := by field_simp [hspos.ne', hkpos.ne', hnpos.ne']
      rw [hsimp, ← Real.exp_add]; norm_num
    linarith
  calc (n.choose s : ℝ) * (((s * d).choose r : ℝ) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r)
      ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * (((s : ℝ) / (k : ℝ) * Real.exp (-1)) ^ r) :=
        mul_le_mul hcn hprod_r (by positivity) (by positivity)
    _ ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
        ((((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ)) * Real.exp (-(ε * (d : ℝ)))) ^ s) :=
        mul_le_mul_of_nonneg_left (hrpow_split ▸ hrpow_le) (by positivity)
    _ = ((Real.exp 1 * (n : ℝ) / (s : ℝ)) *
        (((s : ℝ) / (k : ℝ)) ^ (ε * (d : ℝ)) * Real.exp (-(ε * (d : ℝ))))) ^ s :=
        (mul_pow _ _ _).symm
    _ ≤ (Real.exp (-1)) ^ s := pow_le_pow_left₀ (by positivity) hcomb_base s

private lemma main_proof : type_of% @OMA.S_mo_169123.main := by
  refine ⟨10, 220, by norm_num, by norm_num, ?_⟩
  intro n k ε hk2 hkn hε0 hε1
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hnk_ge2 : (2 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hkpos]; exact_mod_cast hkn
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog_ge : (1 / 2 : ℝ) < Real.log ((n : ℝ) / (k : ℝ)) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hnk_ge2)
  have hlog_pos : 0 < Real.log ((n : ℝ) / (k : ℝ)) := by linarith
  let d : ℕ := Nat.ceil ((Real.log ((n : ℝ) / (k : ℝ)) + 2) / ε)
  let m : ℕ := Nat.ceil (20 * (k : ℝ) * (d : ℝ) / ε)
  have hd_ge : (Real.log ((n : ℝ) / (k : ℝ)) + 2) / ε ≤ (d : ℝ) := Nat.le_ceil _
  have hεd_ge : Real.log ((n : ℝ) / (k : ℝ)) + 2 ≤ ε * (d : ℝ) := by
    have := mul_le_mul_of_nonneg_left hd_ge hε0.le
    rwa [mul_div_cancel₀ _ hε0.ne'] at this
  have hεd_ge1 : 1 ≤ ε * (d : ℝ) := by linarith
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have : d = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at hεd_ge1
    linarith
  have hd_le : (d : ℝ) ≤ 10 * Real.log ((n : ℝ) / (k : ℝ)) / ε := by
    have hlt : (d : ℝ) < (Real.log ((n : ℝ) / (k : ℝ)) + 2) / ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [le_div_iff₀ hε0]
    have hmul : (d : ℝ) * ε < Real.log ((n : ℝ) / (k : ℝ)) + 2 + ε := by
      have := mul_lt_mul_of_pos_right hlt hε0
      rw [add_mul, div_mul_cancel₀ _ hε0.ne', one_mul] at this
      exact this
    linarith
  have hm_ge : 20 * (k : ℝ) * (d : ℝ) / ε ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ 220 * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) / ε ^ 2 := by
    have hlt : (m : ℝ) < 20 * (k : ℝ) * (d : ℝ) / ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [le_div_iff₀ (sq_pos_of_pos hε0)]
    have hmul : (m : ℝ) * ε ^ 2 < 20 * (k : ℝ) * (d : ℝ) * ε + ε ^ 2 := by
      have := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hε0)
      have hdiv : 20 * (k : ℝ) * (d : ℝ) / ε * ε ^ 2 = 20 * (k : ℝ) * (d : ℝ) * ε := by
        field_simp [hε0.ne']
      rw [add_mul, hdiv, one_mul] at this
      exact this
    have hdε : (d : ℝ) * ε ≤ 10 * Real.log ((n : ℝ) / (k : ℝ)) := (le_div_iff₀ hε0).mp hd_le
    have h1 : 20 * (k : ℝ) * (d : ℝ) * ε ≤ 200 * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hdε (by positivity : (0 : ℝ) ≤ 20 * (k : ℝ))
      linarith
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have h2 : ε ^ 2 ≤ 20 * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by nlinarith
    linarith
  have hm_2d : 2 * d ≤ m := by
    have h1 : (2 * d : ℝ) ≤ (m : ℝ) := by
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hd_r : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have h20 : 2 * (d : ℝ) ≤ 20 * (k : ℝ) * (d : ℝ) / ε := by
        rw [le_div_iff₀ hε0]; nlinarith
      linarith
    exact_mod_cast h1
  -- Union bound over all nonempty S ⊆ Fin n with S.card ≤ k
  let BadS : Finset (Fin n) → Finset (Fin n → (Fin d ↪ Fin m)) := fun S =>
    Finset.univ.filter fun f : Fin n → (Fin d ↪ Fin m) =>
      ¬ (1 - ε) * (d : ℝ) * (S.card : ℝ) <
        ((neighbors (fun u v => v ∈ Set.range (f u)) (S : Set (Fin n))).ncard : ℝ)
  let AllBad : Finset (Fin n → (Fin d ↪ Fin m)) :=
    (Finset.Icc 1 k).biUnion fun s =>
      (Finset.powersetCard s (Finset.univ : Finset (Fin n))).biUnion fun S => BadS S
  have hAllBad_lt : (AllBad.card : ℝ) < ((m.descFactorial d : ℝ) ^ n) := by
    have hdesc_pos : (0 : ℝ) < (m.descFactorial d : ℝ) ^ n := by
      have : 0 < m.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
      positivity
    rw [← div_lt_one hdesc_pos]
    have hterm_s : ∀ s ∈ Finset.Icc 1 k,
        ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
          ((BadS S).card : ℝ) / ((m.descFactorial d : ℝ) ^ n) ≤ (Real.exp (-1)) ^ s := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsk : s ≤ k := (Finset.mem_Icc.mp hs).2
      let r := Nat.ceil (ε * (d : ℝ) * (s : ℝ))
      have hperS : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
          ((BadS S).card : ℝ) / ((m.descFactorial d : ℝ) ^ n) ≤
          ((s * d).choose r : ℝ) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r := by
        intro S hS
        have hSc : S.card = s := (Finset.mem_powersetCard.mp hS).2
        have hb := card_bad_for_S (m := m) (d := d) hε0 hε1 hm_2d hd1 S (hSc ▸ hs1)
        simpa [BadS, hSc, r] using hb
      have hsum_S : ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
          ((BadS S).card : ℝ) / ((m.descFactorial d : ℝ) ^ n) ≤
          (n.choose s : ℝ) * (((s * d).choose r : ℝ) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r) := by
        calc _ ≤ ∑ _S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
              (((s * d).choose r : ℝ) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r) :=
              Finset.sum_le_sum hperS
          _ = (n.choose s : ℝ) * (((s * d).choose r : ℝ) * ((2 * (s : ℝ) * (d : ℝ)) / (m : ℝ)) ^ r) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_trans hsum_S (term_s_bound hkn hε0 hs1 hsk hεd_ge hεd_ge1 hd1 hm_ge hm_2d)
    have hcard_biu : (AllBad.card : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 k, ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
          ((BadS S).card : ℝ) := by
      have h1 : AllBad.card ≤ ∑ s ∈ Finset.Icc 1 k,
          ((Finset.powersetCard s (Finset.univ : Finset (Fin n))).biUnion fun S => BadS S).card :=
        Finset.card_biUnion_le
      have h2 : ∀ s ∈ Finset.Icc 1 k,
          ((Finset.powersetCard s (Finset.univ : Finset (Fin n))).biUnion fun S => BadS S).card ≤
          ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)), (BadS S).card :=
        fun _ _ => Finset.card_biUnion_le
      exact_mod_cast le_trans h1 (Finset.sum_le_sum h2)
    have hsum_geom : ∑ s ∈ Finset.Icc 1 k, (Real.exp (-1)) ^ s < 1 := by
      have hle_half : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        have := Real.exp_one_gt_d9; linarith
      have h1 : ∑ s ∈ Finset.Icc 1 k, (Real.exp (-1)) ^ s ≤ ∑ s ∈ Finset.Icc 1 k, ((1 / 2 : ℝ) ^ s) :=
        Finset.sum_le_sum fun s _ => pow_le_pow_left₀ (Real.exp_pos _).le hle_half.le s
      have h2_all : ∀ t : ℕ, ∑ s ∈ Finset.Icc 1 t, ((1 / 2 : ℝ) ^ s) = 1 - (1 / 2 : ℝ) ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), iht, pow_succ]
          ring
      have h2 : ∑ s ∈ Finset.Icc 1 k, ((1 / 2 : ℝ) ^ s) = 1 - (1 / 2 : ℝ) ^ k := h2_all k
      have h3 : 0 < (1 / 2 : ℝ) ^ k := by positivity
      linarith
    calc (AllBad.card : ℝ) / ((m.descFactorial d : ℝ) ^ n)
        ≤ (∑ s ∈ Finset.Icc 1 k, ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
            ((BadS S).card : ℝ)) / ((m.descFactorial d : ℝ) ^ n) :=
          div_le_div_of_nonneg_right hcard_biu hdesc_pos.le
      _ = ∑ s ∈ Finset.Icc 1 k, ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
            (((BadS S).card : ℝ) / ((m.descFactorial d : ℝ) ^ n)) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _
      _ ≤ ∑ s ∈ Finset.Icc 1 k, (Real.exp (-1)) ^ s := Finset.sum_le_sum hterm_s
      _ < 1 := hsum_geom
  -- Therefore there exists f ∉ AllBad!
  have hcard_univ : (Finset.univ : Finset (Fin n → (Fin d ↪ Fin m))).card = (m.descFactorial d) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have hex_good : ∃ f : Fin n → (Fin d ↪ Fin m), f ∉ AllBad := by
    by_contra hall
    push Not at hall
    have heq : AllBad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq, hcard_univ] at hAllBad_lt
    have : ((m.descFactorial d ^ n : ℕ) : ℝ) = (m.descFactorial d : ℝ) ^ n := by push_cast; rfl
    linarith
  obtain ⟨f, hf_good⟩ := hex_good
  refine ⟨m, d, fun u v => v ∈ Set.range (f u), hd_le, hm_le, ?_, ?_, ?_⟩
  · intro hlt
    have hmr : (m : ℝ) < (n : ℝ) := lt_of_le_of_lt hm_le hlt
    exact_mod_cast hmr
  · intro u
    change (Set.range (f u)).ncard = d
    rw [Set.ncard_range_of_injective (f u).injective, Nat.card_fin]
  · intro S hSne hSk
    have hfin : S.Finite := Set.toFinite S
    let Sf : Finset (Fin n) := hfin.toFinset
    have hSf_coe : (Sf : Set (Fin n)) = S := hfin.coe_toFinset
    have hSf_card : Sf.card = S.ncard := by rw [← Set.ncard_coe_finset, hSf_coe]
    have hSf_pos : 1 ≤ Sf.card := Finset.one_le_card.mpr (hfin.toFinset_nonempty.mpr hSne)
    have hnot_bad : f ∉ BadS Sf := by
      intro hmem
      apply hf_good
      exact Finset.mem_biUnion.mpr ⟨Sf.card, Finset.mem_Icc.mpr ⟨hSf_pos, hSf_card ▸ hSk⟩,
        Finset.mem_biUnion.mpr ⟨Sf, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hmem⟩⟩
    have hgood : (1 - ε) * (d : ℝ) * (Sf.card : ℝ) <
        ((neighbors (fun u v => v ∈ Set.range (f u)) (Sf : Set (Fin n))).ncard : ℝ) := by
      by_contra hnot
      exact hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    rwa [hSf_coe, hSf_card] at hgood

end OMA.S_mo_169123.Proof

theorem OMA.solution : type_of% @OMA.S_mo_169123.main :=
  OMA.S_mo_169123.Proof.main_proof
