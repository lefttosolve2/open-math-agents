import OMAStatements.S_mo_317144

open OMA.S_mo_317144

namespace OMA.P_mo_317144

private lemma mem_lieSubgen_left {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) (x y : L) : x ∈ lieSubgen K L br x y :=
  Submodule.mem_sInf.mpr fun _ hS => hS.1

private lemma mem_lieSubgen_right {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) (x y : L) : y ∈ lieSubgen K L br x y :=
  Submodule.mem_sInf.mpr fun _ hS => hS.2.1

private lemma br_mem_lieSubgen {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) {x y u v : L}
    (hu : u ∈ lieSubgen K L br x y) (hv : v ∈ lieSubgen K L br x y) :
    br u v ∈ lieSubgen K L br x y :=
  Submodule.mem_sInf.mpr fun S hS =>
    hS.2.2 u (Submodule.mem_sInf.mp hu S hS) v (Submodule.mem_sInf.mp hv S hS)

private lemma general_graded_2gen {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) (G : ℤ → Submodule K L)
    (hG : ∀ i j, ∀ u ∈ G i, ∀ v ∈ G j, br u v ∈ G (i + j)) :
    (∀ (a b : ℤ) (x y : L), x ∈ G a → y ∈ G b →
       lieSubgen K L br x y ≤ ⨆ p : ℕ, ⨆ q : ℕ, if 1 ≤ p + q then G ((p : ℤ) * a + (q : ℤ) * b) else ⊥) ∧
    (∀ (M : ℕ), (⨆ k : ℤ, G k) = ⊤ → (∀ k : ℤ, k ≤ 0 ∨ (M : ℤ) < k → G k = ⊥) →
       lowerCentral K L br M = ⊥) ∧
    (∀ (M : ℕ), (⨆ k : ℤ, G k) = ⊤ → (∀ k : ℤ, k < 0 ∨ (M : ℤ) < k → G k = ⊥) →
       (∀ u ∈ G 0, ∀ v ∈ G 0, br u v = 0) →
       derivedSeries K L br (M + 1) = ⊥) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b x y hx hy
    let T : Submodule K L :=
      ⨆ p : ℕ, ⨆ q : ℕ, if 1 ≤ p + q then G ((p : ℤ) * a + (q : ℤ) * b) else ⊥
    refine sInf_le ⟨?_, ?_, ?_⟩
    · refine Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem 0 ?_)
      simp only [le_refl, ↓reduceIte, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
      exact hx
    · refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem 1 ?_)
      simp only [le_refl, ↓reduceIte, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
      exact hy
    · intro u hu v hv
      refine Submodule.iSup_induction (motive := fun u => br u v ∈ T) _ hu
        (fun p₁ u₁ hu₁ => ?_) (by simp) (fun _ _ => by simp_all [map_add, Submodule.add_mem])
      refine Submodule.iSup_induction (motive := fun u => br u v ∈ T) _ hu₁
        (fun q₁ u₂ hu₂ => ?_) (by simp) (fun _ _ => by simp_all [map_add, Submodule.add_mem])
      by_cases h1 : 1 ≤ p₁ + q₁
      · simp only [h1, ↓reduceIte] at hu₂
        refine Submodule.iSup_induction (motive := fun v => br u₂ v ∈ T) _ hv
          (fun p₂ v₁ hv₁ => ?_) (by simp) (fun _ _ => by simp_all [map_add, Submodule.add_mem])
        refine Submodule.iSup_induction (motive := fun v => br u₂ v ∈ T) _ hv₁
          (fun q₂ v₂ hv₂ => ?_) (by simp) (fun _ _ => by simp_all [map_add, Submodule.add_mem])
        by_cases h2 : 1 ≤ p₂ + q₂
        · simp only [h2, ↓reduceIte] at hv₂
          refine Submodule.mem_iSup_of_mem (p₁ + p₂) (Submodule.mem_iSup_of_mem (q₁ + q₂) ?_)
          have h12 : 1 ≤ (p₁ + p₂) + (q₁ + q₂) := by omega
          simp only [h12, ↓reduceIte]
          have hdeg : ((p₁ + p₂ : ℕ) : ℤ) * a + ((q₁ + q₂ : ℕ) : ℤ) * b =
              ((p₁ : ℤ) * a + (q₁ : ℤ) * b) + ((p₂ : ℤ) * a + (q₂ : ℤ) * b) := by
            push_cast
            ring
          rw [hdeg]
          exact hG _ _ u₂ hu₂ v₂ hv₂
        · simp only [h2, ↓reduceIte, Submodule.mem_bot] at hv₂
          subst hv₂
          simp
      · simp only [h1, ↓reduceIte, Submodule.mem_bot] at hu₂
        subst hu₂
        simp
  · intro M htop hvan
    have h_step : ∀ n : ℕ, lowerCentral K L br n ≤ ⨆ k : ℤ, if (n : ℤ) + 1 ≤ k then G k else ⊥ := by
      intro n
      induction n with
      | zero =>
          rw [lowerCentral, ← htop]
          refine iSup_le fun k => ?_
          by_cases hk : (0 : ℤ) + 1 ≤ k
          · have hk1 : (1 : ℤ) ≤ k := by omega
            refine le_iSup_of_le k ?_
            simp [hk1]
          · have hle0 : k ≤ 0 := by omega
            rw [hvan k (Or.inl hle0)]
            exact bot_le
      | succ n ihn =>
          rw [lowerCentral, Submodule.span_le]
          rintro z ⟨u, v, hv, rfl⟩
          have hu_top : u ∈ (⨆ i : ℤ, G i) := by rw [htop]; trivial
          have hv_ind : v ∈ ⨆ j : ℤ, if (n : ℤ) + 1 ≤ j then G j else ⊥ := ihn hv
          let T : Submodule K L := ⨆ k : ℤ, if ((n + 1 : ℕ) : ℤ) + 1 ≤ k then G k else ⊥
          change br u v ∈ T
          refine Submodule.iSup_induction (motive := fun u => br u v ∈ T) _ hu_top
            (fun i u₁ hui => ?_) (by simp)
            (fun _ _ ha hb => by rw [map_add, LinearMap.add_apply]; exact T.add_mem ha hb)
          by_cases hi : i ≤ 0
          · rw [hvan i (Or.inl hi), Submodule.mem_bot] at hui
            subst hui
            simp
          · refine Submodule.iSup_induction (motive := fun v => br u₁ v ∈ T) _ hv_ind
              (fun j v₁ hvj => ?_) (by simp)
              (fun _ _ ha hb => by rw [map_add]; exact T.add_mem ha hb)
            by_cases hj : (n : ℤ) + 1 ≤ j
            · simp only [hj, ↓reduceIte] at hvj
              refine Submodule.mem_iSup_of_mem (i + j) ?_
              have hij : ((n + 1 : ℕ) : ℤ) + 1 ≤ i + j := by omega
              simp only [hij, ↓reduceIte]
              exact hG i j u₁ hui v₁ hvj
            · simp only [hj, ↓reduceIte, Submodule.mem_bot] at hvj
              subst hvj
              simp
    refine le_bot_iff.mp (le_trans (h_step M) (iSup_le fun k => ?_))
    by_cases hk : (M : ℤ) + 1 ≤ k
    · simp only [hk, ↓reduceIte]
      rw [hvan k (Or.inr (by omega))]
    · simp [hk]
  · intro M htop hvan h0ab
    have h_step : ∀ n : ℕ, derivedSeries K L br (n + 1) ≤ ⨆ k : ℤ, if (n : ℤ) + 1 ≤ k then G k else ⊥ := by
      intro n
      induction n with
      | zero =>
          rw [derivedSeries, commSubmod, Submodule.span_le]
          rintro z ⟨u, _, v, _, rfl⟩
          have hu_top : u ∈ (⨆ i : ℤ, G i) := by rw [htop]; trivial
          have hv_top : v ∈ (⨆ j : ℤ, G j) := by rw [htop]; trivial
          let T : Submodule K L := ⨆ k : ℤ, if (0 : ℕ) + 1 ≤ k then G k else ⊥
          change br u v ∈ T
          refine Submodule.iSup_induction (motive := fun u => br u v ∈ T) _ hu_top
            (fun i u₁ hui => ?_) (by simp)
            (fun _ _ ha hb => by rw [map_add, LinearMap.add_apply]; exact T.add_mem ha hb)
          by_cases hi_neg : i < 0
          · rw [hvan i (Or.inl hi_neg), Submodule.mem_bot] at hui
            subst hui
            simp
          · refine Submodule.iSup_induction (motive := fun v => br u₁ v ∈ T) _ hv_top
              (fun j v₁ hvj => ?_) (by simp)
              (fun _ _ ha hb => by rw [map_add]; exact T.add_mem ha hb)
            by_cases hj_neg : j < 0
            · rw [hvan j (Or.inl hj_neg), Submodule.mem_bot] at hvj
              subst hvj
              simp
            · by_cases hboth0 : i = 0 ∧ j = 0
              · rcases hboth0 with ⟨rfl, rfl⟩
                rw [h0ab u₁ hui v₁ hvj]
                exact T.zero_mem
              · refine Submodule.mem_iSup_of_mem (i + j) ?_
                have hij : (0 : ℤ) + 1 ≤ i + j := by omega
                simp only [Nat.cast_zero, hij, ↓reduceIte]
                exact hG i j u₁ hui v₁ hvj
      | succ n ihn =>
          rw [derivedSeries, commSubmod, Submodule.span_le]
          rintro z ⟨u, hu, v, hv, rfl⟩
          have hu_ind := ihn hu
          have hv_ind := ihn hv
          let T : Submodule K L := ⨆ k : ℤ, if ((n + 1 : ℕ) : ℤ) + 1 ≤ k then G k else ⊥
          change br u v ∈ T
          refine Submodule.iSup_induction (motive := fun u => br u v ∈ T) _ hu_ind
            (fun i u₁ hui => ?_) (by simp)
            (fun _ _ ha hb => by rw [map_add, LinearMap.add_apply]; exact T.add_mem ha hb)
          by_cases hi : (n : ℤ) + 1 ≤ i
          · simp only [hi, ↓reduceIte] at hui
            refine Submodule.iSup_induction (motive := fun v => br u₁ v ∈ T) _ hv_ind
              (fun j v₁ hvj => ?_) (by simp)
              (fun _ _ ha hb => by rw [map_add]; exact T.add_mem ha hb)
            by_cases hj : (n : ℤ) + 1 ≤ j
            · simp only [hj, ↓reduceIte] at hvj
              refine Submodule.mem_iSup_of_mem (i + j) ?_
              have hij : ((n + 1 : ℕ) : ℤ) + 1 ≤ i + j := by omega
              simp only [hij, ↓reduceIte]
              exact hG i j u₁ hui v₁ hvj
            · simp only [hj, ↓reduceIte, Submodule.mem_bot] at hvj
              subst hvj
              simp
          · simp only [hi, ↓reduceIte, Submodule.mem_bot] at hui
            subst hui
            simp
    refine le_bot_iff.mp (le_trans (h_step M) (iSup_le fun k => ?_))
    by_cases hk : (M : ℤ) + 1 ≤ k
    · simp only [hk, ↓reduceIte]
      rw [hvan k (Or.inr (by omega))]
    · simp [hk]

private lemma b2_props :
    (∀ u v w : Fin 2 → ℚ, b2Br u u = 0 ∧ b2Br u (b2Br v w) + b2Br v (b2Br w u) + b2Br w (b2Br u v) = 0) ∧
    lieSubgen ℚ (Fin 2 → ℚ) b2Br (fun | 0 => 1 | _ => 0) (fun | 1 => 1 | _ => 0) = ⊤ ∧
    derivedSeries ℚ (Fin 2 → ℚ) b2Br 2 = ⊥ ∧
    ∀ n : ℕ, iterAd b2Br (fun | 0 => 1 | _ => 0) n (fun | 1 => 1 | _ => 0) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w
    constructor <;> (funext i; match i with | 0 | 1 => simp [b2Br]; try ring)
  · rw [eq_top_iff]
    intro v _
    let e0 : Fin 2 → ℚ := fun | 0 => 1 | _ => 0
    let e1 : Fin 2 → ℚ := fun | 1 => 1 | _ => 0
    have he0 : e0 ∈ lieSubgen ℚ (Fin 2 → ℚ) b2Br e0 e1 := mem_lieSubgen_left b2Br e0 e1
    have he1 : e1 ∈ lieSubgen ℚ (Fin 2 → ℚ) b2Br e0 e1 := mem_lieSubgen_right b2Br e0 e1
    have hv : v = v 0 • e0 + v 1 • e1 := by
      funext i
      match i with
      | 0 | 1 => simp [e0, e1]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)
  · apply le_bot_iff.mp
    rw [derivedSeries, commSubmod, Submodule.span_le]
    rintro z ⟨u, hu, v, hv, rfl⟩
    have h1 : ∀ w ∈ derivedSeries ℚ (Fin 2 → ℚ) b2Br 1, w 0 = 0 := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ => w 0 = 0) ?_ rfl ?_ ?_ hw
      · rintro _ ⟨a, _, b, _, rfl⟩
        rfl
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro c a _ ha
        simp [ha]
    have hu0 := h1 u hu
    have hv0 := h1 v hv
    simp only [SetLike.mem_coe, Submodule.mem_bot]
    funext i
    match i with
    | 0 => rfl
    | 1 => simp [b2Br, hu0, hv0]
  · intro n
    have hfix : ∀ n : ℕ,
        iterAd b2Br (fun | 0 => 1 | _ => 0) n (fun | 1 => 1 | _ => 0) = (fun | 1 => 1 | _ => 0) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [iterAd, ih]
          funext i
          match i with
          | 0 | 1 => simp [b2Br]
    rw [hfix n]
    intro h0
    exact one_ne_zero (congrFun h0 1)

private lemma heis_props :
    (∀ u v w : Fin 3 → ℚ, heisBr u u = 0 ∧ heisBr u (heisBr v w) + heisBr v (heisBr w u) + heisBr w (heisBr u v) = 0) ∧
    lieSubgen ℚ (Fin 3 → ℚ) heisBr (fun | 0 => 1 | _ => 0) (fun | 1 => 1 | _ => 0) = ⊤ ∧
    lowerCentral ℚ (Fin 3 → ℚ) heisBr 1 ≠ ⊥ ∧
    lowerCentral ℚ (Fin 3 → ℚ) heisBr 2 = ⊥ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w
    constructor <;> (funext i; match i with | 0 | 1 | 2 => simp [heisBr]; try ring)
  · rw [eq_top_iff]
    intro v _
    let e0 : Fin 3 → ℚ := fun | 0 => 1 | _ => 0
    let e1 : Fin 3 → ℚ := fun | 1 => 1 | _ => 0
    let e2 : Fin 3 → ℚ := fun | 2 => 1 | _ => 0
    have he0 : e0 ∈ lieSubgen ℚ (Fin 3 → ℚ) heisBr e0 e1 := mem_lieSubgen_left heisBr e0 e1
    have he1 : e1 ∈ lieSubgen ℚ (Fin 3 → ℚ) heisBr e0 e1 := mem_lieSubgen_right heisBr e0 e1
    have he2_eq : heisBr e0 e1 = e2 := by
      funext i
      match i with
      | 0 | 1 | 2 => simp [heisBr, e0, e1, e2]
    have he2 : e2 ∈ lieSubgen ℚ (Fin 3 → ℚ) heisBr e0 e1 := by
      rw [← he2_eq]
      exact br_mem_lieSubgen heisBr he0 he1
    have hv : v = v 0 • e0 + v 1 • e1 + v 2 • e2 := by
      funext i
      match i with
      | 0 | 1 | 2 => simp [e0, e1, e2]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he0)
      (Submodule.smul_mem _ _ he1)) (Submodule.smul_mem _ _ he2)
  · intro hbot
    have hmem : heisBr (fun | 0 => 1 | _ => 0) (fun | 1 => 1 | _ => 0) ∈
        lowerCentral ℚ (Fin 3 → ℚ) heisBr 1 :=
      Submodule.subset_span ⟨_, _, trivial, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h2 : heisBr (fun | 0 => 1 | _ => 0) (fun | 1 => 1 | _ => 0) 2 = 0 := congrFun hmem 2
    simp [heisBr] at h2
  · apply le_bot_iff.mp
    rw [lowerCentral, Submodule.span_le]
    rintro z ⟨u, v, hv, rfl⟩
    have hv01 : ∀ w ∈ lowerCentral ℚ (Fin 3 → ℚ) heisBr 1, w 0 = 0 ∧ w 1 = 0 := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ => w 0 = 0 ∧ w 1 = 0) ?_ ⟨rfl, rfl⟩ ?_ ?_ hw
      · rintro _ ⟨a, b, _, rfl⟩
        exact ⟨rfl, rfl⟩
      · intro a b _ _ ha hb
        exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      · intro c a _ ha
        exact ⟨by simp [ha.1], by simp [ha.2]⟩
    rcases hv01 v hv with ⟨hv0, hv1⟩
    simp only [SetLike.mem_coe, Submodule.mem_bot]
    funext i
    match i with
    | 0 | 1 => rfl
    | 2 => simp [heisBr, hv0, hv1]

private lemma engel_props :
    (∀ u v w : Fin 4 → ℚ, engelBr u u = 0 ∧ engelBr u (engelBr v w) + engelBr v (engelBr w u) + engelBr w (engelBr u v) = 0) ∧
    lieSubgen ℚ (Fin 4 → ℚ) engelBr (fun | 0 => 1 | _ => 0) (fun | 1 => 1 | _ => 0) = ⊤ ∧
    lowerCentral ℚ (Fin 4 → ℚ) engelBr 2 ≠ ⊥ ∧
    lowerCentral ℚ (Fin 4 → ℚ) engelBr 3 = ⊥ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w
    constructor <;> (funext i; match i with | 0 | 1 | 2 | 3 => simp [engelBr]; try ring)
  · rw [eq_top_iff]
    intro v _
    let e0 : Fin 4 → ℚ := fun | 0 => 1 | _ => 0
    let e1 : Fin 4 → ℚ := fun | 1 => 1 | _ => 0
    let e2 : Fin 4 → ℚ := fun | 2 => 1 | _ => 0
    let e3 : Fin 4 → ℚ := fun | 3 => 1 | _ => 0
    have he0 : e0 ∈ lieSubgen ℚ (Fin 4 → ℚ) engelBr e0 e1 := mem_lieSubgen_left engelBr e0 e1
    have he1 : e1 ∈ lieSubgen ℚ (Fin 4 → ℚ) engelBr e0 e1 := mem_lieSubgen_right engelBr e0 e1
    have he2_eq : engelBr e0 e1 = e2 := by
      funext i; match i with | 0 | 1 | 2 | 3 => simp [engelBr, e0, e1, e2]
    have he2 : e2 ∈ lieSubgen ℚ (Fin 4 → ℚ) engelBr e0 e1 := by
      rw [← he2_eq]; exact br_mem_lieSubgen engelBr he0 he1
    have he3_eq : engelBr e0 e2 = e3 := by
      funext i; match i with | 0 | 1 | 2 | 3 => simp [engelBr, e0, e2, e3]
    have he3 : e3 ∈ lieSubgen ℚ (Fin 4 → ℚ) engelBr e0 e1 := by
      rw [← he3_eq]; exact br_mem_lieSubgen engelBr he0 he2
    have hv : v = v 0 • e0 + v 1 • e1 + v 2 • e2 + v 3 • e3 := by
      funext i; match i with | 0 | 1 | 2 | 3 => simp [e0, e1, e2, e3]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
      (Submodule.smul_mem _ _ he2)) (Submodule.smul_mem _ _ he3)
  · intro hbot
    have h1 : engelBr (fun | 0 => 1 | _ => 0) (fun | 1 => 1 | _ => 0) ∈
        lowerCentral ℚ (Fin 4 → ℚ) engelBr 1 :=
      Submodule.subset_span ⟨_, _, trivial, rfl⟩
    have h2 : engelBr (fun | 0 => 1 | _ => 0)
        (engelBr (fun | 0 => 1 | _ => 0) (fun | 1 => 1 | _ => 0)) ∈
        lowerCentral ℚ (Fin 4 → ℚ) engelBr 2 :=
      Submodule.subset_span ⟨_, _, h1, rfl⟩
    rw [hbot, Submodule.mem_bot] at h2
    have h3 := congrFun h2 3
    simp [engelBr] at h3
  · apply le_bot_iff.mp
    rw [lowerCentral, Submodule.span_le]
    rintro z ⟨u, v, hv, rfl⟩
    have h1 : ∀ w ∈ lowerCentral ℚ (Fin 4 → ℚ) engelBr 1, w 0 = 0 ∧ w 1 = 0 := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ => w 0 = 0 ∧ w 1 = 0) ?_ ⟨rfl, rfl⟩ ?_ ?_ hw
      · rintro _ ⟨a, b, _, rfl⟩; exact ⟨rfl, rfl⟩
      · intro a b _ _ ha hb; exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      · intro c a _ ha; exact ⟨by simp [ha.1], by simp [ha.2]⟩
    have h2 : ∀ w ∈ lowerCentral ℚ (Fin 4 → ℚ) engelBr 2, w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ => w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0)
        ?_ ⟨rfl, rfl, rfl⟩ ?_ ?_ hw
      · rintro _ ⟨a, b, hb, rfl⟩
        rcases h1 b hb with ⟨hb0, hb1⟩
        refine ⟨rfl, rfl, ?_⟩
        simp [engelBr, hb0, hb1]
      · intro a b _ _ ha hb
        exact ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
      · intro c a _ ha
        exact ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩
    rcases h2 v hv with ⟨hv0, hv1, hv2⟩
    simp only [SetLike.mem_coe, Submodule.mem_bot]
    funext i
    match i with
    | 0 | 1 => rfl
    | 2 => simp [engelBr, hv0, hv1]
    | 3 => simp [engelBr, hv0, hv2]

private lemma sl2_props :
    (∀ u v w : Fin 3 → ℚ, sl2Br u u = 0 ∧ sl2Br u (sl2Br v w) + sl2Br v (sl2Br w u) + sl2Br w (sl2Br u v) = 0) ∧
    lieSubgen ℚ (Fin 3 → ℚ) sl2Br (fun | 0 => 1 | _ => 0) (fun | 1 => 1 | _ => 0) = ⊤ ∧
    (∀ n : ℕ, derivedSeries ℚ (Fin 3 → ℚ) sl2Br n = ⊤) ∧
    (∀ I : Submodule ℚ (Fin 3 → ℚ), (∀ u : Fin 3 → ℚ, ∀ v ∈ I, sl2Br u v ∈ I) → I = ⊥ ∨ I = ⊤) := by
  let e : Fin 3 → ℚ := fun | 0 => 1 | _ => 0
  let f : Fin 3 → ℚ := fun | 1 => 1 | _ => 0
  let h : Fin 3 → ℚ := fun | 2 => 1 | _ => 0
  have h_ef : sl2Br e f = h := by
    funext i; match i with | 0 | 1 | 2 => simp [sl2Br, e, f, h]
  have h_he : sl2Br h e = (2 : ℚ) • e := by
    funext i; match i with | 0 | 1 | 2 => simp [sl2Br, e, h]
  have h_hf : sl2Br h f = (-2 : ℚ) • f := by
    funext i; match i with | 0 | 1 | 2 => simp [sl2Br, f, h]
  have h_eh : sl2Br e h = (-2 : ℚ) • e := by
    funext i; match i with | 0 | 1 | 2 => simp [sl2Br, e, h]
  have h_fh : sl2Br f h = (2 : ℚ) • f := by
    funext i; match i with | 0 | 1 | 2 => simp [sl2Br, f, h]
  have h_sub : ∀ S : Submodule ℚ (Fin 3 → ℚ), e ∈ S → f ∈ S → h ∈ S → S = ⊤ := by
    intro S he hf hh
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • e + v 1 • f + v 2 • h := by
      funext i; match i with | 0 | 1 | 2 => simp [e, f, h]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he)
      (Submodule.smul_mem _ _ hf)) (Submodule.smul_mem _ _ hh)
  have h_gen : lieSubgen ℚ (Fin 3 → ℚ) sl2Br e f = ⊤ := by
    apply h_sub
    · exact mem_lieSubgen_left sl2Br e f
    · exact mem_lieSubgen_right sl2Br e f
    · rw [← h_ef]
      exact br_mem_lieSubgen sl2Br (mem_lieSubgen_left sl2Br e f) (mem_lieSubgen_right sl2Br e f)
  refine ⟨?_, h_gen, ?_, ?_⟩
  · intro u v w
    constructor <;> (funext i; match i with | 0 | 1 | 2 => simp [sl2Br]; try ring)
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [derivedSeries, ih, commSubmod]
        apply h_sub
        · have he2 : (2 : ℚ) • e ∈ Submodule.span ℚ {z | ∃ u ∈ (⊤ : Submodule ℚ (Fin 3 → ℚ)), ∃ v ∈ (⊤ : Submodule ℚ (Fin 3 → ℚ)), z = sl2Br u v} := by
            rw [← h_he]
            exact Submodule.subset_span ⟨h, trivial, e, trivial, rfl⟩
          have hinv : (2 : ℚ)⁻¹ • ((2 : ℚ) • e) = e := by
            rw [smul_smul]; norm_num
          rw [← hinv]
          exact Submodule.smul_mem _ _ he2
        · have hf2 : (-2 : ℚ) • f ∈ Submodule.span ℚ {z | ∃ u ∈ (⊤ : Submodule ℚ (Fin 3 → ℚ)), ∃ v ∈ (⊤ : Submodule ℚ (Fin 3 → ℚ)), z = sl2Br u v} := by
            rw [← h_hf]
            exact Submodule.subset_span ⟨h, trivial, f, trivial, rfl⟩
          have hinv : (-2 : ℚ)⁻¹ • ((-2 : ℚ) • f) = f := by
            rw [smul_smul]; norm_num
          rw [← hinv]
          exact Submodule.smul_mem _ _ hf2
        · rw [← h_ef]
          exact Submodule.subset_span ⟨e, trivial, f, trivial, rfl⟩
  · intro I hI
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      have hne : ∃ v ∈ I, v ≠ 0 := by
        by_contra hall
        apply hbot
        rw [eq_bot_iff]
        intro v hv
        by_contra hv0
        exact hall ⟨v, hv, hv0⟩
      rcases hne with ⟨v, hv, hv0⟩
      have h_from_h : h ∈ I → I = ⊤ := by
        intro hh
        apply h_sub _ _ _ hh
        · have he2 : (-2 : ℚ) • e ∈ I := by rw [← h_eh]; exact hI e h hh
          have hinv : (-2 : ℚ)⁻¹ • ((-2 : ℚ) • e) = e := by rw [smul_smul]; norm_num
          rw [← hinv]; exact I.smul_mem _ he2
        · have hf2 : (2 : ℚ) • f ∈ I := by rw [← h_fh]; exact hI f h hh
          have hinv : (2 : ℚ)⁻¹ • ((2 : ℚ) • f) = f := by rw [smul_smul]; norm_num
          rw [← hinv]; exact I.smul_mem _ hf2
      have h_from_e : e ∈ I → I = ⊤ := by
        intro he
        apply h_from_h
        have h' : sl2Br (-f) e = h := by
          funext i; match i with | 0 | 1 | 2 => simp [sl2Br, e, f, h]
        rw [← h']
        exact hI (-f) e he
      have h_from_f : f ∈ I → I = ⊤ := fun hf => h_from_h (by rw [← h_ef]; exact hI e f hf)
      by_cases hv00 : v 0 ≠ 0
      · have hff : sl2Br f (sl2Br f v) = (-2 * v 0 : ℚ) • f := by
          funext i; match i with | 0 | 1 | 2 => simp [sl2Br, f]; try ring
        have hmem : (-2 * v 0 : ℚ) • f ∈ I := by rw [← hff]; exact hI f _ (hI f v hv)
        have hnz : (-2 * v 0 : ℚ) ≠ 0 := mul_ne_zero (by decide) hv00
        have hfI : f ∈ I := by
          have := I.smul_mem (-2 * v 0)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
        exact h_from_f hfI
      · by_cases hv11 : v 1 ≠ 0
        · have hee : sl2Br e (sl2Br e v) = (-2 * v 1 : ℚ) • e := by
            funext i; match i with | 0 | 1 | 2 => simp [sl2Br, e]; try ring
          have hmem : (-2 * v 1 : ℚ) • e ∈ I := by rw [← hee]; exact hI e _ (hI e v hv)
          have hnz : (-2 * v 1 : ℚ) ≠ 0 := mul_ne_zero (by decide) hv11
          have heI : e ∈ I := by
            have := I.smul_mem (-2 * v 1)⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
          exact h_from_e heI
        · have hv0z : v 0 = 0 := not_not.mp hv00
          have hv1z : v 1 = 0 := not_not.mp hv11
          have hv2nz : v 2 ≠ 0 := by
            intro hv2z
            apply hv0
            funext i; match i with | 0 => exact hv0z | 1 => exact hv1z | 2 => exact hv2z
          have hv_eq : v = v 2 • h := by
            funext i; match i with | 0 => simp [h, hv0z] | 1 => simp [h, hv1z] | 2 => simp [h]
          rw [hv_eq] at hv
          have hhI : h ∈ I := by
            have := I.smul_mem (v 2)⁻¹ hv
            rwa [smul_smul, inv_mul_cancel₀ hv2nz, one_smul] at this
          exact h_from_h hhI

private lemma sl3_props :
    (∀ A B C : Fin 3 → Fin 3 → ℚ,
       gl3Br A A = 0 ∧ gl3Br A (gl3Br B C) + gl3Br B (gl3Br C A) + gl3Br C (gl3Br A B) = 0) ∧
    (∀ A : Fin 3 → Fin 3 → ℚ, A 0 0 + A 1 1 + A 2 2 = 0 →
       A ∈ lieSubgen ℚ (Fin 3 → Fin 3 → ℚ) gl3Br sl3E sl3F) := by
  refine ⟨?_, ?_⟩
  · intro A B C
    constructor <;> (funext i j; simp [gl3Br]; try ring)
  · intro A htr
    let S := lieSubgen ℚ (Fin 3 → Fin 3 → ℚ) gl3Br sl3E sl3F
    let h := gl3Br sl3E sl3F
    let e1 := gl3Br h sl3E
    let e2 := gl3Br e1 sl3E
    let f1 := gl3Br h sl3F
    let f2 := gl3Br f1 sl3F
    let h2 := gl3Br e1 sl3F
    have hE : sl3E ∈ S := mem_lieSubgen_left gl3Br sl3E sl3F
    have hF : sl3F ∈ S := mem_lieSubgen_right gl3Br sl3E sl3F
    have hh : h ∈ S := br_mem_lieSubgen gl3Br hE hF
    have he1 : e1 ∈ S := br_mem_lieSubgen gl3Br hh hE
    have he2 : e2 ∈ S := br_mem_lieSubgen gl3Br he1 hE
    have hf1 : f1 ∈ S := br_mem_lieSubgen gl3Br hh hF
    have hf2 : f2 ∈ S := br_mem_lieSubgen gl3Br hf1 hF
    have hh2 : h2 ∈ S := br_mem_lieSubgen gl3Br he1 hF
    let E01 := sl3E + (-1/3 : ℚ) • e1
    let E12 := (1/3 : ℚ) • e1
    let E02 := (-1/3 : ℚ) • e2
    let E10 := sl3F + (1/3 : ℚ) • f1
    let E21 := (-1/6 : ℚ) • f1
    let E20 := (-1/6 : ℚ) • f2
    let H01 := h + (-1/3 : ℚ) • h2
    let H12 := (1/6 : ℚ) • h2
    have hE01 : E01 ∈ S := S.add_mem hE (S.smul_mem _ he1)
    have hE12 : E12 ∈ S := S.smul_mem _ he1
    have hE02 : E02 ∈ S := S.smul_mem _ he2
    have hE10 : E10 ∈ S := S.add_mem hF (S.smul_mem _ hf1)
    have hE21 : E21 ∈ S := S.smul_mem _ hf1
    have hE20 : E20 ∈ S := S.smul_mem _ hf2
    have hH01 : H01 ∈ S := S.add_mem hh (S.smul_mem _ hh2)
    have hH12 : H12 ∈ S := S.smul_mem _ hh2
    have hA22 : A 2 2 = -A 0 0 - A 1 1 := by
      calc A 2 2 = (A 0 0 + A 1 1 + A 2 2) - A 0 0 - A 1 1 := by ring
        _ = 0 - A 0 0 - A 1 1 := by rw [htr]
        _ = -A 0 0 - A 1 1 := by ring
    have h_decomp : A =
        A 0 1 • E01 + A 1 2 • E12 + A 0 2 • E02 +
        A 1 0 • E10 + A 2 1 • E21 + A 2 0 • E20 +
        A 0 0 • H01 + (A 0 0 + A 1 1) • H12 := by
      funext i j
      match i, j with
      | 0, 0 => simp [E01, E12, E02, E10, E21, E20, H01, H12, h, e1, e2, f1, f2, h2, gl3Br, sl3E, sl3F]; ring
      | 0, 1 => simp [E01, E12, E02, E10, E21, E20, H01, H12, h, e1, e2, f1, f2, h2, gl3Br, sl3E, sl3F]; ring
      | 0, 2 => simp [E01, E12, E02, E10, E21, E20, H01, H12, h, e1, e2, f1, f2, h2, gl3Br, sl3E, sl3F]; ring
      | 1, 0 => simp [E01, E12, E02, E10, E21, E20, H01, H12, h, e1, e2, f1, f2, h2, gl3Br, sl3E, sl3F]; ring
      | 1, 1 => simp [E01, E12, E02, E10, E21, E20, H01, H12, h, e1, e2, f1, f2, h2, gl3Br, sl3E, sl3F]; ring
      | 1, 2 => simp [E01, E12, E02, E10, E21, E20, H01, H12, h, e1, e2, f1, f2, h2, gl3Br, sl3E, sl3F]; ring
      | 2, 0 => simp [E01, E12, E02, E10, E21, E20, H01, H12, h, e1, e2, f1, f2, h2, gl3Br, sl3E, sl3F]; ring
      | 2, 1 => simp [E01, E12, E02, E10, E21, E20, H01, H12, h, e1, e2, f1, f2, h2, gl3Br, sl3E, sl3F]; ring
      | 2, 2 =>
          rw [hA22]
          simp [E01, E12, E02, E10, E21, E20, H01, H12, h, e1, e2, f1, f2, h2, gl3Br, sl3E, sl3F]
          ring
    rw [h_decomp]
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (S.smul_mem _ hE01) (S.smul_mem _ hE12)) (S.smul_mem _ hE02))
      (S.smul_mem _ hE10)) (S.smul_mem _ hE21)) (S.smul_mem _ hE20))
      (S.smul_mem _ hH01)) (S.smul_mem _ hH12)

private theorem main_proof : type_of% @OMA.S_mo_317144.main :=
  ⟨fun {_ _} _ _ _ br G hG => general_graded_2gen br G hG,
   b2_props, heis_props, engel_props, sl2_props, sl3_props⟩

end OMA.P_mo_317144

theorem OMA.solution : type_of% @OMA.S_mo_317144.main := OMA.P_mo_317144.main_proof
