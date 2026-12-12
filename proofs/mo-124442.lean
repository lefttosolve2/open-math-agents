import OMAStatements.S_mo_124442

namespace OMA.S_mo_124442

private lemma mul_sum_aux {α R : Type} [DecidableEq α] [CommRing R]
    (s : Finset α) (a : R) (f : α → R) :
    a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]

private lemma sum_mul_aux {α R : Type} [DecidableEq α] [CommRing R]
    (s : Finset α) (f : α → R) (a : R) :
    (∑ x ∈ s, f x) * a = ∑ x ∈ s, f x * a := by
  rw [mul_comm, mul_sum_aux]
  refine Finset.sum_congr rfl fun x _ => mul_comm a (f x)

private lemma sum_univ_castSucc_aux {R : Type} [CommRing R] (n : ℕ) (f : Fin (n + 1) → R) :
    ∑ i : Fin (n + 1), f i = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin (n + 1) => i.1 < n)]
  congr 1
  · symm
    refine Finset.sum_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact i.2
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin (n + 1) => x.1) h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  · have hfilt : Finset.univ.filter (fun i : Fin (n + 1) => ¬ i.1 < n) = {Fin.last n} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_last]
      omega
    rw [hfilt, Finset.sum_singleton]

private lemma sum_univ_succ_aux {R : Type} [CommRing R] (n : ℕ) (f : Fin (n + 1) → R) :
    ∑ i : Fin (n + 1), f i = f 0 + ∑ i : Fin n, f i.succ := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin (n + 1) => i.1 = 0)]
  congr 1
  · have hfilt : Finset.univ.filter (fun i : Fin (n + 1) => i.1 = 0) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
    rw [hfilt, Finset.sum_singleton]
  · symm
    refine Finset.sum_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
    · intro i₁ _ i₂ _ h
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ] at hv
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    · intro _ _; rfl

private lemma map_congr (K : FinDeltaSet) {m n : ℕ}
    {f g : Fin (m + 1) → Fin (n + 1)} (hf : StrictMono f) (hg : StrictMono g)
    (h : f = g) (σ : K.simplex n) :
    K.map f hf σ = K.map g hg σ := by
  subst h
  rfl

private lemma map_comp_eq (K : FinDeltaSet) {l m n : ℕ}
    {f : Fin (l + 1) → Fin (m + 1)} {g : Fin (m + 1) → Fin (n + 1)}
    {h : Fin (l + 1) → Fin (n + 1)}
    (hf : StrictMono f) (hg : StrictMono g) (hh : StrictMono h)
    (heq : g ∘ f = h) (σ : K.simplex n) :
    K.map f hf (K.map g hg σ) = K.map h hh σ := by
  rw [← K.map_comp hf hg σ]
  exact map_congr K (hg.comp hf) hh heq σ

private lemma map_comp2_eq (K : FinDeltaSet) {l m₁ m₂ n : ℕ}
    {f₁ : Fin (l + 1) → Fin (m₁ + 1)} {g₁ : Fin (m₁ + 1) → Fin (n + 1)}
    {f₂ : Fin (l + 1) → Fin (m₂ + 1)} {g₂ : Fin (m₂ + 1) → Fin (n + 1)}
    (hf₁ : StrictMono f₁) (hg₁ : StrictMono g₁)
    (hf₂ : StrictMono f₂) (hg₂ : StrictMono g₂)
    (heq : g₁ ∘ f₁ = g₂ ∘ f₂) (σ : K.simplex n) :
    K.map f₁ hf₁ (K.map g₁ hg₁ σ) = K.map f₂ hf₂ (K.map g₂ hg₂ σ) := by
  rw [← K.map_comp hf₁ hg₁ σ, ← K.map_comp hf₂ hg₂ σ]
  exact map_congr K (hg₁.comp hf₁) (hg₂.comp hf₂) heq σ

private lemma map_comp3_eq (K : FinDeltaSet) {l m₁ m₂ m₃ n : ℕ}
    {f₁ : Fin (l + 1) → Fin (m₁ + 1)} {g₁ : Fin (m₁ + 1) → Fin (n + 1)}
    {f₂ : Fin (l + 1) → Fin (m₂ + 1)} {g₂ : Fin (m₂ + 1) → Fin (m₃ + 1)}
    {h₂ : Fin (m₃ + 1) → Fin (n + 1)}
    (hf₁ : StrictMono f₁) (hg₁ : StrictMono g₁)
    (hf₂ : StrictMono f₂) (hg₂ : StrictMono g₂) (hh₂ : StrictMono h₂)
    (heq : g₁ ∘ f₁ = h₂ ∘ (g₂ ∘ f₂)) (σ : K.simplex n) :
    K.map f₁ hf₁ (K.map g₁ hg₁ σ) = K.map f₂ hf₂ (K.map g₂ hg₂ (K.map h₂ hh₂ σ)) := by
  rw [← K.map_comp hf₁ hg₁ σ, ← K.map_comp hf₂ hg₂, ← K.map_comp (hg₂.comp hf₂) hh₂ σ]
  exact map_congr K (hg₁.comp hf₁) (hh₂.comp (hg₂.comp hf₂)) heq σ

private lemma map_comp3_single (K : FinDeltaSet) {l m₁ m₂ n : ℕ}
    {f : Fin (l + 1) → Fin (m₁ + 1)} {g : Fin (m₁ + 1) → Fin (m₂ + 1)}
    {h : Fin (m₂ + 1) → Fin (n + 1)} {r : Fin (l + 1) → Fin (n + 1)}
    (hf : StrictMono f) (hg : StrictMono g) (hh : StrictMono h) (hr : StrictMono r)
    (heq : h ∘ (g ∘ f) = r) (σ : K.simplex n) :
    K.map f hf (K.map g hg (K.map h hh σ)) = K.map r hr σ := by
  rw [← K.map_comp hf hg, ← K.map_comp (hg.comp hf) hh σ]
  exact map_congr K (hh.comp (hg.comp hf)) hr heq σ

private lemma face_face_comm (K : FinDeltaSet) {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 2)) (hij : i.1 ≤ j.1) (σ : K.simplex (n + 2)) :
    face K i (face K j.succ σ) = face K j (face K i.castSucc σ) := by
  unfold face
  rw [← K.map_comp, ← K.map_comp]
  apply map_congr
  funext k
  apply Fin.ext
  change (Fin.succAbove j.succ (Fin.succAbove i k)).1 =
    (Fin.succAbove i.castSucc (Fin.succAbove j k)).1
  by_cases hki : k.castSucc < i
  · have hkj : k.castSucc < j := lt_of_lt_of_le hki hij
    have hkj' : (k.castSucc : Fin (n + 2)).castSucc < j.succ := by
      change k.1 < j.1 + 1
      have : k.1 < i.1 := hki
      omega
    rw [Fin.succAbove_of_castSucc_lt i k hki,
      Fin.succAbove_of_castSucc_lt j.succ k.castSucc hkj',
      Fin.succAbove_of_castSucc_lt j k hkj,
      Fin.succAbove_of_castSucc_lt i.castSucc k.castSucc hki]
  · rw [Fin.succAbove_of_le_castSucc i k (not_lt.mp hki)]
    by_cases hkj : k.castSucc < j
    · have hkjs : k.succ.castSucc < j.succ := by
        change k.1 + 1 < j.1 + 1
        have : k.1 < j.1 := hkj
        omega
      have hki' : i.castSucc ≤ k.castSucc.castSucc := by
        change i.1 ≤ k.1
        have : i.1 ≤ k.1 := not_lt.mp hki
        exact this
      rw [Fin.succAbove_of_castSucc_lt j.succ k.succ hkjs,
        Fin.succAbove_of_castSucc_lt j k hkj,
        Fin.succAbove_of_le_castSucc i.castSucc k.castSucc hki']
      rfl
    · have hkjs : j.succ ≤ k.succ.castSucc := by
        change j.1 + 1 ≤ k.1 + 1
        have : j.1 ≤ k.1 := not_lt.mp hkj
        omega
      have hki' : i.castSucc ≤ k.succ.castSucc := by
        change i.1 ≤ k.1 + 1
        have : i.1 ≤ k.1 := not_lt.mp hki
        omega
      rw [Fin.succAbove_of_le_castSucc j.succ k.succ hkjs,
        Fin.succAbove_of_le_castSucc j k (not_lt.mp hkj),
        Fin.succAbove_of_le_castSucc i.castSucc k.succ hki']

lemma delta_delta_eq_zero (K : FinDeltaSet) (R : Type) [CommRing R] (n : ℕ)
    (α : K.simplex n → R) :
    coboundary K (coboundary K α) = 0 := by
  funext σ
  change coboundary K (coboundary K α) σ = 0
  unfold coboundary
  have hexpand :
      (∑ i : Fin (n + 3), (-1 : R) ^ (i : ℕ) *
        ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) * α (face K j (face K i σ))) =
      ∑ p : Fin (n + 3) × Fin (n + 2),
        (-1 : R) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * α (face K p.2 (face K p.1 σ)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sum_aux]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, mul_assoc]
  rw [hexpand]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1)]
  have hneg :
      (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => ¬ p.1.1 ≤ p.2.1),
        (-1 : R) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * α (face K p.2 (face K p.1 σ))) =
      -(∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.1.1 ≤ p.2.1),
        (-1 : R) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * α (face K p.2 (face K p.1 σ))) := by
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij
      (fun p hp =>
        let hle : p.1.1 ≤ p.2.1 := (Finset.mem_filter.mp hp).2
        (p.2.succ, ⟨p.1.1, lt_of_le_of_lt hle p.2.2⟩))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      change ¬ (p.2.1 + 1 ≤ p.1.1)
      omega
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := congrArg (fun x => x.1.1) h
      have h2 := congrArg (fun x => x.2.1) h
      simp only [Fin.val_succ] at h1
      ext
      · exact h2
      · omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hqlt : q.2.1 < q.1.1 := Nat.lt_of_not_ge hq
      refine ⟨(q.2.castSucc, ⟨q.1.1 - 1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change q.2.1 ≤ q.1.1 - 1
        omega
      · ext
        · change (q.1.1 - 1) + 1 = q.1.1
          omega
        · rfl
    · intro p hp
      have hle : p.1.1 ≤ p.2.1 := (Finset.mem_filter.mp hp).2
      set i' : Fin (n + 2) := ⟨p.1.1, lt_of_le_of_lt hle p.2.2⟩
      have hi' : i'.castSucc = p.1 := by ext; rfl
      have hcomm : face K i' (face K p.2.succ σ) = face K p.2 (face K p.1 σ) := by
        rw [← hi']
        exact face_face_comm K i' p.2 hle σ
      change -((-1 : R) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * α (face K p.2 (face K p.1 σ))) =
        (-1 : R) ^ ((p.2.succ : ℕ) + (i' : ℕ)) * α (face K i' (face K p.2.succ σ))
      rw [hcomm]
      have hpow : (-1 : R) ^ ((p.2.succ : ℕ) + (i' : ℕ)) =
          -((-1 : R) ^ ((p.1 : ℕ) + (p.2 : ℕ))) := by
        have hidx : (p.2.succ : ℕ) + (i' : ℕ) = (p.1 : ℕ) + (p.2 : ℕ) + 1 := by
          change p.2.1 + 1 + p.1.1 = p.1.1 + p.2.1 + 1
          omega
        rw [hidx, pow_succ, mul_neg, mul_one]
      rw [hpow, neg_mul]
  rw [hneg, add_neg_cancel]

lemma cupProd_leibniz (K : FinDeltaSet) (R : Type) [CommRing R] (p q : ℕ)
    (α : K.simplex p → R) (β : K.simplex q → R) (σ : K.simplex (p + q + 1)) :
    coboundary K (cupProd K α β) σ =
      cupProd K (coboundary K α) β
        (K.map (Fin.cast (congrArg (· + 1) (Nat.add_right_comm p 1 q))) (fun _ _ h => h) σ) +
      (-1 : R) ^ p * cupProd K α (coboundary K β) σ := by
  let castPQ : Fin (p + 1 + q + 1) → Fin (p + q + 1 + 1) :=
    Fin.cast (congrArg (· + 1) (Nat.add_right_comm p 1 q))
  let σ' : K.simplex (p + 1 + q) := K.map castPQ (fun _ _ h => h) σ
  let fFront : Fin (p + 1) → Fin (p + q + 1 + 1) := frontMap p (q + 1)
  let fBack : Fin (q + 1) → Fin (p + q + 1 + 1) :=
    castPQ ∘ backMap (p + 1) q
  have hfFront : StrictMono fFront := fun _ _ h => h
  have hfBack : StrictMono fBack := fun _ _ h => Nat.add_lt_add_left h (p + 1)
  unfold coboundary cupProd
  dsimp only
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : Fin (p + q + 2) => i.1 ≤ p)]
  have hrhs1 :
      (∑ i : Fin (p + 2), (-1 : R) ^ (i : ℕ) *
          α (face K i (K.map (frontMap (p + 1) q) (fun _ _ h => h) σ'))) *
        β (K.map (backMap (p + 1) q) (fun _ _ h => Nat.add_lt_add_left h (p + 1)) σ') =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (p + q + 2) => i.1 ≤ p),
        (-1 : R) ^ (i : ℕ) *
          (α (K.map (frontMap p q) (fun _ _ h => h) (face K i σ)) *
           β (K.map (backMap p q) (fun _ _ h => Nat.add_lt_add_left h p) (face K i σ)))) +
      (-1 : R) ^ (p + 1) * α (K.map fFront hfFront σ) * β (K.map fBack hfBack σ) := by
    rw [sum_univ_castSucc_aux, add_mul, sum_mul_aux]
    congr 1
    · symm
      refine Finset.sum_bij
        (fun i hi => ⟨i.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin (p + 1) => x.1) h)
      · intro k _
        refine ⟨⟨k.1, by omega⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro i hi
        have hle : i.1 ≤ p := (Finset.mem_filter.mp hi).2
        rw [mul_assoc]
        congr 1
        congr 1
        · unfold face
          dsimp only [σ']
          apply congrArg α
          apply map_comp3_eq K
          funext k
          apply Fin.ext
          change (Fin.succAbove i (frontMap p q k)).1 =
            (castPQ (frontMap (p + 1) q
              (Fin.succAbove (⟨i.1, Nat.lt_succ_of_le hle⟩ : Fin (p + 1)).castSucc k))).1
          by_cases hki : k.1 < i.1
          · have h1 : (frontMap p q k).castSucc < i := hki
            have h2 : k.castSucc < (⟨i.1, Nat.lt_succ_of_le hle⟩ : Fin (p + 1)).castSucc := hki
            rw [Fin.succAbove_of_castSucc_lt i (frontMap p q k) h1,
              Fin.succAbove_of_castSucc_lt _ k h2]
            rfl
          · have h1 : i ≤ (frontMap p q k).castSucc := not_lt.mp hki
            have h2 : (⟨i.1, Nat.lt_succ_of_le hle⟩ : Fin (p + 1)).castSucc ≤ k.castSucc :=
              not_lt.mp hki
            rw [Fin.succAbove_of_le_castSucc i (frontMap p q k) h1,
              Fin.succAbove_of_le_castSucc _ k h2]
            rfl
        · unfold face
          dsimp only [σ']
          apply congrArg β
          apply map_comp2_eq K
          funext k
          apply Fin.ext
          change (Fin.succAbove i (backMap p q k)).1 = (castPQ (backMap (p + 1) q k)).1
          have hle' : i ≤ (backMap p q k).castSucc := by
            change i.1 ≤ p + k.1
            omega
          rw [Fin.succAbove_of_le_castSucc i (backMap p q k) hle']
          change p + k.1 + 1 = p + 1 + k.1
          omega
    · congr 1
      · congr 1
        unfold face
        dsimp only [σ']
        apply congrArg α
        apply map_comp3_single K
        funext k
        apply Fin.ext
        change (castPQ (frontMap (p + 1) q (Fin.succAbove (Fin.last (p + 1)) k))).1 =
          (fFront k).1
        rw [Fin.succAbove_last]
        rfl
      · dsimp only [σ']
        apply congrArg β
        exact map_comp_eq K _ _ hfBack rfl σ
  have hrhs2 :
      (-1 : R) ^ p *
        (α (K.map (frontMap p (q + 1)) (fun _ _ h => h) σ) *
          ∑ j : Fin (q + 2), (-1 : R) ^ (j : ℕ) *
            β (face K j (K.map (backMap p (q + 1)) (fun _ _ h => Nat.add_lt_add_left h p) σ))) =
      (-1 : R) ^ p * α (K.map fFront hfFront σ) * β (K.map fBack hfBack σ) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (p + q + 2) => ¬ i.1 ≤ p),
        (-1 : R) ^ (i : ℕ) *
          (α (K.map (frontMap p q) (fun _ _ h => h) (face K i σ)) *
           β (K.map (backMap p q) (fun _ _ h => Nat.add_lt_add_left h p) (face K i σ)))) := by
    rw [sum_univ_succ_aux, mul_add, mul_add, mul_sum_aux, mul_sum_aux]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul, ← mul_assoc]
      congr 1
      unfold face
      apply congrArg β
      apply map_comp_eq K
      funext k
      apply Fin.ext
      change (backMap p (q + 1) (Fin.succAbove 0 k)).1 = (fBack k).1
      rw [Fin.succAbove_zero]
      change p + (k.1 + 1) = p + 1 + k.1
      omega
    · symm
      refine Finset.sum_bij
        (fun i hi => ⟨i.1 - (p + 1), by have := i.2; have := (Finset.mem_filter.mp hi).2; omega⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro l _
        refine ⟨⟨p + 1 + l.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro i hi
        have hgt : ¬ i.1 ≤ p := (Finset.mem_filter.mp hi).2
        have hα : K.map (frontMap p q) (fun _ _ h => h) (face K i σ) =
            K.map (frontMap p (q + 1)) (fun _ _ h => h) σ := by
          unfold face
          apply map_comp_eq K
          funext k
          apply Fin.ext
          change (Fin.succAbove i (frontMap p q k)).1 = (frontMap p (q + 1) k).1
          have hlt : (frontMap p q k).castSucc < i := by
            change k.1 < i.1
            have := k.2
            omega
          rw [Fin.succAbove_of_castSucc_lt i (frontMap p q k) hlt]
          rfl
        have hβ : K.map (backMap p q) (fun _ _ h => Nat.add_lt_add_left h p) (face K i σ) =
            face K (⟨i.1 - (p + 1), by have := i.2; omega⟩ : Fin (q + 1)).succ
              (K.map (backMap p (q + 1)) (fun _ _ h => Nat.add_lt_add_left h p) σ) := by
          unfold face
          apply map_comp2_eq K
          funext k
          apply Fin.ext
          change (Fin.succAbove i (backMap p q k)).1 =
            (backMap p (q + 1)
              (Fin.succAbove (⟨i.1 - (p + 1), by have := i.2; omega⟩ : Fin (q + 1)).succ k)).1
          by_cases hlt : p + k.1 < i.1
          · have h1 : (backMap p q k).castSucc < i := hlt
            have h2 : k.castSucc < (⟨i.1 - (p + 1), by have := i.2; omega⟩ : Fin (q + 1)).succ := by
              change k.1 < (i.1 - (p + 1)) + 1
              omega
            rw [Fin.succAbove_of_castSucc_lt i (backMap p q k) h1,
              Fin.succAbove_of_castSucc_lt _ k h2]
            rfl
          · have h1 : i ≤ (backMap p q k).castSucc := not_lt.mp hlt
            have h2 : (⟨i.1 - (p + 1), by have := i.2; omega⟩ : Fin (q + 1)).succ ≤ k.castSucc := by
              change (i.1 - (p + 1)) + 1 ≤ k.1
              omega
            rw [Fin.succAbove_of_le_castSucc i (backMap p q k) h1,
              Fin.succAbove_of_le_castSucc _ k h2]
            change p + k.1 + 1 = p + (k.1 + 1)
            omega
        have hpow : (-1 : R) ^ (i : ℕ) =
            (-1 : R) ^ p * (-1 : R) ^ (((⟨i.1 - (p + 1), by have := i.2; omega⟩ : Fin (q + 1)).succ : ℕ)) := by
          rw [← pow_add]
          congr 1
          change i.1 = p + ((i.1 - (p + 1)) + 1)
          omega
        rw [hα, hβ, hpow, mul_assoc, mul_left_comm ((-1 : R) ^ _) (α _)]
  change _ =
    (∑ i : Fin (p + 2), (-1 : R) ^ (i : ℕ) *
        α (face K i (K.map (frontMap (p + 1) q) (fun _ _ h => h) σ'))) *
      β (K.map (backMap (p + 1) q) (fun _ _ h => Nat.add_lt_add_left h (p + 1)) σ') +
    (-1 : R) ^ p *
      (α (K.map (frontMap p (q + 1)) (fun _ _ h => h) σ) *
        ∑ j : Fin (q + 2), (-1 : R) ^ (j : ℕ) *
          β (face K j (K.map (backMap p (q + 1)) (fun _ _ h => Nat.add_lt_add_left h p) σ)))
  rw [hrhs1, hrhs2]
  have hcancel :
      (-1 : R) ^ (p + 1) * α (K.map fFront hfFront σ) * β (K.map fBack hfBack σ) +
      (-1 : R) ^ p * α (K.map fFront hfFront σ) * β (K.map fBack hfBack σ) = 0 := by
    rw [pow_succ, mul_neg, mul_one, neg_mul, neg_mul, neg_add_cancel]
  set S1 := ∑ i ∈ Finset.univ.filter (fun i : Fin (p + q + 2) => i.1 ≤ p),
    (-1 : R) ^ (i : ℕ) *
      (α (K.map (frontMap p q) (fun _ _ h => h) (face K i σ)) *
       β (K.map (backMap p q) (fun _ _ h => Nat.add_lt_add_left h p) (face K i σ)))
  set S2 := ∑ i ∈ Finset.univ.filter (fun i : Fin (p + q + 2) => ¬ i.1 ≤ p),
    (-1 : R) ^ (i : ℕ) *
      (α (K.map (frontMap p q) (fun _ _ h => h) (face K i σ)) *
       β (K.map (backMap p q) (fun _ _ h => Nat.add_lt_add_left h p) (face K i σ)))
  set T1 := (-1 : R) ^ (p + 1) * α (K.map fFront hfFront σ) * β (K.map fBack hfBack σ)
  set T2 := (-1 : R) ^ p * α (K.map fFront hfFront σ) * β (K.map fBack hfBack σ)
  change S1 + S2 = (S1 + T1) + (T2 + S2)
  rw [add_assoc S1 T1 (T2 + S2), ← add_assoc T1 T2 S2, hcancel, zero_add]

lemma mapCochain_natural (K : FinDeltaSet) (R S : Type) [CommRing R] [CommRing S]
    (φ : R →+* S) (p q : ℕ) (α : K.simplex p → R) (β : K.simplex q → R) :
    mapCochain K φ (coboundary K α) = coboundary K (mapCochain K φ α) ∧
    mapCochain K φ (cupProd K α β) = cupProd K (mapCochain K φ α) (mapCochain K φ β) := by
  constructor
  · funext σ
    unfold mapCochain coboundary
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_neg, map_one]
  · funext σ
    unfold mapCochain cupProd
    exact map_mul φ _ _

lemma stokes_adjoint (K : FinDeltaSet) (R : Type) [CommRing R] (n : ℕ)
    (c : K.simplex (n + 1) → R) (α : K.simplex n → R) :
    kronecker K (boundary K c) α = kronecker K c (coboundary K α) := by
  unfold kronecker boundary coboundary
  calc ∑ τ : K.simplex n,
        (∑ σ : K.simplex (n + 1), c σ *
          ∑ i : Fin (n + 2), if face K i σ = τ then (-1 : R) ^ (i : ℕ) else 0) * α τ
      = ∑ τ : K.simplex n, ∑ σ : K.simplex (n + 1),
          c σ * ∑ i : Fin (n + 2),
            (if face K i σ = τ then (-1 : R) ^ (i : ℕ) else 0) * α τ := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [sum_mul_aux]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [mul_assoc, sum_mul_aux]
    _ = ∑ σ : K.simplex (n + 1), c σ *
          ∑ τ : K.simplex n, ∑ i : Fin (n + 2),
            (if face K i σ = τ then (-1 : R) ^ (i : ℕ) else 0) * α τ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [mul_sum_aux]
    _ = ∑ σ : K.simplex (n + 1), c σ *
          ∑ i : Fin (n + 2), ∑ τ : K.simplex n,
            if face K i σ = τ then (-1 : R) ^ (i : ℕ) * α τ else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun τ _ => ?_
        split_ifs <;> simp
    _ = ∑ σ : K.simplex (n + 1), c σ *
          ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * α (face K i σ) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp

lemma kronecker_homological_inv (K : FinDeltaSet) (R : Type) [CommRing R] (n : ℕ)
    (z : K.simplex (n + 1) → R) (b : K.simplex (n + 2) → R)
    (α : K.simplex (n + 1) → R) (β : K.simplex n → R)
    (hz : boundary K z = 0) (hα : coboundary K α = 0) :
    kronecker K (z + boundary K b) (α + coboundary K β) = kronecker K z α := by
  have hbilin :
      kronecker K (z + boundary K b) (α + coboundary K β) =
      kronecker K z α + kronecker K z (coboundary K β) +
      kronecker K (boundary K b) α + kronecker K (boundary K b) (coboundary K β) := by
    unfold kronecker
    have hpt : ∀ σ : K.simplex (n + 1),
        (z + boundary K b) σ * (α + coboundary K β) σ =
        z σ * α σ + z σ * coboundary K β σ +
        boundary K b σ * α σ + boundary K b σ * coboundary K β σ := by
      intro σ
      simp only [Pi.add_apply]
      rw [add_mul, mul_add, mul_add, ← add_assoc]
    simp_rw [hpt, Finset.sum_add_distrib]
  have hzero_left : ∀ {m : ℕ} (f : K.simplex m → R), kronecker K (0 : K.simplex m → R) f = 0 := by
    intro m f
    unfold kronecker
    simp
  have hzero_right : ∀ {m : ℕ} (f : K.simplex m → R), kronecker K f (0 : K.simplex m → R) = 0 := by
    intro m f
    unfold kronecker
    simp
  have h1 : kronecker K z (coboundary K β) = 0 := by
    rw [← stokes_adjoint, hz, hzero_left]
  have h2 : kronecker K (boundary K b) α = 0 := by
    rw [stokes_adjoint, hα, hzero_right]
  have h3 : kronecker K (boundary K b) (coboundary K β) = 0 := by
    rw [stokes_adjoint, delta_delta_eq_zero, hzero_right]
  rw [hbilin, h1, h2, h3, add_zero, add_zero, add_zero]

lemma kronecker_natural (K : FinDeltaSet) (R S : Type) [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (c α : K.simplex n → R) :
    φ (kronecker K c α) = kronecker K (mapCochain K φ c) (mapCochain K φ α) := by
  unfold kronecker mapCochain
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => map_mul φ _ _

lemma rp2_obstructions :
    (∀ x : ℤ, rp2Coboundary1 x ≠ 1) ∧
    (∃ y : ℚ, rp2Coboundary1 y = ((1 : ℤ) : ℚ)) ∧
    rp2Coboundary1 (1 : ZMod 2) = 0 ∧
    (∀ x : ZMod 2, rp2Coboundary0 x ≠ 1) ∧
    (∀ z : ℤ, rp2Coboundary1 z = 0 → (z : ZMod 2) ≠ 1) ∧
    (∀ z : ℤ, rp2Boundary2 z = 0 → z = 0) ∧
    rp2Boundary2 (1 : ZMod 2) = 0 ∧
    (1 : ZMod 2) * (1 : ZMod 2) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold rp2Coboundary1
    omega
  · refine ⟨(2 : ℚ)⁻¹, ?_⟩
    unfold rp2Coboundary1
    rw [Int.cast_one]
    exact mul_inv_cancel₀ (OfNat.ofNat_ne_zero 2)
  · decide
  · intro x
    unfold rp2Coboundary0
    decide
  · intro z hz
    unfold rp2Coboundary1 at hz
    have hz0 : z = 0 := by omega
    rw [hz0]
    decide
  · intro z hz
    unfold rp2Boundary2 at hz
    omega
  · decide
  · decide

end OMA.S_mo_124442

theorem OMA.solution : type_of% @OMA.S_mo_124442.main :=
  ⟨OMA.S_mo_124442.delta_delta_eq_zero,
   OMA.S_mo_124442.cupProd_leibniz,
   OMA.S_mo_124442.mapCochain_natural,
   OMA.S_mo_124442.stokes_adjoint,
   OMA.S_mo_124442.kronecker_homological_inv,
   OMA.S_mo_124442.kronecker_natural,
   OMA.S_mo_124442.rp2_obstructions⟩
