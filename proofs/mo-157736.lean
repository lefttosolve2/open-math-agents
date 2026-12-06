import OMAStatements.S_mo_157736

namespace OMA.X_mo_157736
open OMA.S_mo_157736.RademacherRounds Finset

lemma avg_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (f : Ω' → ℝ) :
    avg (fun w => f (e w)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Fintype.sum_equiv e (fun w => f (e w)) f (fun _ => rfl)]

lemma avg_prod {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x, y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]

lemma avg_mono {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun w _ => h w)) (Nat.cast_nonneg _)

lemma avg_add {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun w => f w + g w) = avg f + avg g := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

lemma avg_const {Ω : Type} [Fintype Ω] [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  unfold avg
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma avg_comm {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

lemma avg_congr {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ w, f w = g w) : avg f = avg g := by
  have : f = g := funext h
  rw [this]

lemma le_best {I : Type} [Fintype I] (f : I → ℝ) (i : I) : f i ≤ best f := by
  unfold best
  have h : (univ : Finset I).Nonempty := ⟨i, mem_univ i⟩
  rw [dif_pos h]
  exact Finset.le_sup' f (mem_univ i)

lemma best_le {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (c : ℝ) (h : ∀ i, f i ≤ c) :
    best f ≤ c := by
  unfold best
  rw [dif_pos univ_nonempty]
  exact Finset.sup'_le _ _ (fun i _ => h i)

lemma exists_eq_best {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) : ∃ i, best f = f i := by
  unfold best
  rw [dif_pos univ_nonempty]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty f
  exact ⟨i, hi⟩

/-- the sum of the signs of a walk indexed by an arbitrary finite type -/
noncomputable def sc {T : Type} [Fintype T] (w : T → Bool) : ℝ := ∑ i, if w i then 1 else -1

noncomputable def Mg (I T : Type) [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] : ℝ :=
  avg (fun a : I → T → Bool => best (fun i => sc (a i)))

lemma M_eq (k t : ℕ) : M k t = Mg (Fin k) (Fin t) := rfl

lemma avg_proj {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X] (j₀ : J)
    (F : X → ℝ) : avg (fun A : J → X => F (A j₀)) = avg F := by
  have h1 := avg_equiv (Equiv.funSplitAt j₀ X).symm (fun A : J → X => F (A j₀))
  rw [← h1, avg_prod]
  have h2 : ∀ x : X, avg (fun y : {j // j ≠ j₀} → X =>
      F (((Equiv.funSplitAt j₀ X).symm (x, y)) j₀)) = F x := by
    intro x
    have : ∀ y : {j // j ≠ j₀} → X, F (((Equiv.funSplitAt j₀ X).symm (x, y)) j₀) = F x := by
      intro y
      simp [Equiv.funSplitAt]
    rw [avg_congr this, avg_const]
  exact avg_congr h2

lemma avg_col {J I Ω : Type} [Fintype J] [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype Ω] [Nonempty Ω]
    (i₀ : I) (F : (J → Ω) → ℝ) :
    avg (fun B : J → I → Ω => F (fun j => B j i₀)) = avg F := by
  have h1 := avg_equiv (Equiv.piComm (fun (_ : I) (_ : J) => Ω))
    (fun B : J → I → Ω => F (fun j => B j i₀))
  rw [← h1]
  exact avg_proj i₀ F

lemma avg_sel {J I Ω : Type} [Fintype J] [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype Ω]
    (σ : J → I) (i₀ : I) (F : (J → Ω) → ℝ) :
    avg (fun B : J → I → Ω => F (fun j => B j (σ j))) =
      avg (fun B : J → I → Ω => F (fun j => B j i₀)) := by
  let e : (J → I → Ω) ≃ (J → I → Ω) :=
    ⟨fun B j i => B j (Equiv.swap i₀ (σ j) i), fun B j i => B j (Equiv.swap i₀ (σ j) i),
      fun B => by funext j i; simp, fun B => by funext j i; simp⟩
  have h1 := avg_equiv e (fun B : J → I → Ω => F (fun j => B j i₀))
  rw [← h1]
  apply avg_congr
  intro B
  simp [e]

lemma sc_sum_elim {S T : Type} [Fintype S] [Fintype T] (u : S → Bool) (v : T → Bool) :
    sc (Sum.elim u v) = sc u + sc v := by
  unfold sc
  rw [Fintype.sum_sum_type]
  rfl

lemma sum_sc_zero {T : Type} [Fintype T] [DecidableEq T] : ∑ w : T → Bool, sc w = 0 := by
  have h : ∑ w : T → Bool, sc w = ∑ w : T → Bool, sc (fun i => !(w i)) := by
    let e : (T → Bool) ≃ (T → Bool) :=
      ⟨fun w i => !(w i), fun w i => !(w i), fun w => by funext i; simp, fun w => by funext i; simp⟩
    exact (Fintype.sum_equiv e (fun w => sc (fun i => !(w i))) sc (fun _ => rfl)).symm
  have h2 : ∀ w : T → Bool, sc (fun i => !(w i)) = - sc w := by
    intro w
    unfold sc
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases Bool.eq_false_or_eq_true (w i) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl (fun w _ => h2 w), Finset.sum_neg_distrib] at h
  linarith

lemma avg_sc_zero {T : Type} [Fintype T] [DecidableEq T] : avg (fun w : T → Bool => sc w) = 0 := by
  unfold avg
  rw [sum_sc_zero, zero_div]

theorem superadd {I J S T : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype T]
    [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J] [DecidableEq S] [DecidableEq T] :
    Mg I S + Mg J T ≤ Mg (I × J) (S ⊕ T) := by
  let E : ((J → I → S → Bool) × (J → I → T → Bool)) ≃ (I × J → S ⊕ T → Bool) :=
    ⟨fun p c => Sum.elim (p.1 c.2 c.1) (p.2 c.2 c.1),
     fun a => (fun j i x => a (i, j) (Sum.inl x), fun j i x => a (i, j) (Sum.inr x)),
     fun p => by rfl,
     fun a => by
       funext c x
       cases x <;> rfl⟩
  have i₀ : I := Classical.arbitrary I
  have hE : Mg (I × J) (S ⊕ T) =
      avg (fun A : J → I → S → Bool => avg (fun B : J → I → T → Bool =>
        best (fun c : I × J => sc (A c.2 c.1) + sc (B c.2 c.1)))) := by
    unfold Mg
    rw [← avg_equiv E, avg_prod]
    apply avg_congr; intro A
    apply avg_congr; intro B
    congr 1
    funext c
    exact sc_sum_elim _ _
  rw [hE]
  -- step 1: for each A, bound the inner average
  have step1 : ∀ A : J → I → S → Bool,
      avg (fun y : J → T → Bool => best (fun j => best (fun i => sc (A j i)) + sc (y j))) ≤
      avg (fun B : J → I → T → Bool =>
        best (fun c : I × J => sc (A c.2 c.1) + sc (B c.2 c.1))) := by
    intro A
    have hσ : ∀ j : J, ∃ i : I, best (fun i => sc (A j i)) = sc (A j i) :=
      fun j => exists_eq_best _
    choose σ hσ using hσ
    rw [← avg_col i₀ (fun y : J → T → Bool => best (fun j => best (fun i => sc (A j i)) + sc (y j))),
      ← avg_sel σ i₀ (fun y : J → T → Bool => best (fun j => best (fun i => sc (A j i)) + sc (y j)))]
    apply avg_mono
    intro B
    apply best_le
    intro j
    rw [hσ j]
    exact le_best (fun c : I × J => sc (A c.2 c.1) + sc (B c.2 c.1)) (σ j, j)
  have step2 : ∀ y : J → T → Bool,
      Mg I S + best (fun j => sc (y j)) ≤
      avg (fun A : J → I → S → Bool => best (fun j => best (fun i => sc (A j i)) + sc (y j))) := by
    intro y
    obtain ⟨j₁, hj₁⟩ := exists_eq_best (fun j => sc (y j))
    have h3 : avg (fun A : J → I → S → Bool => best (fun i => sc (A j₁ i)) + sc (y j₁)) =
        Mg I S + sc (y j₁) := by
      rw [avg_add, avg_const]
      congr 1
      exact avg_proj j₁ (fun a : I → S → Bool => best (fun i => sc (a i)))
    rw [hj₁, ← h3]
    apply avg_mono
    intro A
    exact le_best (fun j => best (fun i => sc (A j i)) + sc (y j)) j₁
  calc Mg I S + Mg J T
      = avg (fun y : J → T → Bool => Mg I S + best (fun j => sc (y j))) := by
        rw [avg_add, avg_const]; rfl
    _ ≤ avg (fun y : J → T → Bool => avg (fun A : J → I → S → Bool =>
          best (fun j => best (fun i => sc (A j i)) + sc (y j)))) := avg_mono step2
    _ = avg (fun A : J → I → S → Bool => avg (fun y : J → T → Bool =>
          best (fun j => best (fun i => sc (A j i)) + sc (y j)))) := avg_comm _
    _ ≤ _ := avg_mono step1

lemma best_comp_equiv {I I' : Type} [Fintype I] [Fintype I'] [Nonempty I] (e : I ≃ I')
    (f : I' → ℝ) : best (fun i => f (e i)) = best f := by
  have : Nonempty I' := ⟨e (Classical.arbitrary I)⟩
  apply le_antisymm
  · exact best_le _ _ (fun i => le_best f (e i))
  · apply best_le
    intro i'
    have := le_best (fun i => f (e i)) (e.symm i')
    simpa using this

lemma sc_comp_equiv {T T' : Type} [Fintype T] [Fintype T'] (e : T ≃ T') (w : T' → Bool) :
    sc (fun x => w (e x)) = sc w := by
  unfold sc
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma Mg_congr {I I' T T' : Type} [Fintype I] [Fintype I'] [Fintype T] [Fintype T']
    [DecidableEq I] [DecidableEq I'] [DecidableEq T] [DecidableEq T'] [Nonempty I]
    (e : I ≃ I') (e' : T ≃ T') : Mg I T = Mg I' T' := by
  unfold Mg
  let Φ : (I' → T' → Bool) ≃ (I → T → Bool) :=
    ⟨fun a i x => a (e i) (e' x), fun b i' x' => b (e.symm i') (e'.symm x'),
      fun a => by funext i' x'; simp, fun b => by funext i x; simp⟩
  rw [← avg_equiv Φ]
  apply avg_congr
  intro a
  have h : ∀ i, sc ((Φ a) i) = sc (a (e i)) := fun i => sc_comp_equiv e' (a (e i))
  rw [show (fun i => sc ((Φ a) i)) = (fun i => (fun i' => sc (a i')) (e i)) from funext h]
  exact best_comp_equiv e (fun i' => sc (a i'))

lemma Mg_le_sum {I R T : Type} [Fintype I] [Fintype R] [Fintype T]
    [DecidableEq I] [DecidableEq R] [DecidableEq T] [Nonempty I] :
    Mg I T ≤ Mg (I ⊕ R) T := by
  unfold Mg
  rw [← avg_equiv (Equiv.sumArrowEquivProdArrow I R (T → Bool)).symm
    (fun a : I ⊕ R → T → Bool => best (fun c => sc (a c))), avg_prod]
  apply avg_mono
  intro a
  have h1 : best (fun i => sc (a i)) =
      avg (fun _ : R → T → Bool => best (fun i => sc (a i))) := (avg_const _).symm
  rw [h1]
  apply avg_mono
  intro b
  apply best_le
  intro i
  exact le_best (fun c : I ⊕ R =>
    sc (((Equiv.sumArrowEquivProdArrow I R (T → Bool)).symm (a, b)) c)) (Sum.inl i)

lemma M_mono_k {k k' t : ℕ} (hk : 1 ≤ k) (h : k ≤ k') : M k t ≤ M k' t := by
  rw [M_eq, M_eq]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have e : Fin k ⊕ Fin (k' - k) ≃ Fin k' := finSumFinEquiv.trans (finCongr (by omega))
  calc Mg (Fin k) (Fin t) ≤ Mg (Fin k ⊕ Fin (k' - k)) (Fin t) := Mg_le_sum
    _ = Mg (Fin k') (Fin t) := Mg_congr e (Equiv.refl _)

lemma M_superadd (k l s t : ℕ) (hk : 0 < k) (hl : 0 < l) :
    M k s + M l t ≤ M (k * l) (s + t) := by
  rw [M_eq, M_eq, M_eq]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  calc Mg (Fin k) (Fin s) + Mg (Fin l) (Fin t)
      ≤ Mg (Fin k × Fin l) (Fin s ⊕ Fin t) := superadd
    _ = Mg (Fin (k * l)) (Fin (s + t)) := Mg_congr finProdFinEquiv finSumFinEquiv

lemma Mg_nonneg {I T : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    [Nonempty I] : 0 ≤ Mg I T := by
  unfold Mg
  have i₀ : I := Classical.arbitrary I
  have h : avg (fun a : I → T → Bool => sc (a i₀)) = 0 := by
    rw [avg_proj i₀ (fun w : T → Bool => sc w)]
    exact avg_sc_zero
  rw [← h]
  apply avg_mono
  intro a
  exact le_best (fun i => sc (a i)) i₀

lemma M_nonneg {k t : ℕ} (hk : 1 ≤ k) : 0 ≤ M k t := by
  rw [M_eq]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact Mg_nonneg

lemma M_one_le (t : ℕ) : M 1 t ≤ 0 := by
  rw [M_eq]
  unfold Mg
  have h : avg (fun a : Fin 1 → Fin t → Bool => sc (a 0)) = 0 := by
    rw [avg_proj (0 : Fin 1) (fun w : Fin t → Bool => sc w)]
    exact avg_sc_zero
  rw [← h]
  apply avg_mono
  intro a
  apply best_le
  intro i
  rw [Subsingleton.elim i 0]

lemma sc_le {t : ℕ} (w : Fin t → Bool) : sc w ≤ t := by
  unfold sc
  calc (∑ i, if w i then (1:ℝ) else -1) ≤ ∑ _i : Fin t, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> norm_num
    _ = t := by simp

lemma M_le_t {k t : ℕ} (hk : 1 ≤ k) : M k t ≤ t := by
  rw [M_eq]
  unfold Mg
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  calc avg (fun a : Fin k → Fin t → Bool => best (fun i => sc (a i)))
      ≤ avg (fun _ : Fin k → Fin t → Bool => (t:ℝ)) := by
        apply avg_mono
        intro a
        exact best_le _ _ (fun i => sc_le (a i))
    _ = t := avg_const _

lemma sc_fin_one (w : Fin 1 → Bool) : sc w = if w 0 then 1 else -1 := by
  unfold sc
  simp

lemma M_step_lb {k : ℕ} (hk : 1 ≤ k) : 1 - 2 / (2:ℝ) ^ k ≤ M k 1 := by
  rw [M_eq]
  unfold Mg avg
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hcard : (Fintype.card (Fin k → Fin 1 → Bool) : ℝ) = (2:ℝ) ^ k := by
    simp
  rw [hcard]
  have hpos : (0:ℝ) < (2:ℝ) ^ k := by positivity
  rw [le_div_iff₀ hpos]
  have hpt : ∀ a : Fin k → Fin 1 → Bool,
      (1 : ℝ) - 2 * (if a = (fun _ _ => false) then 1 else 0) ≤ best (fun i => sc (a i)) := by
    intro a
    by_cases ha : a = (fun _ _ => false)
    · rw [if_pos ha]
      have := le_best (fun i => sc (a i)) ⟨0, hk⟩
      have h2 : sc (a ⟨0, hk⟩) = -1 := by
        rw [sc_fin_one, ha]
        simp
      linarith
    · rw [if_neg ha]
      have : ∃ i, a i 0 = true := by
        by_contra hcon
        push Not at hcon
        apply ha
        funext i x
        rw [Subsingleton.elim x 0]
        simpa using hcon i
      obtain ⟨i, hi⟩ := this
      have h1 := le_best (fun i => sc (a i)) i
      have h2 : sc (a i) = 1 := by
        rw [sc_fin_one, hi]
        simp
      linarith
  calc (1 - 2 / (2:ℝ) ^ k) * (2:ℝ) ^ k = (2:ℝ) ^ k - 2 := by field_simp
    _ = ∑ a : Fin k → Fin 1 → Bool, ((1 : ℝ) - 2 * (if a = (fun _ _ => false) then 1 else 0)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp
    _ ≤ _ := Finset.sum_le_sum (fun a _ => hpt a)

lemma sum_succ {N : Type} [AddCommMonoid N] {t : ℕ} (f : (Fin (t + 1) → Bool) → N) :
    ∑ u, f u = ∑ w : Fin t → Bool, (f (Fin.cons true w) + f (Fin.cons false w)) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => Bool))
    (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]

lemma sc_cons {t : ℕ} (b : Bool) (w : Fin t → Bool) :
    sc (Fin.cons b w : Fin (t + 1) → Bool) = (if b then 1 else -1) + sc w := by
  unfold sc
  rw [Fin.sum_univ_succ]
  simp

def cnt {t : ℕ} (w : Fin t → Bool) : ℕ := ∑ i, if w i then 1 else 0

lemma cnt_cons {t : ℕ} (b : Bool) (w : Fin t → Bool) :
    cnt (Fin.cons b w : Fin (t + 1) → Bool) = (if b then 1 else 0) + cnt w := by
  unfold cnt
  rw [Fin.sum_univ_succ]
  simp

lemma sc_eq_cnt {t : ℕ} (w : Fin t → Bool) : sc w = 2 * (cnt w : ℝ) - t := by
  unfold sc cnt
  push_cast
  rw [Finset.mul_sum]
  have h : (t : ℝ) = ∑ _i : Fin t, (1:ℝ) := by simp
  rw [h, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> norm_num

lemma cnt_le {t : ℕ} (w : Fin t → Bool) : cnt w ≤ t := by
  unfold cnt
  calc (∑ i, if w i then 1 else 0) ≤ ∑ _i : Fin t, 1 := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> simp
    _ = t := by simp

lemma card_cnt : ∀ (t j : ℕ),
    ∑ w : Fin t → Bool, (if cnt w = j then 1 else 0) = t.choose j := by
  intro t
  induction t with
  | zero =>
    intro j
    cases j with
    | zero => simp [cnt]
    | succ j => simp [cnt]
  | succ t ih =>
    intro j
    rw [sum_succ, Finset.sum_add_distrib]
    have h1 : ∀ w : Fin t → Bool, cnt (Fin.cons true w : Fin (t + 1) → Bool) = cnt w + 1 :=
      fun w => by rw [cnt_cons]; simp [add_comm]
    have h2 : ∀ w : Fin t → Bool, cnt (Fin.cons false w : Fin (t + 1) → Bool) = cnt w :=
      fun w => by rw [cnt_cons]; simp
    simp only [h1, h2]
    cases j with
    | zero => simp [ih 0]
    | succ j =>
      simp only [Nat.add_right_cancel_iff]
      rw [ih j, ih (j + 1), Nat.choose_succ_succ]

lemma Z_eq (t : ℕ) :
    ∑ w : Fin t → Bool, ∑ w' : Fin t → Bool, (if cnt w = cnt w' then 1 else 0) =
      t.centralBinom := by
  have h1 : ∀ w : Fin t → Bool,
      ∑ w' : Fin t → Bool, (if cnt w = cnt w' then 1 else 0) = t.choose (cnt w) := by
    intro w
    rw [← card_cnt t (cnt w)]
    apply Finset.sum_congr rfl
    intro w' _
    simp only [eq_comm]
  rw [Finset.sum_congr rfl (fun w _ => h1 w)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin t → Bool => cnt w)
    (t := Finset.range (t + 1))
    (fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (cnt_le w)))]
  have h2 : ∀ j ∈ Finset.range (t + 1),
      ∑ w ∈ (univ.filter (fun w : Fin t → Bool => cnt w = j)), t.choose (cnt w) =
        (t.choose j) ^ 2 := by
    intro j _
    have h3 : ∀ w ∈ univ.filter (fun w : Fin t → Bool => cnt w = j),
        t.choose (cnt w) = t.choose j := by
      intro w hw
      rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, Finset.card_filter, card_cnt, sq]
  rw [Finset.sum_congr rfl h2, Nat.sum_range_choose_sq, Nat.centralBinom]

noncomputable def D (t : ℕ) : ℝ :=
  ∑ w : Fin t → Bool, ∑ w' : Fin t → Bool, |sc w - sc w'|

lemma abs_id (n : ℤ) (d : ℝ) (hd : d = 2 * n) :
    |d| + |d + 2| + (|d - 2| + |d|) = 4 * |d| + 4 * (if d = 0 then 1 else 0) := by
  rcases lt_trichotomy n 0 with h | h | h
  · have h1 : (n:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    have hne : d ≠ 0 := by linarith
    rw [if_neg hne, abs_of_nonpos (by linarith : d ≤ 0), abs_of_nonpos (by linarith : d + 2 ≤ 0),
      abs_of_nonpos (by linarith : d - 2 ≤ 0)]
    ring
  · subst h
    have h0 : d = 0 := by simpa using hd
    subst h0
    norm_num
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast h
    have hne : d ≠ 0 := by linarith
    rw [if_neg hne, abs_of_nonneg (by linarith : 0 ≤ d), abs_of_nonneg (by linarith : 0 ≤ d + 2),
      abs_of_nonneg (by linarith : 0 ≤ d - 2)]
    ring

lemma D_succ (t : ℕ) : D (t + 1) = 4 * D t + 4 * (t.centralBinom : ℝ) := by
  have hZ : (t.centralBinom : ℝ) = ∑ w : Fin t → Bool, ∑ w' : Fin t → Bool,
      (if cnt w = cnt w' then (1:ℝ) else 0) := by
    rw [← Z_eq t]
    push_cast
    rfl
  unfold D
  rw [hZ, sum_succ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [sum_succ, sum_succ, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w' _
  simp only [sc_cons, ↓reduceIte, Bool.false_eq_true]
  have hpar : sc w - sc w' = 2 * (((cnt w : ℤ) - (cnt w' : ℤ) : ℤ) : ℝ) := by
    rw [sc_eq_cnt, sc_eq_cnt]
    push_cast
    ring
  have key := abs_id ((cnt w : ℤ) - cnt w') (sc w - sc w') hpar
  have hiff : (sc w - sc w' = 0) ↔ cnt w = cnt w' := by
    rw [sc_eq_cnt, sc_eq_cnt]
    constructor
    · intro h
      have h' : (cnt w : ℝ) = cnt w' := by linarith
      exact_mod_cast h'
    · intro h
      rw [h]
      ring
  have e1 : (1 + sc w - (1 + sc w')) = sc w - sc w' := by ring
  have e2 : (1 + sc w - (-1 + sc w')) = (sc w - sc w') + 2 := by ring
  have e3 : (-1 + sc w - (1 + sc w')) = (sc w - sc w') - 2 := by ring
  have e4 : (-1 + sc w - (-1 + sc w')) = sc w - sc w' := by ring
  rw [e1, e2, e3, e4, key]
  simp only [hiff]

lemma D_eq (t : ℕ) : D t = 2 * t * (t.centralBinom : ℝ) := by
  induction t with
  | zero => simp [D]
  | succ t ih =>
    rw [D_succ, ih]
    have h : ((t:ℝ) + 1) * ((t + 1).centralBinom : ℝ) = 2 * (2 * t + 1) * (t.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ t
    push_cast
    calc 4 * (2 * (t:ℝ) * (t.centralBinom : ℝ)) + 4 * (t.centralBinom : ℝ)
        = 2 * (2 * (2 * t + 1) * (t.centralBinom : ℝ)) := by ring
      _ = 2 * (((t:ℝ) + 1) * ((t + 1).centralBinom : ℝ)) := by rw [h]
      _ = 2 * ((t:ℝ) + 1) * ((t + 1).centralBinom : ℝ) := by ring

lemma best_fin_two (f : Fin 2 → ℝ) : best f = max (f 0) (f 1) := by
  apply le_antisymm
  · apply best_le
    intro i
    fin_cases i <;> simp
  · exact max_le (le_best f 0) (le_best f 1)

lemma max_eq' (a b : ℝ) : max a b = (a + b) / 2 + |a - b| / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    ring

theorem M_two (t : ℕ) : M 2 t = t * (t.centralBinom : ℝ) / 4 ^ t := by
  rw [M_eq]
  unfold Mg
  have h1 : avg (fun a : Fin 2 → Fin t → Bool => best (fun i => sc (a i))) =
      avg (fun p : (Fin t → Bool) × (Fin t → Bool) => max (sc p.1) (sc p.2)) := by
    rw [← avg_equiv (piFinTwoEquiv (fun _ => Fin t → Bool)).symm
      (fun a : Fin 2 → Fin t → Bool => best (fun i => sc (a i)))]
    apply avg_congr
    intro p
    rw [best_fin_two]
    rfl
  rw [h1]
  unfold avg
  rw [Fintype.sum_prod_type]
  have hA : ∑ w : Fin t → Bool, ∑ w' : Fin t → Bool, (sc w + sc w') / 2 = 0 := by
    have h : ∀ w : Fin t → Bool, ∑ w' : Fin t → Bool, (sc w + sc w') / 2 =
        (Fintype.card (Fin t → Bool) : ℝ) * sc w / 2 := by
      intro w
      rw [← Finset.sum_div, Finset.sum_add_distrib, sum_sc_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, add_zero]
    rw [Finset.sum_congr rfl (fun w _ => h w), ← Finset.sum_div, ← Finset.mul_sum, sum_sc_zero]
    simp
  have h2 : ∑ w : Fin t → Bool, ∑ w' : Fin t → Bool, max (sc w) (sc w') = D t / 2 := by
    simp only [max_eq', Finset.sum_add_distrib]
    rw [hA, zero_add]
    unfold D
    simp only [Finset.sum_div]
  rw [h2, D_eq]
  have hc : (Fintype.card ((Fin t → Bool) × (Fin t → Bool)) : ℝ) = 4 ^ t := by
    simp
    rw [← mul_pow]
    norm_num
  rw [hc]
  ring

noncomputable def A (s : ℕ) : ℝ := (s:ℝ) * (s.centralBinom : ℝ) ^ 2 / 16 ^ s

lemma A_mono (s : ℕ) : A s ≤ A (s + 1) := by
  unfold A
  have h' : ((s:ℝ) + 1) * ((s + 1).centralBinom : ℝ) = 2 * (2 * s + 1) * (s.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ s
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have h16 : (16:ℝ) ^ (s + 1) = 16 * 16 ^ s := by ring
  rw [h16]
  have hp : (0:ℝ) < 16 ^ s := by positivity
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have key : 16 * (s:ℝ) * (s.centralBinom : ℝ) ^ 2 ≤
      ((s:ℝ) + 1) * ((s + 1).centralBinom : ℝ) ^ 2 := by
    have e : ((s:ℝ) + 1) * (((s:ℝ) + 1) * ((s + 1).centralBinom : ℝ) ^ 2) =
        (2 * (2 * s + 1) * (s.centralBinom : ℝ)) ^ 2 := by
      rw [← h']
      ring
    have h3 : ((s:ℝ) + 1) * (16 * (s:ℝ) * (s.centralBinom : ℝ) ^ 2) ≤
        ((s:ℝ) + 1) * (((s:ℝ) + 1) * ((s + 1).centralBinom : ℝ) ^ 2) := by
      rw [e]
      nlinarith [sq_nonneg (s.centralBinom : ℝ)]
    exact le_of_mul_le_mul_left h3 (by linarith)
  nlinarith

lemma A_ge1 : ∀ s : ℕ, 1 ≤ s → 1 / 4 ≤ A s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    have h : Nat.centralBinom 1 = 2 := by decide
    norm_num [A, h]
  | succ n _ ih => exact le_trans ih (A_mono n)

lemma A_ge2 : ∀ s : ℕ, 2 ≤ s → 9 / 32 ≤ A s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    have h : Nat.centralBinom 2 = 6 := by decide
    norm_num [A, h]
  | succ n _ ih => exact le_trans ih (A_mono n)

lemma M2_sq (s : ℕ) : (M 2 s) ^ 2 = s * A s := by
  rw [M_two]
  unfold A
  have h : (16:ℝ) ^ s = (4 ^ s) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h]
  field_simp

lemma avg_sum {Ω ι : Type} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℝ) :
    avg (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

lemma sum_exp (lam : ℝ) : ∀ t : ℕ, ∑ w : Fin t → Bool, Real.exp (lam * sc w) =
    (Real.exp lam + Real.exp (-lam)) ^ t := by
  intro t
  induction t with
  | zero => simp [sc]
  | succ t ih =>
    rw [sum_succ, pow_succ, ← ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    simp only [sc_cons, ↓reduceIte, Bool.false_eq_true]
    rw [show lam * (1 + sc w) = lam * sc w + lam by ring,
      show lam * (-1 + sc w) = lam * sc w + -lam by ring, Real.exp_add, Real.exp_add]
    ring

lemma avg_exp_le (lam : ℝ) (t : ℕ) :
    avg (fun w : Fin t → Bool => Real.exp (lam * sc w)) ≤ Real.exp (t * lam ^ 2 / 2) := by
  unfold avg
  rw [sum_exp]
  have hc : (Fintype.card (Fin t → Bool) : ℝ) = 2 ^ t := by simp
  rw [hc, ← div_pow]
  have h1 : (Real.exp lam + Real.exp (-lam)) / 2 = Real.cosh lam := (Real.cosh_eq lam).symm
  rw [h1]
  calc Real.cosh lam ^ t ≤ (Real.exp (lam ^ 2 / 2)) ^ t :=
        pow_le_pow_left₀ (le_trans (by norm_num) (Real.one_le_cosh lam))
          (Real.cosh_le_exp_half_sq lam) t
    _ = Real.exp (t * lam ^ 2 / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

lemma M_mgf {k t : ℕ} (hk : 1 ≤ k) (lam : ℝ) (_hl : 0 < lam) :
    lam * M k t ≤ Real.log k + t * lam ^ 2 / 2 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  set K : ℝ := k * Real.exp (t * lam ^ 2 / 2) with hK
  have hKpos : 0 < K := by positivity
  have hlogK : Real.log K = Real.log k + t * lam ^ 2 / 2 := by
    rw [hK, Real.log_mul (ne_of_gt hkpos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  rw [← hlogK, M_eq]
  unfold Mg
  -- average of exp(lam * best) is at most K
  have hE : avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * best (fun i => sc (a i)))) ≤ K := by
    calc avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * best (fun i => sc (a i))))
        ≤ avg (fun a : Fin k → Fin t → Bool => ∑ i ∈ Finset.univ, Real.exp (lam * sc (a i))) := by
          apply avg_mono
          intro a
          obtain ⟨i, hi⟩ := exists_eq_best (fun i => sc (a i))
          rw [hi]
          exact Finset.single_le_sum (f := fun i => Real.exp (lam * sc (a i)))
            (fun j _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i)
      _ = ∑ i ∈ (Finset.univ : Finset (Fin k)),
            avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * sc (a i))) := avg_sum _ _
      _ = ∑ _i ∈ (Finset.univ : Finset (Fin k)),
            avg (fun w : Fin t → Bool => Real.exp (lam * sc w)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact avg_proj i (fun w : Fin t → Bool => Real.exp (lam * sc w))
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin k)), Real.exp (t * lam ^ 2 / 2) :=
          Finset.sum_le_sum (fun i _ => avg_exp_le lam t)
      _ = K := by simp [hK]
  -- tangent line bound
  have hpt : ∀ a : Fin k → Fin t → Bool,
      lam * best (fun i => sc (a i)) ≤
        Real.exp (lam * best (fun i => sc (a i))) / K - 1 + Real.log K := by
    intro a
    have h1 := Real.add_one_le_exp (lam * best (fun i => sc (a i)) - Real.log K)
    rw [Real.exp_sub, Real.exp_log hKpos] at h1
    linarith
  have h2 : avg (fun a : Fin k → Fin t → Bool => lam * best (fun i => sc (a i))) ≤
      avg (fun a : Fin k → Fin t → Bool =>
        Real.exp (lam * best (fun i => sc (a i))) / K + (- 1 + Real.log K)) := by
    apply avg_mono
    intro a
    have := hpt a
    linarith
  rw [avg_add, avg_const] at h2
  have h3 : avg (fun a : Fin k → Fin t → Bool => lam * best (fun i => sc (a i))) =
      lam * avg (fun a : Fin k → Fin t → Bool => best (fun i => sc (a i))) := by
    unfold avg
    rw [← Finset.mul_sum, mul_div_assoc]
  have h4 : avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * best (fun i => sc (a i))) / K) =
      avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * best (fun i => sc (a i)))) / K := by
    unfold avg
    rw [← Finset.sum_div, div_right_comm]
  rw [h3, h4] at h2
  have h5 : avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * best (fun i => sc (a i)))) / K
      ≤ 1 := by
    rw [div_le_one hKpos]
    exact hE
  linarith

lemma M_le_sqrt {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    M k t ≤ Real.sqrt (2 * t * Real.log k) := by
  rcases Nat.eq_or_lt_of_le hk with h1 | h1
  · rw [← h1]
    simp only [Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero]
    exact M_one_le t
  · have hk2 : (2:ℝ) ≤ k := by exact_mod_cast h1
    have htpos : (0:ℝ) < t := by exact_mod_cast ht
    have hlog : 0 < Real.log k := Real.log_pos (by linarith)
    set s := Real.sqrt (2 * t * Real.log k) with hs
    have hspos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hsq : s ^ 2 = 2 * t * Real.log k := Real.sq_sqrt (by positivity)
    have h := M_mgf (t := t) hk (s / t) (by positivity)
    have e : Real.log k + t * (s / t) ^ 2 / 2 = s / t * s := by
      field_simp
      nlinarith
    rw [e] at h
    exact le_of_mul_le_mul_left h (by positivity)

lemma M_pow (k s : ℕ) (hk : 1 ≤ k) : ∀ n : ℕ, (n:ℝ) * M k s ≤ M (k ^ n) (n * s) := by
  intro n
  induction n with
  | zero => simpa using M_nonneg (k := 1) (t := 0) le_rfl
  | succ n ih =>
    have h := M_superadd (k ^ n) k (n * s) s (pow_pos hk n) hk
    rw [pow_succ, add_one_mul]
    push_cast
    linarith

lemma M_mix {k t : ℕ} (k1 k2 s1 s2 n1 n2 : ℕ) (h1 : 1 ≤ k1) (h2 : 1 ≤ k2)
    (hk : k1 ^ n1 * k2 ^ n2 ≤ k) (ht : n1 * s1 + n2 * s2 = t) :
    (n1:ℝ) * M k1 s1 + n2 * M k2 s2 ≤ M k t := by
  subst ht
  have a := M_pow k1 s1 h1 n1
  have b := M_pow k2 s2 h2 n2
  have c := M_superadd (k1 ^ n1) (k2 ^ n2) (n1 * s1) (n2 * s2) (pow_pos h1 _) (pow_pos h2 _)
  have d := M_mono_k (t := n1 * s1 + n2 * s2) (Nat.mul_pos (pow_pos h1 n1) (pow_pos h2 n2)) hk
  linarith

lemma M41 : 7 / 8 ≤ M 4 1 := by
  have h := M_step_lb (k := 4) (by norm_num)
  norm_num at h
  linarith

lemma M21 : 1 / 2 ≤ M 2 1 := by
  have h := M_step_lb (k := 2) (by norm_num)
  norm_num at h
  linarith

lemma M31 : 3 / 4 ≤ M 3 1 := by
  have h := M_step_lb (k := 3) (by norm_num)
  norm_num at h
  linarith

lemma M22 : M 2 2 = 3 / 4 := by
  rw [M_two]
  have h : Nat.centralBinom 2 = 6 := by decide
  rw [h]
  norm_num

lemma fin_lb {k t : ℕ} (g a : ℝ) (hg : 0 ≤ g) (hgM : g ≤ M k t)
    (ha : (t:ℝ) * Real.log k ≤ a) (h : a ≤ 4 * g ^ 2) :
    Real.sqrt ((t:ℝ) * Real.log k) / 2 ≤ M k t := by
  have h1 : Real.sqrt ((t:ℝ) * Real.log k) ≤ 2 * g :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  linarith

lemma lb_big {k t : ℕ} (h : 4 ^ t ≤ k) : 7 * (t:ℝ) / 8 ≤ M k t := by
  have h1 := M_mix (k := k) (t := t) 4 1 1 0 t 0 (by norm_num) le_rfl (by simpa using h) (by simp)
  have e : ((0:ℕ):ℝ) * M 1 0 = 0 := by simp
  have h41 := M41
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith [mul_le_mul_of_nonneg_left h41 ht0]

lemma log_le_of_lt_pow {k m : ℕ} (hk : 1 ≤ k) (h : k < 2 ^ (m + 1)) :
    Real.log k ≤ ((m:ℝ) + 1) * Real.log 2 := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have h' : (k:ℝ) ≤ 2 ^ (m + 1) := by exact_mod_cast le_of_lt h
  have h2 := Real.log_le_log hk0 h'
  rw [Real.log_pow] at h2
  push_cast at h2
  exact h2

lemma log_le_c {k m : ℕ} (hk : 1 ≤ k) (h : k < 2 ^ (m + 1)) :
    Real.log k ≤ ((m:ℝ) + 1) * 0.6931471808 := by
  have h1 := log_le_of_lt_pow hk h
  have h2 := Real.log_two_lt_d9
  have h3 : (0:ℝ) ≤ (m:ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (le_of_lt h2) h3]

lemma lb_caseA {k t m : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hlo : 2 ^ m ≤ k) (hhi : k < 2 ^ (m + 1))
    (htm : t < m) (hmt : m < 2 * t) :
    Real.sqrt ((t:ℝ) * Real.log k) / 2 ≤ M k t := by
  obtain ⟨b, hb⟩ : ∃ b, m = t + b := ⟨m - t, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, t = d + b := ⟨t - b, by omega⟩
  have hb1 : 1 ≤ b := by omega
  have hpow : 2 ^ d * 4 ^ b = 2 ^ m := by
    rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hmix := M_mix (k := k) (t := t) 2 4 1 1 d b (by norm_num) (by norm_num)
    (by rw [hpow]; exact hlo) (by omega)
  have hmR : (m:ℝ) = t + b := by exact_mod_cast hb
  have hdR : (t:ℝ) = d + b := by exact_mod_cast hd
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb1
  have htR : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have h21 := M21
  have h41 := M41
  have hlog := log_le_c hk hhi
  apply fin_lb ((4 * (t:ℝ) + 3 * b) / 8) ((t:ℝ) * (((m:ℝ) + 1) * 0.6931471808))
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left h21 hd0,
      mul_le_mul_of_nonneg_left h41 (le_trans zero_le_one hbR)]
  · exact mul_le_mul_of_nonneg_left hlog (by positivity)
  · rw [hmR]
    nlinarith [mul_le_mul_of_nonneg_left hbR (le_trans zero_le_one htR), sq_nonneg (t:ℝ),
      sq_nonneg (b:ℝ)]

lemma G_sq (α q d r x y : ℝ) (hα : 0 ≤ α) (hq : 1 ≤ q) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx2 : α * q ≤ x ^ 2) (hy2 : α * (q + 1) ≤ y ^ 2) :
    α * ((d + r) ^ 2 * q + r ^ 2 + 4 / 5 * r * d) ≤ (d * x + r * y) ^ 2 := by
  have hq0 : 0 ≤ q := by linarith
  have hxy : α * (q + 2 / 5) ≤ x * y := by
    have h1 : (α * (q + 2 / 5)) ^ 2 ≤ (x * y) ^ 2 := by
      have h2 : (α * q) * (α * (q + 1)) ≤ x ^ 2 * y ^ 2 :=
        mul_le_mul hx2 hy2 (mul_nonneg hα (by linarith)) (sq_nonneg x)
      have h3 : (α * (q + 2 / 5)) ^ 2 ≤ (α * q) * (α * (q + 1)) := by
        nlinarith [mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hq), sq_nonneg α]
      calc (α * (q + 2 / 5)) ^ 2 ≤ (α * q) * (α * (q + 1)) := h3
        _ ≤ x ^ 2 * y ^ 2 := h2
        _ = (x * y) ^ 2 := by ring
    exact le_of_sq_le_sq h1 (mul_nonneg hx hy)
  nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg d),
    mul_le_mul_of_nonneg_left hy2 (sq_nonneg r),
    mul_le_mul_of_nonneg_left hxy (mul_nonneg hd hr)]

lemma lb_split {k t m q r : ℕ} (α : ℝ) (hα : 0 ≤ α) (hlo : 2 ^ m ≤ k) (hq : 1 ≤ q)
    (hr : r ≤ m) (htq : t = m * q + r) (hA1 : α ≤ A q) (hA2 : α ≤ A (q + 1)) :
    ∃ g : ℝ, 0 ≤ g ∧ g ≤ M k t ∧
      α * ((m:ℝ) ^ 2 * q + (r:ℝ) ^ 2 + 4 / 5 * r * ((m:ℝ) - r)) ≤ g ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + r := ⟨m - r, by omega⟩
  have hx := M_nonneg (k := 2) (t := q) (by norm_num)
  have hy := M_nonneg (k := 2) (t := q + 1) (by norm_num)
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨d * M 2 q + r * M 2 (q + 1), by positivity, ?_, ?_⟩
  · apply M_mix 2 2 q (q + 1) d r (by norm_num) (by norm_num)
    · rw [← pow_add]
      exact hlo
    · rw [htq]
      ring
  · have hx2 : α * q ≤ (M 2 q) ^ 2 := by
      rw [M2_sq]
      nlinarith [mul_le_mul_of_nonneg_left hA1 hq0]
    have hy2 : α * ((q:ℝ) + 1) ≤ (M 2 (q + 1)) ^ 2 := by
      rw [M2_sq]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hA2 (by linarith : (0:ℝ) ≤ (q:ℝ) + 1)]
    have h := G_sq α q d r (M 2 q) (M 2 (q + 1)) hα (by exact_mod_cast hq) (Nat.cast_nonneg d)
      (Nat.cast_nonneg r) hx hy hx2 hy2
    push_cast
    have e : α * (((d:ℝ) + r) ^ 2 * q + (r:ℝ) ^ 2 + 4 / 5 * r * ((d:ℝ) + r - r)) =
        α * (((d:ℝ) + r) ^ 2 * q + (r:ℝ) ^ 2 + 4 / 5 * r * d) := by ring
    rw [e]
    exact h

lemma lb_caseB {k t m : ℕ} (hk : 1 ≤ k) (hm3 : 3 ≤ m) (hlo : 2 ^ m ≤ k)
    (hhi : k < 2 ^ (m + 1)) (hmt : m ≤ t) :
    Real.sqrt ((t:ℝ) * Real.log k) / 2 ≤ M k t := by
  have hq : 1 ≤ t / m := Nat.div_pos hmt (by omega)
  have hr : t % m ≤ m := le_of_lt (Nat.mod_lt t (by omega))
  have htq : t = m * (t / m) + t % m := (Nat.div_add_mod t m).symm
  obtain ⟨g, hg0, hgM, hg2⟩ := lb_split (k := k) (1 / 4) (by norm_num) hlo hq hr htq
    (A_ge1 _ hq) (A_ge1 _ (by omega))
  have hlog := log_le_c hk hhi
  have htR : (t:ℝ) = m * (t / m : ℕ) + (t % m : ℕ) := by exact_mod_cast htq
  have hqR : (1:ℝ) ≤ ((t / m : ℕ) : ℝ) := by exact_mod_cast hq
  have hr0 : (0:ℝ) ≤ ((t % m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm3
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  apply fin_lb g ((t:ℝ) * (((m:ℝ) + 1) * 0.6931471808)) hg0 hgM
    (mul_le_mul_of_nonneg_left hlog ht0)
  rw [htR]
  generalize ((t / m : ℕ) : ℝ) = q at *
  generalize ((t % m : ℕ) : ℝ) = r at *
  have h1 : 0 ≤ ((m:ℝ) - 3) * ((m:ℝ) * q) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h2 : 0 ≤ ((m:ℝ) - 3) * q + 3 * (q - 1) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h3 : 0 ≤ r * ((m:ℝ) - 3) := mul_nonneg hr0 (by linarith)
  have h4 : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
  nlinarith [hg2, h1, h2, h3, h4]

lemma log_three_le : Real.log 3 ≤ 9 / 8 := by
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h98 : Real.log 9 = Real.log 8 + Real.log (9 / 8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h1 : Real.log (9 / 8) ≤ 9 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith [Real.log_two_lt_d9]

lemma lb_k2 {t : ℕ} (ht : 1 ≤ t) :
    Real.sqrt ((t:ℝ) * Real.log ((2:ℕ):ℝ)) / 2 ≤ M 2 t := by
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  apply fin_lb (M 2 t) t (M_nonneg (by norm_num)) le_rfl
  · push_cast
    nlinarith [Real.log_two_lt_d9]
  · rw [M2_sq]
    nlinarith [mul_le_mul_of_nonneg_left (A_ge1 t ht) ht0]

lemma lb_k3 {t : ℕ} (ht : 1 ≤ t) :
    Real.sqrt ((t:ℝ) * Real.log ((3:ℕ):ℝ)) / 2 ≤ M 3 t := by
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have hl3 := log_three_le
  rcases Nat.eq_or_lt_of_le ht with h1 | h1
  · subst h1
    apply fin_lb (3 / 4) (9 / 8) (by norm_num) M31
    · push_cast
      linarith
    · norm_num
  · apply fin_lb (M 2 t) ((t:ℝ) * (9 / 8)) (M_nonneg (by norm_num))
      (M_mono_k (by norm_num) (by norm_num))
    · push_cast
      exact mul_le_mul_of_nonneg_left hl3 ht0
    · rw [M2_sq]
      nlinarith [mul_le_mul_of_nonneg_left (A_ge2 t h1) ht0]

lemma lb_m2 {k t : ℕ} (hlo : 4 ≤ k) (hhi : k < 8) (h2t : 2 ≤ t) :
    Real.sqrt ((t:ℝ) * Real.log k) / 2 ≤ M k t := by
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have hlog2 : Real.log k ≤ 2 := by
    have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [Real.log_le_iff_le_exp hk0]
    have h7 : (k:ℝ) ≤ 7 := by exact_mod_cast (by omega : k ≤ 7)
    have e := Real.exp_one_gt_d9
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hlo' : 2 ^ 2 ≤ k := by simpa using hlo
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · have htq : t = 2 * (t / 2) + 0 := by omega
    obtain ⟨g, hg0, hgM, hg2⟩ := lb_split (k := k) (m := 2) (q := t / 2) (r := 0) (1 / 4)
      (by norm_num) hlo' (by omega) (by norm_num) htq (A_ge1 _ (by omega)) (A_ge1 _ (by omega))
    have htR : (t:ℝ) = 2 * (t / 2 : ℕ) := by exact_mod_cast (by omega : t = 2 * (t / 2))
    apply fin_lb g ((t:ℝ) * 2) hg0 hgM (mul_le_mul_of_nonneg_left hlog2 ht0)
    norm_num at hg2
    rw [htR]
    linarith
  · by_cases h3 : t = 3
    · subst h3
      have hmix := M_mix (k := k) (t := 3) 2 2 1 2 1 1 (by norm_num) (by norm_num)
        (by simpa using hlo) (by norm_num)
      have h21 := M21
      have h22 := M22
      apply fin_lb (5 / 4) 6 (by norm_num)
      · push_cast at hmix
        linarith
      · push_cast
        linarith
      · norm_num
    · have htq : t = 2 * (t / 2) + 1 := by omega
      obtain ⟨g, hg0, hgM, hg2⟩ := lb_split (k := k) (m := 2) (q := t / 2) (r := 1) (9 / 32)
        (by norm_num) hlo' (by omega) (by norm_num) htq (A_ge2 _ (by omega)) (A_ge2 _ (by omega))
      have htR : (t:ℝ) = 2 * (t / 2 : ℕ) + 1 := by
        exact_mod_cast htq
      have hq0 : (0:ℝ) ≤ ((t / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      apply fin_lb g ((t:ℝ) * 2) hg0 hgM (mul_le_mul_of_nonneg_left hlog2 ht0)
      norm_num at hg2
      rw [htR]
      linarith

lemma lb_core {k t m : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm1 : 1 ≤ m) (hlo : 2 ^ m ≤ k)
    (hhi : k < 2 ^ (m + 1)) (hmt : m < 2 * t) :
    Real.sqrt ((t:ℝ) * Real.log k) / 2 ≤ M k t := by
  rcases lt_or_ge t m with htm | htm
  · exact lb_caseA hk ht hlo hhi htm hmt
  · rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hm3
    · norm_num at hlo hhi
      obtain rfl | rfl : k = 2 ∨ k = 3 := by omega
      · exact lb_k2 ht
      · exact lb_k3 ht
    · exact lb_m2 (by simpa using hlo) (by simpa using hhi) htm
    · exact lb_caseB hk hm3 hlo hhi htm

lemma lb_main {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (h : k < 4 ^ t) :
    Real.sqrt ((t:ℝ) * Real.log k) / 2 ≤ M k t := by
  rcases Nat.eq_or_lt_of_le hk with h1 | h1
  · subst h1
    simp only [Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero, zero_div]
    exact M_nonneg le_rfl
  · have hlo : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hhi : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have hm1 : 1 ≤ Nat.log 2 k := Nat.log_pos (by norm_num) h1
    have hmt : Nat.log 2 k < 2 * t := by
      have h2 : 2 ^ Nat.log 2 k < 2 ^ (2 * t) := by
        rw [pow_mul]
        exact lt_of_le_of_lt hlo (by simpa using h)
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
    exact lb_core hk ht hm1 hlo hhi hmt

end OMA.X_mo_157736

open OMA.X_mo_157736 OMA.S_mo_157736.RademacherRounds in
theorem OMA.solution : type_of% @OMA.S_mo_157736.main := by
  refine ⟨?_, M_two, M_superadd⟩
  intro k t hk ht
  have htR : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hs2 : Real.sqrt 2 ≤ 7 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, le_min (M_le_t hk) (M_le_sqrt hk ht)⟩
  · rcases lt_or_ge k (4 ^ t) with h | h
    · exact le_trans (min_le_left _ _) (lb_main hk ht h)
    · have h1 := lb_big h
      exact le_trans (min_le_right _ _) (by nlinarith)
  · intro hlog
    rcases lt_or_ge k (4 ^ t) with h | h
    · exact lb_main hk ht h
    · have h1 := lb_big h
      have h3 : (t:ℝ) * Real.log k ≤ (t:ℝ) * (2 * t) :=
        mul_le_mul_of_nonneg_left hlog (le_trans zero_le_one htR)
      have h4 : (t:ℝ) * Real.log k ≤ (7 / 4 * (t:ℝ)) ^ 2 := by nlinarith
      have h2 : Real.sqrt ((t:ℝ) * Real.log k) ≤ 7 / 4 * t :=
        Real.sqrt_le_iff.mpr ⟨by positivity, h4⟩
      linarith
