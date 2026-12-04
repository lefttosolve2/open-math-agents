import OMAStatements.S_mo_334883

namespace OMA.X_mo_334883
open OMA.S_mo_334883

theorem ws_eq {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) (f : Placement t m) :
    weightedSum ℓ a f = ∑ j, profile ℓ f j * a j := by
  unfold weightedSum profile
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem prof_sum {t m : ℕ} (ℓ : ℕ) (f : Placement t m) :
    ∑ j, profile ℓ f j = ∑ i, weight t ℓ i := by
  unfold profile
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq]
  simp

theorem prof_bound {t m : ℕ} (ℓ : ℕ) (f : Placement t m) (j : Fin m) :
    |profile ℓ f j| ≤ ∑ i, |weight t ℓ i| := by
  unfold profile
  calc |∑ i, (if f.val i = j then weight t ℓ i else 0)|
      ≤ ∑ i, |(if f.val i = j then weight t ℓ i else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |weight t ℓ i| := Finset.sum_le_sum (fun i _ => by split_ifs <;> simp)

theorem posn (B W : ℤ) (hB : 2 * W < B) : ∀ (m : ℕ) (p q : Fin m → ℤ),
    (∀ j, |p j| ≤ W) → (∀ j, |q j| ≤ W) →
    ∑ j, p j * B ^ (j : ℕ) = ∑ j, q j * B ^ (j : ℕ) → p = q := by
  intro m
  induction m with
  | zero => intro p q _ _ _; funext j; exact j.elim0
  | succ m ih =>
    intro p q hp hq h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have e1 : ∑ j : Fin m, p j.succ * (B ^ (j : ℕ) * B) = (∑ j : Fin m, p j.succ * B ^ (j : ℕ)) * B := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    have e2 : ∑ j : Fin m, q j.succ * (B ^ (j : ℕ) * B) = (∑ j : Fin m, q j.succ * B ^ (j : ℕ)) * B := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    rw [e1, e2] at h
    set P := ∑ j : Fin m, p j.succ * B ^ (j : ℕ)
    set Q := ∑ j : Fin m, q j.succ * B ^ (j : ℕ)
    have hp0 := hp 0
    have hq0 := hq 0
    have hW : 0 ≤ W := le_trans (abs_nonneg _) hp0
    have hd : |p 0 - q 0| ≤ 2 * W := by
      calc |p 0 - q 0| ≤ |p 0| + |q 0| := abs_sub _ _
        _ ≤ 2 * W := by linarith
    have hPQ : P = Q := by
      by_contra hne
      have hne' : Q - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have e : p 0 - q 0 = B * (Q - P) := by linarith
      have h1 : 1 ≤ |Q - P| := Int.one_le_abs hne'
      have h2 : |p 0 - q 0| = B * |Q - P| := by
        rw [e, abs_mul, abs_of_pos (by linarith : (0:ℤ) < B)]
      nlinarith
    have h0 : p 0 = q 0 := by rw [hPQ] at h; linarith
    have htail := ih (fun j => p j.succ) (fun j => q j.succ) (fun j => hp _) (fun j => hq _) hPQ
    funext j
    refine Fin.cases h0 (fun j => ?_) j
    exact congrFun htail j

theorem card_place (m : ℕ) : ∀ t, Nat.card (Placement t m) = m * (m - 1) ^ t := by
  intro t
  induction t with
  | zero =>
    have hall : ∀ f : Fin (0 + 1) → Fin m, ∀ i j : Fin (0 + 1), j.val = i.val + 1 → f i ≠ f j := by
      intro f i j h; exfalso; have := i.isLt; have := j.isLt; omega
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card,
      Fintype.card_fun]
    simp
  | succ t ih =>
    let e : Placement (t + 1) m ≃ Σ f : Placement t m, {c : Fin m // c ≠ f.1 (Fin.last t)} :=
      { toFun := fun g => ⟨⟨fun i => g.1 i.castSucc, fun i j h => g.2 _ _ (by simp [h])⟩,
          ⟨g.1 (Fin.last (t + 1)), fun hc => g.2 (Fin.last t).castSucc (Fin.last (t + 1))
            (by simp) hc.symm⟩⟩
        invFun := fun fc => ⟨Fin.snoc fc.1.1 fc.2.1, by
          intro i j h
          rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · have hi : i.val < t + 1 := by simp at h; omega
            have hi' : i = (⟨i.val, hi⟩ : Fin (t + 1)).castSucc := rfl
            rw [hi', Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact fc.1.2 _ _ (by simp at h ⊢; omega)
          · have hi : i = (Fin.last t).castSucc := by
              ext; simp at h ⊢; omega
            rw [hi, Fin.snoc_castSucc, Fin.snoc_last]
            exact fun h' => fc.2.2 h'.symm⟩
        left_inv := by
          intro g
          apply Subtype.ext
          simp only
          exact Fin.snoc_init_self g.1
        right_inv := by
          rintro ⟨f, c⟩
          apply Sigma.subtype_ext
          · apply Subtype.ext; funext i; simp only [Fin.snoc_castSucc]
          · simp only [Fin.snoc_last] }
    rw [Nat.card_congr e, Nat.card_sigma]
    have hfib : ∀ f : Placement t m, Nat.card {c : Fin m // c ≠ f.1 (Fin.last t)} = m - 1 := by
      intro f
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ih, smul_eq_mul, pow_succ]
    ring


theorem base_eq (t ℓ : ℕ) :
    ((separatingBase t ℓ : ℕ) : ℤ) = 2 * (∑ i, |weight t ℓ i|) + 2 := by
  unfold separatingBase; push_cast [Int.natCast_natAbs]; rfl

theorem ruler_of_inj (t ℓ m : ℕ) (hinj : Function.Injective (profile (t := t) (m := m) ℓ)) :
    IsRuler (t := t) ℓ (fun j : Fin m => ((separatingBase t ℓ : ℕ) : ℤ) ^ (j : ℕ) - 1) := by
  set B : ℤ := ((separatingBase t ℓ : ℕ) : ℤ) with hBdef
  set W : ℤ := ∑ i, |weight t ℓ i| with hWdef
  have hB : B = 2 * W + 2 := base_eq t ℓ
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hB1 : 1 ≤ B := by linarith
  refine ⟨?_, ?_⟩
  · intro j k hjk
    show B ^ (j : ℕ) - 1 ≤ B ^ (k : ℕ) - 1
    have := pow_le_pow_right₀ hB1 (show (j : ℕ) ≤ k from hjk)
    linarith
  · intro f g hfg
    rw [ws_eq, ws_eq] at hfg
    have e : ∀ h : Placement t m, ∑ j, profile ℓ h j * (B ^ (j : ℕ) - 1) =
        ∑ j, profile ℓ h j * B ^ (j : ℕ) - ∑ i, weight t ℓ i := by
      intro h
      rw [← prof_sum ℓ h, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [e, e] at hfg
    have h2 : ∑ j, profile ℓ f j * B ^ (j : ℕ) = ∑ j, profile ℓ g j * B ^ (j : ℕ) := by linarith
    exact hinj (posn B W (by linarith) m _ _ (prof_bound ℓ f) (prof_bound ℓ g) h2)

def emb {t m q : ℕ} (h : m ≤ q) (f : Placement t m) : Placement t q :=
  ⟨fun i => Fin.castLE h (f.1 i), fun i j hij e => f.2 i j hij (Fin.castLE_injective h e)⟩

theorem emb_inj {t m q : ℕ} (h : m ≤ q) : Function.Injective (emb (t := t) h) := by
  intro f g e
  apply Subtype.ext; funext i
  exact Fin.castLE_injective h (congrFun (congrArg Subtype.val e) i)

end OMA.X_mo_334883

open OMA.X_mo_334883 OMA.S_mo_334883 in
theorem OMA.solution : type_of% @OMA.S_mo_334883.main := by
  intro t ℓ d hℓ
  refine ⟨fun m => card_place m t, ?_⟩
  have hex : ∃ q, 0 < q ∧ d ≤ placementCount t q := by
    refine ⟨d + 1, by omega, ?_⟩
    unfold placementCount
    simp only [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · omega
    · calc d ≤ d + 1 := by omega
        _ ≤ (d + 1) * d ^ t := Nat.le_mul_of_pos_right _ (pow_pos hd t)
  classical
  set m := Nat.find hex with hmdef
  have hLeast : LeastMarkCount t d m :=
    ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun q hq hdq => Nat.find_min' hex ⟨hq, hdq⟩⟩
  refine ⟨m, hLeast, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨q, a, hq, hdq, -, hinja⟩
    have hmq : m ≤ q := hLeast.2.2 q hq hdq
    intro f g hfg
    apply emb_inj hmq
    apply hinja
    have e : ∀ h : Placement t m, weightedSum ℓ a (emb hmq h) =
        ∑ j, profile ℓ h j * a (Fin.castLE hmq j) := fun h => ws_eq ℓ (fun j => a (Fin.castLE hmq j)) h
    rw [e, e, hfg]
  · intro hinj
    exact ⟨m, _, hLeast.1, hLeast.2.1, ruler_of_inj t ℓ m hinj⟩
  · intro hinj
    set B := separatingBase t ℓ with hBdef
    have hB1 : 1 ≤ B := by unfold B separatingBase; omega
    have hex2 : ∃ s, HasRulerInSpan t ℓ m s := by
      refine ⟨B ^ (m - 1) - 1, fun j => ⟨B ^ (j : ℕ) - 1, ?_⟩, ?_⟩
      · have h1 : B ^ (j : ℕ) ≤ B ^ (m - 1) := Nat.pow_le_pow_right hB1 (by omega)
        have h2 : 1 ≤ B ^ (j : ℕ) := Nat.one_le_pow _ _ hB1
        omega
      · have hr := ruler_of_inj t ℓ m hinj
        convert hr using 2 with j
        have h2 : 1 ≤ B ^ (j : ℕ) := Nat.one_le_pow _ _ hB1
        simp only
        push_cast [Nat.cast_sub h2]
        rfl
    refine ⟨Nat.find hex2, ?_, Nat.find_spec hex2, ?_⟩
    · apply Nat.find_min' hex2
      refine ⟨fun j => ⟨B ^ (j : ℕ) - 1, ?_⟩, ?_⟩
      · have h1 : B ^ (j : ℕ) ≤ B ^ (m - 1) := Nat.pow_le_pow_right hB1 (by omega)
        have h2 : 1 ≤ B ^ (j : ℕ) := Nat.one_le_pow _ _ hB1
        omega
      · have hr := ruler_of_inj t ℓ m hinj
        convert hr using 2 with j
        have h2 : 1 ≤ B ^ (j : ℕ) := Nat.one_le_pow _ _ hB1
        simp only
        push_cast [Nat.cast_sub h2]
        rfl
    · intro q s' hq hdq hs'
      have hmq : m ≤ q := hLeast.2.2 q hq hdq
      apply Nat.find_min' hex2
      obtain ⟨a, hmono, hinja⟩ := hs'
      refine ⟨fun j => a (Fin.castLE hmq j), ?_, ?_⟩
      · intro j k hjk
        exact hmono (show (Fin.castLE hmq j : ℕ) ≤ Fin.castLE hmq k from hjk)
      · intro f g hfg
        exact emb_inj hmq (hinja hfg)
