import OMAStatements.S_mo_334883

namespace OMA.S_mo_334883

lemma card_ne (m : ℕ) (a : Fin m) : Nat.card {x : Fin m // x ≠ a} = m - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp

def eqv0 (m : ℕ) : Placement 0 m ≃ Fin m where
  toFun g := g.val 0
  invFun x := ⟨fun _ => x, by intro i j h; have := i.2; have := j.2; omega⟩
  left_inv g := by
    apply Subtype.ext; funext i
    have : i = 0 := Fin.ext (by have := i.2; simp at this ⊢)
    subst this; rfl
  right_inv x := rfl

def eqvS (t m : ℕ) : Placement (t+1) m ≃ Σ f : Placement t m, {x : Fin m // x ≠ f.val 0} where
  toFun g := ⟨⟨Fin.tail g.val, fun i j hij => g.2 i.succ j.succ (by simp [hij])⟩,
    ⟨g.val 0, fun h => g.2 0 (Fin.succ 0) (by simp) (by rw [h]; rfl)⟩⟩
  invFun p := ⟨Fin.cons p.2.1 p.1.val, by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        have : j' = 0 := by ext; simp at hij; omega
        subst this
        simpa using p.2.2
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        simpa using p.1.2 i' j' (by simp at hij; omega)⟩
  left_inv g := by
    apply Subtype.ext
    simp
  right_inv p := by
    rcases p with ⟨⟨f, hf⟩, ⟨x, hx⟩⟩
    rfl

lemma card_placement (t m : ℕ) : Nat.card (Placement t m) = placementCount t m := by
  unfold placementCount
  induction t with
  | zero => rw [Nat.card_congr (eqv0 m)]; simp
  | succ t ih =>
    rw [Nat.card_congr (eqvS t m), Nat.card_sigma]
    simp only [card_ne, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ih]
    ring

lemma ws_eq {t m ℓ : ℕ} (a : Fin m → ℤ) (f : Placement t m) :
    weightedSum ℓ a f = ∑ j, profile ℓ f j * a j := by
  unfold weightedSum profile
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

lemma profile_sum {t m ℓ : ℕ} (f : Placement t m) :
    ∑ j, profile ℓ f j = ∑ i, weight t ℓ i := by
  unfold profile
  rw [Finset.sum_comm]
  simp

lemma restrict {t m q ℓ : ℕ} (h : m ≤ q) (a : Fin q → ℤ) (ha : IsRuler (t := t) ℓ a) :
    IsRuler (t := t) ℓ (a ∘ Fin.castLE h) := by
  refine ⟨fun x y hxy => ha.1 (Fin.le_iff_val_le_val.mpr hxy), ?_⟩
  intro f g hfg
  let emb : Placement t m → Placement t q := fun f =>
    ⟨Fin.castLE h ∘ f.val, fun i j hij heq => f.2 i j hij (Fin.castLE_injective h heq)⟩
  have : emb f = emb g := ha.2 hfg
  apply Subtype.ext; funext i
  exact Fin.castLE_injective h (congrFun (congrArg Subtype.val this) i)

lemma ruler_profile {t m ℓ : ℕ} (a : Fin m → ℤ) (ha : IsRuler (t := t) ℓ a) :
    Function.Injective (profile (t := t) (m := m) ℓ) := by
  intro f g h
  apply ha.2
  rw [ws_eq, ws_eq, h]

lemma digits_zero (B : ℤ) (hB : 0 < B) : ∀ (n : ℕ) (c : Fin n → ℤ), (∀ j, |c j| < B) →
    ∑ j, c j * B ^ (j : ℕ) = 0 → ∀ j, c j = 0 := by
  intro n
  induction n with
  | zero => intro c _ _ j; exact j.elim0
  | succ n ih =>
    intro c hc hs
    rw [Fin.sum_univ_succ] at hs
    have hS : ∑ j : Fin n, c j.succ * B ^ ((j.succ : Fin (n+1)) : ℕ)
        = B * ∑ j : Fin n, c j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]; congr 1; ext j; simp [Fin.val_succ, pow_succ]; ring
    rw [hS] at hs
    simp at hs
    have h0 : c 0 = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd _ (hc 0)
      exact ⟨-∑ j : Fin n, c j.succ * B ^ (j : ℕ), by linarith⟩
    rw [h0, zero_add] at hs
    have hs' : ∑ j : Fin n, c j.succ * B ^ (j : ℕ) = 0 := by
      rcases mul_eq_zero.mp hs with h | h
      · exact absurd h hB.ne'
      · exact h
    have := ih (fun j => c j.succ) (fun j => hc _) hs'
    intro j
    cases j using Fin.cases with
    | zero => exact h0
    | succ j => exact this j

lemma profile_bound {t m ℓ : ℕ} (f : Placement t m) (j : Fin m) :
    |profile ℓ f j| ≤ ((∑ i : Fin (t + 1), (weight t ℓ i).natAbs : ℕ) : ℤ) := by
  unfold profile
  calc |∑ i : Fin (t+1), (if f.val i = j then weight t ℓ i else 0)|
      ≤ ∑ i : Fin (t+1), |(if f.val i = j then weight t ℓ i else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (t+1), |weight t ℓ i| := by
        apply Finset.sum_le_sum; intro i _; split_ifs <;> simp
    _ = _ := by push_cast [Int.natCast_natAbs]; rfl

lemma pos_ruler {t m ℓ : ℕ} (hinj : Function.Injective (profile (t := t) (m := m) ℓ)) :
    IsRuler (t := t) ℓ (fun j : Fin m => ((separatingBase t ℓ ^ (j : ℕ) - 1 : ℕ) : ℤ)) := by
  set B := separatingBase t ℓ with hBdef
  have hBpos : 0 < B := by simp [hBdef, separatingBase]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    simp only
    exact_mod_cast Nat.sub_le_sub_right (Nat.pow_le_pow_right hBpos hxy) 1
  · intro f g h
    apply hinj
    rw [ws_eq, ws_eq] at h
    have hc : ∀ j : Fin m, ((B ^ (j : ℕ) - 1 : ℕ) : ℤ) = (B : ℤ) ^ (j : ℕ) - 1 := by
      intro j; rw [Nat.cast_sub (Nat.one_le_pow _ _ hBpos)]; push_cast; ring
    simp only [hc, mul_sub, mul_one, Finset.sum_sub_distrib, profile_sum] at h
    have h2 : ∑ j, (profile ℓ f j - profile ℓ g j) * (B : ℤ) ^ (j : ℕ) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]; linarith
    funext j
    have := digits_zero (B : ℤ) (by exact_mod_cast hBpos) m
      (fun j => profile ℓ f j - profile ℓ g j) (fun j => by
      have h1 := profile_bound (ℓ := ℓ) f j
      have h2 := profile_bound (ℓ := ℓ) g j
      have : (B : ℤ) = 2 * ((∑ i : Fin (t + 1), (weight t ℓ i).natAbs : ℕ) : ℤ) + 2 := by
        simp [hBdef, separatingBase]
      rw [this]
      calc |profile ℓ f j - profile ℓ g j| ≤ |profile ℓ f j| + |profile ℓ g j| := abs_sub _ _
        _ < _ := by linarith) h2 j
    linarith


end OMA.S_mo_334883

open OMA.S_mo_334883 in
theorem OMA.solution : type_of% @OMA.S_mo_334883.main := by
  intro t ℓ d _
  refine ⟨card_placement t, ?_⟩
  have hex : ∃ m, 0 < m ∧ d ≤ placementCount t m := by
    refine ⟨d + 2, by omega, ?_⟩
    unfold placementCount
    have : 1 ≤ (d + 2 - 1) ^ t := Nat.one_le_pow _ _ (by omega)
    nlinarith
  classical
  refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun q hq hd => Nat.find_min' hex ⟨hq, hd⟩⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨q, a, hq, hd, ha⟩
      exact ruler_profile _ (restrict (Nat.find_min' hex ⟨hq, hd⟩) a ha)
    · intro hinj
      exact ⟨_, _, (Nat.find_spec hex).1, (Nat.find_spec hex).2, pos_ruler hinj⟩
  · intro hinj
    set m := Nat.find hex with hm
    have hm0 : 0 < m := (Nat.find_spec hex).1
    set B := separatingBase t ℓ with hBdef
    have hBpos : 0 < B := by simp [hBdef, separatingBase]
    have hP : ∃ s, ∃ q, 0 < q ∧ d ≤ placementCount t q ∧ HasRulerInSpan t ℓ q s := by
      refine ⟨B ^ (m - 1) - 1, m, hm0, (Nat.find_spec hex).2, ?_⟩
      refine ⟨fun j => ⟨B ^ (j : ℕ) - 1, ?_⟩, ?_⟩
      · have := Nat.pow_le_pow_right hBpos (show (j : ℕ) ≤ m - 1 by omega)
        have := Nat.one_le_pow (j : ℕ) B hBpos
        omega
      · exact pos_ruler hinj
    refine ⟨Nat.find hP, ?_, ?_, ?_⟩
    · refine Nat.find_min' hP ⟨m, hm0, (Nat.find_spec hex).2, ?_⟩
      refine ⟨fun j => ⟨B ^ (j : ℕ) - 1, ?_⟩, ?_⟩
      · have := Nat.pow_le_pow_right hBpos (show (j : ℕ) ≤ m - 1 by omega)
        have := Nat.one_le_pow (j : ℕ) B hBpos
        omega
      · exact pos_ruler hinj
    · obtain ⟨q, hq, hd, a, ha⟩ := Nat.find_spec hP
      have hmq : m ≤ q := Nat.find_min' hex ⟨hq, hd⟩
      exact ⟨a ∘ Fin.castLE hmq, restrict hmq _ ha⟩
    · intro q s' hq hd hs
      exact Nat.find_min' hP ⟨q, hq, hd, hs⟩
