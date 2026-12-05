import OMAStatements.S_mo_334883
import Mathlib

open OMA.S_mo_334883

namespace Aux334883

lemma wsum_eq {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) (f : Placement t m) :
    weightedSum ℓ a f = ∑ j : Fin m, profile ℓ f j * a j := by
  unfold weightedSum profile
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_mul]

lemma profile_sum {t m : ℕ} (ℓ : ℕ) (f : Placement t m) :
    ∑ j : Fin m, profile ℓ f j = ∑ i : Fin (t + 1), weight t ℓ i := by
  unfold profile
  rw [Finset.sum_comm]
  simp

lemma profile_bound {t m : ℕ} (ℓ : ℕ) (f : Placement t m) (j : Fin m) :
    |profile ℓ f j| ≤ ∑ i : Fin (t + 1), |weight t ℓ i| := by
  unfold profile
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs
  · exact le_rfl
  · simp

lemma base_cast (t ℓ : ℕ) :
    ((separatingBase t ℓ : ℕ) : ℤ) = 2 * (∑ i : Fin (t + 1), |weight t ℓ i|) + 2 := by
  unfold separatingBase
  first | (push_cast; done) | (push_cast; rfl) | (push_cast; simp) | simp

lemma profile_inj_of_ruler {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) (h : IsRuler (t := t) ℓ a) :
    Function.Injective (profile (t := t) (m := m) ℓ) := by
  obtain ⟨_, hinj⟩ := h
  intro f g hfg
  apply hinj
  rw [wsum_eq, wsum_eq, hfg]

def emb {t m q : ℕ} (hmq : m ≤ q) (f : Placement t m) : Placement t q :=
  ⟨fun i => Fin.castLE hmq (f.val i),
    fun i j hij h => f.property i j hij (Fin.castLE_injective hmq h)⟩

lemma ruler_restrict {t m q : ℕ} (ℓ : ℕ) (hmq : m ≤ q) (a : Fin q → ℤ)
    (h : IsRuler (t := t) ℓ a) :
    IsRuler (t := t) ℓ (fun j : Fin m => a (Fin.castLE hmq j)) := by
  obtain ⟨hm, hinj⟩ := h
  unfold IsRuler
  refine ⟨fun x y hxy => hm (show Fin.castLE hmq x ≤ Fin.castLE hmq y from hxy), ?_⟩
  intro f g hfg
  have h1 : weightedSum ℓ a (emb hmq f) = weightedSum ℓ a (emb hmq g) := hfg
  have h2 := hinj h1
  apply Subtype.ext
  funext i
  have h3 := congrFun (congrArg Subtype.val h2) i
  exact Fin.castLE_injective hmq h3

lemma card_ne {m : ℕ} (c : Fin m) : Nat.card {x : Fin m // x ≠ c} = m - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne']
  simp

lemma snoc_ok {t m : ℕ} (f : Placement t m) (x : Fin m) (hx : x ≠ f.val (Fin.last t)) :
    ∀ i j : Fin (t + 1 + 1), j.val = i.val + 1 →
      (Fin.snoc (α := fun _ => Fin m) f.val x : Fin (t + 1 + 1) → Fin m) i ≠
        (Fin.snoc (α := fun _ => Fin m) f.val x : Fin (t + 1 + 1) → Fin m) j := by
  intro i j hij
  have hi : i.val < t + 1 := by have := j.isLt; omega
  obtain ⟨i', rfl⟩ : ∃ i' : Fin (t + 1), i = Fin.castSucc i' := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact f.property i' j' hij
  · rw [Fin.snoc_castSucc, Fin.snoc_last]
    have hi' : i' = Fin.last t := by
      apply Fin.ext
      have h1 : (Fin.last (t + 1)).val = t + 1 := rfl
      have h2 : (Fin.castSucc i').val = i'.val := rfl
      show i'.val = t
      omega
    subst hi'
    exact fun h => hx h.symm

noncomputable def stepEquiv (t m : ℕ) :
    (Σ f : Placement t m, {x : Fin m // x ≠ f.val (Fin.last t)}) ≃ Placement (t + 1) m :=
  Equiv.ofBijective
    (fun s => ⟨Fin.snoc (α := fun _ => Fin m) s.1.val s.2.val, snoc_ok s.1 s.2.val s.2.property⟩)
    (by
      constructor
      · rintro ⟨f, x, hx⟩ ⟨f', x', hx'⟩ h
        have h0 : (Fin.snoc (α := fun _ => Fin m) f.val x : Fin (t + 1 + 1) → Fin m) =
            Fin.snoc (α := fun _ => Fin m) f'.val x' := congrArg Subtype.val h
        have h1 : f.val = f'.val := by
          funext i
          have := congrFun h0 (Fin.castSucc i)
          rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
        have h2 : x = x' := by
          have := congrFun h0 (Fin.last _)
          rwa [Fin.snoc_last, Fin.snoc_last] at this
        have h3 : f = f' := Subtype.ext h1
        subst h3
        subst h2
        rfl
      · intro g
        refine ⟨⟨⟨Fin.init (α := fun _ => Fin m) g.val,
          fun i j hij => g.property (Fin.castSucc i) (Fin.castSucc j) hij⟩,
          ⟨g.val (Fin.last _), fun h =>
            g.property (Fin.castSucc (Fin.last t)) (Fin.last (t + 1)) rfl h.symm⟩⟩, ?_⟩
        apply Subtype.ext
        exact Fin.snoc_init_self g.val)

lemma card_placement (t m : ℕ) : Nat.card (Placement t m) = m * (m - 1) ^ t := by
  induction t with
  | zero =>
    have e : Placement 0 m ≃ Fin m :=
      { toFun := fun f => f.val 0
        invFun := fun x => ⟨fun _ => x, fun i j hij => by
          exfalso
          have := j.isLt
          have := i.isLt
          omega⟩
        left_inv := fun f => by
          apply Subtype.ext
          funext i
          have hi : i = 0 := Fin.ext (by have := i.isLt; show i.val = 0; omega)
          rw [hi]
        right_inv := fun x => rfl }
    rw [Nat.card_congr e]
    simp
  | succ t ih =>
    haveI : Fintype (Placement t m) := Fintype.ofFinite _
    rw [← Nat.card_congr (stepEquiv t m), Nat.card_sigma]
    simp only [card_ne, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ih, pow_succ]
    ring

lemma base_unique (B W : ℤ) (hB : 2 * W < B) : ∀ (n : ℕ) (c : Fin n → ℤ),
    (∀ j, |c j| ≤ 2 * W) → ∑ j : Fin n, c j * B ^ (j : ℕ) = 0 → ∀ j, c j = 0 := by
  intro n
  induction n with
  | zero =>
    intro c _ _ j
    exact j.elim0
  | succ n ih =>
    intro c hc hs
    rw [Fin.sum_univ_succ] at hs
    have hS : ∑ j : Fin n, c j.succ * B ^ ((j.succ : Fin (n + 1)) : ℕ) =
        B * ∑ j : Fin n, c j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hS] at hs
    simp only [Fin.val_zero, pow_zero, mul_one] at hs
    have h0 := hc 0
    have hS0 : ∑ j : Fin n, c j.succ * B ^ (j : ℕ) = 0 := by
      by_contra hne
      have h1 : 1 ≤ |∑ j : Fin n, c j.succ * B ^ (j : ℕ)| := Int.one_le_abs hne
      have hW : 0 ≤ W := by
        have := abs_nonneg (c 0)
        linarith
      have hBpos : 0 < B := by linarith
      have h2 : |c 0| = B * |∑ j : Fin n, c j.succ * B ^ (j : ℕ)| := by
        have h4 : c 0 = -(B * ∑ j : Fin n, c j.succ * B ^ (j : ℕ)) := by linarith
        rw [h4, abs_neg, abs_mul, abs_of_pos hBpos]
      have h5 := mul_le_mul_of_nonneg_left h1 hBpos.le
      linarith
    have hc0 : c 0 = 0 := by
      rw [hS0] at hs
      linarith
    intro j
    refine Fin.cases hc0 (fun i => ?_) j
    exact ih (fun j => c j.succ) (fun j => hc j.succ) hS0 i

lemma ruler_span {t m : ℕ} (ℓ : ℕ) (hm : 0 < m)
    (hinj : Function.Injective (profile (t := t) (m := m) ℓ)) :
    HasRulerInSpan t ℓ m (separatingBase t ℓ ^ (m - 1) - 1) := by
  have hW0 := base_cast t ℓ
  have hB20 : 2 ≤ separatingBase t ℓ := by
    unfold separatingBase
    omega
  obtain ⟨B, hBdef⟩ : ∃ B, B = separatingBase t ℓ := ⟨_, rfl⟩
  rw [← hBdef] at hW0 hB20 ⊢
  have hpos : ∀ k, 1 ≤ B ^ k := fun k => Nat.one_le_pow _ _ (by omega)
  have hbound : ∀ j : Fin m, B ^ j.val - 1 < B ^ (m - 1) - 1 + 1 := by
    intro j
    have h1 : B ^ j.val ≤ B ^ (m - 1) :=
      Nat.pow_le_pow_right (by omega) (by have := j.isLt; omega)
    have := hpos j.val
    have := hpos (m - 1)
    omega
  have hcast : ∀ j : Fin m, (((B ^ j.val - 1 : ℕ)) : ℤ) = (B : ℤ) ^ j.val - 1 := by
    intro j
    rw [Nat.cast_sub (hpos j.val)]
    simp
  unfold HasRulerInSpan IsRuler
  refine ⟨fun j => ⟨B ^ j.val - 1, hbound j⟩, ?_, ?_⟩
  · intro x y hxy
    have h1 : B ^ x.val ≤ B ^ y.val := Nat.pow_le_pow_right (by omega) (Fin.le_def.mp hxy)
    show ((B ^ x.val - 1 : ℕ) : ℤ) ≤ ((B ^ y.val - 1 : ℕ) : ℤ)
    have := hpos x.val
    omega
  · intro f g hfg
    have hw : ∀ h : Placement t m,
        weightedSum ℓ (fun i : Fin m =>
          (((⟨B ^ i.val - 1, hbound i⟩ : Fin (B ^ (m - 1) - 1 + 1)).val : ℕ) : ℤ)) h =
          ∑ j : Fin m, profile ℓ h j * ((B : ℤ) ^ (j : ℕ) - 1) := fun h =>
      (wsum_eq ℓ _ h).trans (Finset.sum_congr rfl fun j _ => by rw [← hcast j])
    have hf := (hw f).symm.trans (hfg.trans (hw g))
    have hbd : ∀ j, |profile ℓ f j - profile ℓ g j| ≤
        2 * ∑ i : Fin (t + 1), |weight t ℓ i| := by
      intro j
      have h1 := profile_bound ℓ f j
      have h2 := profile_bound ℓ g j
      have := abs_sub (profile ℓ f j) (profile ℓ g j)
      linarith
    have hsum : ∑ j : Fin m, (profile ℓ f j - profile ℓ g j) * (B : ℤ) ^ (j : ℕ) = 0 := by
      have e1 := profile_sum ℓ f
      have e2 := profile_sum ℓ g
      simp only [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib] at hf ⊢
      linarith
    apply hinj
    funext j
    have h := base_unique (B : ℤ) (∑ i : Fin (t + 1), |weight t ℓ i|)
      (by rw [hW0]; linarith) m (fun j => profile ℓ f j - profile ℓ g j) hbd hsum j
    exact sub_eq_zero.mp h

end Aux334883

theorem OMA.solution : type_of% @OMA.S_mo_334883.main := by
  intro t ℓ d _
  refine ⟨fun m => Aux334883.card_placement t m, ?_⟩
  have hex : ∃ m : ℕ, 0 < m ∧ d ≤ placementCount t m := by
    refine ⟨d + 2, by omega, ?_⟩
    unfold placementCount
    have h1 : 1 ≤ (d + 2 - 1) ^ t := Nat.one_le_pow _ _ (by omega)
    calc d ≤ (d + 2) * 1 := by omega
      _ ≤ (d + 2) * (d + 2 - 1) ^ t := Nat.mul_le_mul_left _ h1
  classical
  obtain ⟨m, ⟨hm0, hmd⟩, hmin⟩ : ∃ m, (0 < m ∧ d ≤ placementCount t m) ∧
      ∀ q, 0 < q → d ≤ placementCount t q → m ≤ q :=
    ⟨Nat.find hex, Nat.find_spec hex, fun q h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
  refine ⟨m, ?_, ?_, ?_⟩
  · unfold LeastMarkCount
    exact ⟨hm0, hmd, hmin⟩
  · constructor
    · rintro ⟨q, a, hq, hqd, hr⟩
      exact Aux334883.profile_inj_of_ruler ℓ _
        (Aux334883.ruler_restrict ℓ (hmin q hq hqd) a hr)
    · intro hinj
      have h := Aux334883.ruler_span ℓ hm0 hinj
      unfold HasRulerInSpan at h
      obtain ⟨a, ha⟩ := h
      exact ⟨m, fun i => ((a i).val : ℤ), hm0, hmd, ha⟩
  · intro hinj
    have h0 := Aux334883.ruler_span ℓ hm0 hinj
    have hex2 : ∃ s, HasRulerInSpan t ℓ m s := ⟨_, h0⟩
    refine ⟨Nat.find hex2, Nat.find_min' hex2 h0, Nat.find_spec hex2, ?_⟩
    intro q s' hq hqd hr
    apply Nat.find_min' hex2
    unfold HasRulerInSpan at hr ⊢
    obtain ⟨a, ha⟩ := hr
    exact ⟨fun j => a (Fin.castLE (hmin q hq hqd) j),
      Aux334883.ruler_restrict ℓ (hmin q hq hqd) (fun i => ((a i).val : ℤ)) ha⟩
