import OMAStatements.S_oeis_a378944

namespace OMA.X_oeis_a378944

open OMA.S_oeis_a378944 Equiv Set Function

abbrev Row (m : ℕ) := Fin (2 * m)
abbrev Wire (m : ℕ) := Equiv.Perm (Row m) × Equiv.Perm (Row m)

def goodWire {m : ℕ} (p : Wire m) : Prop :=
  NoncrossingInvolution p.1 ∧ NoncrossingInvolution p.2 ∧
    (∀ i, p.1 i ≠ i) ∧
    {i | p.2 i = i}.ncard = 2 ∧
    (∀ i j, p.2 i = i → ¬ Between i.val j.val (p.2 j).val) ∧
    ∀ i j, Relation.ReflTransGen (fun a b => p.1 a = b ∨ p.2 a = b) i j

def point (m : ℕ) (i : ℕ) (hi : i < 2 * m) : Row m := ⟨i, hi⟩

def first (m : ℕ) (hm : 0 < m) : Row m := ⟨0, by omega⟩

def last (m : ℕ) (hm : 0 < m) : Row m := ⟨2 * m - 1, by omega⟩

def stepMate (m d : ℕ) (i : Row m) : Row m :=
  if hf : i.val % 2 = d ∧ i.val + 1 < 2 * m then ⟨i.val + 1, hf.2⟩
  else if hb : 0 < i.val ∧ (i.val - 1) % 2 = d then ⟨i.val - 1, by omega⟩
  else i

lemma stepMate_succ {m d i : ℕ} (h : i + 1 < 2 * m) (hd : i % 2 = d) :
    stepMate m d (point m i (by omega)) = point m (i + 1) h := by
  exact dif_pos ⟨hd, h⟩

lemma stepMate_pred {m d i : ℕ} (h : i + 1 < 2 * m) (hd : i % 2 = d) :
    stepMate m d (point m (i + 1) h) = point m i (by omega) := by
  have hn : ¬ ((i + 1) % 2 = d ∧ i + 1 + 1 < 2 * m) := by omega
  have hn' : ¬ ((point m (i + 1) h).val % 2 = d ∧ (point m (i + 1) h).val + 1 < 2 * m) := hn
  have hp : 0 < (point m (i + 1) h).val ∧ ((point m (i + 1) h).val - 1) % 2 = d :=
    show 0 < i + 1 ∧ (i + 1 - 1) % 2 = d by omega
  rw [stepMate, dif_neg hn', dif_pos hp]
  exact Fin.ext (by simp [point])

lemma stepMate_invol (m d : ℕ) : Involutive (stepMate m d) := by
  intro i
  by_cases hf : i.val % 2 = d ∧ i.val + 1 < 2 * m
  · have h := stepMate_succ hf.2 hf.1
    change stepMate m d i = _ at h
    rw [h]
    exact stepMate_pred hf.2 hf.1
  · by_cases hb : 0 < i.val ∧ (i.val - 1) % 2 = d
    · have hi : (i.val - 1) + 1 < 2 * m := by have := i.isLt; omega
      have hh : stepMate m d i = point m (i.val - 1) (by have := i.isLt; omega) := by
        rw [stepMate, dif_neg hf, dif_pos hb]
        rfl
      rw [hh, stepMate_succ hi hb.2]
      exact Fin.ext (show i.val - 1 + 1 = i.val by omega)
    · have hh : stepMate m d i = i := by rw [stepMate, dif_neg hf, dif_neg hb]
      rw [hh, hh]

def mate (m d : ℕ) : Equiv.Perm (Row m) where
  toFun := stepMate m d
  invFun := stepMate m d
  left_inv := stepMate_invol m d
  right_inv := stepMate_invol m d

lemma mate_invol (m d : ℕ) : Involutive (mate m d) := stepMate_invol m d

lemma mate_succ {m d i : ℕ} (h : i + 1 < 2 * m) (hd : i % 2 = d) :
    mate m d (point m i (by omega)) = point m (i + 1) h := stepMate_succ h hd

lemma mate_pred {m d i : ℕ} (h : i + 1 < 2 * m) (hd : i % 2 = d) :
    mate m d (point m (i + 1) h) = point m i (by omega) := stepMate_pred h hd

lemma mate_fixed_iff {m d : ℕ} (i : Row m) :
    mate m d i = i ↔ ¬ (i.val % 2 = d ∧ i.val + 1 < 2 * m) ∧
      ¬ (0 < i.val ∧ (i.val - 1) % 2 = d) := by
  change stepMate m d i = i ↔ _
  unfold stepMate
  split_ifs with hf hb
  · have he : (⟨i.val + 1, hf.2⟩ : Row m) ≠ i := by
      intro h
      have hh : i.val + 1 = i.val := congrArg Fin.val h
      omega
    simp [hf, he]
  · have he : (⟨i.val - 1, by have := i.isLt; omega⟩ : Row m) ≠ i := by
      intro h
      have hh : i.val - 1 = i.val := congrArg Fin.val h
      omega
    simp [hf, hb, he]
  · simp [hf, hb]

lemma mate_even_ne {m : ℕ} (i : Row m) : mate m 0 i ≠ i := by
  rw [ne_eq, mate_fixed_iff]
  have := i.isLt
  omega

lemma mate_odd_fixed {m : ℕ} (hm : 0 < m) (i : Row m) :
    mate m 1 i = i ↔ i = first m hm ∨ i = last m hm := by
  rw [mate_fixed_iff, Fin.ext_iff, Fin.ext_iff]
  have := i.isLt
  change _ ↔ i.val = 0 ∨ i.val = 2 * m - 1
  omega

lemma mate_edge {m d : ℕ} (i : Row m) :
    mate m d i = i ∨
      (i.val % 2 = d ∧ (mate m d i).val = i.val + 1) ∨
      ((mate m d i).val % 2 = d ∧ i.val = (mate m d i).val + 1) := by
  change stepMate m d i = i ∨
    (i.val % 2 = d ∧ (stepMate m d i).val = i.val + 1) ∨
    ((stepMate m d i).val % 2 = d ∧ i.val = (stepMate m d i).val + 1)
  unfold stepMate
  split_ifs with hf hb
  · exact Or.inr (Or.inl ⟨hf.1, rfl⟩)
  · exact Or.inr (Or.inr ⟨hb.2, show i.val = i.val - 1 + 1 by omega⟩)
  · exact Or.inl rfl

def conjugate {m : ℕ} (u : Equiv.Perm (Row m)) (d : ℕ) : Equiv.Perm (Row m) :=
  u * mate m d * u⁻¹

lemma conjugate_apply {m : ℕ} (u : Equiv.Perm (Row m)) (d : ℕ) (i : Row m) :
    conjugate u d (u i) = u (mate m d i) := by
  simp [conjugate, Equiv.Perm.mul_apply]

def pairs {m : ℕ} (u : Equiv.Perm (Row m)) : Wire m :=
  (conjugate u 0, conjugate u 1)

lemma conj_invol {m : ℕ} (u : Equiv.Perm (Row m)) (d : ℕ) :
    Involutive (conjugate u d) := by
  intro i
  obtain ⟨j, rfl⟩ := u.surjective i
  rw [conjugate_apply, conjugate_apply, mate_invol]

lemma opposite_partner {m : ℕ} (p : Wire m)
    (he : Involutive p.1) (ho : Involutive p.2) (a : Row m) (ha : p.2 a = a) :
    ∀ z : ℤ, p.2 (((p.1 * p.2) ^ z) a) = ((p.1 * p.2) ^ (-z)) a := by
  let g := p.1 * p.2
  have he' : p.1⁻¹ = p.1 := by
    apply Equiv.ext
    intro i
    exact (p.1.symm_apply_eq.mpr (he i).symm)
  have ho' : p.2⁻¹ = p.2 := by
    apply Equiv.ext
    intro i
    exact (p.2.symm_apply_eq.mpr (ho i).symm)
  have hc : p.2 * g * p.2⁻¹ = g⁻¹ := by
    have h : p.2 * p.2⁻¹ = 1 := mul_inv_cancel _
    unfold g
    simp [mul_inv_rev, he', ho', ← h, mul_assoc]
  intro z
  have hc' : p.2 * g ^ z * p.2⁻¹ = g ^ (-z) := by
    rw [← conj_zpow, hc, inv_zpow, zpow_neg]
  have h := congrArg (fun f : Equiv.Perm (Row m) => f a) hc'
  simpa only [Equiv.Perm.mul_apply, ho', ha] using h

lemma even_partner {m : ℕ} (p : Wire m) (he : Involutive p.1) (ho : Involutive p.2)
    (a : Row m) (ha : p.2 a = a) (z : ℤ) :
    p.1 (((p.1 * p.2) ^ z) a) = ((p.1 * p.2) ^ (1 - z)) a := by
  have h := opposite_partner p he ho a ha z
  rw [sub_eq_add_neg, zpow_add, zpow_one, Equiv.Perm.mul_apply, ← h, Equiv.Perm.mul_apply, ho]

lemma cycle_on_univ {m : ℕ} (p : Wire m) (hp : goodWire p)
    (a : Row m) (ha : p.2 a = a) : (p.1 * p.2).IsCycleOn (univ : Set (Row m)) := by
  have h (x : Row m) : (p.1 * p.2).SameCycle a x := by
    let g := p.1 * p.2
    have hpath := hp.2.2.2.2.2 a x
    induction hpath with
    | refl => exact Equiv.Perm.SameCycle.rfl
    | tail _ step ih =>
      obtain ⟨z, hz⟩ := ih
      rcases step with heq | hoq
      · exact ⟨1 - z, by rw [← even_partner p hp.1.1 hp.2.1.1 a ha, hz, heq]⟩
      · exact ⟨-z, by rw [← opposite_partner p hp.1.1 hp.2.1.1 a ha, hz, hoq]⟩
  exact ⟨(p.1 * p.2).bijective.bijOn_univ, fun x _ y _ => (h x).symm.trans (h y)⟩

def zig {m : ℕ} (i : Row m) : ℤ :=
  if i.val % 2 = 0 then -(i.val / 2 : ℕ) else (i.val / 2 : ℕ) + 1

lemma zig_range {m : ℕ} (i : Row m) :
    -(m : ℤ) + 1 ≤ zig i ∧ zig i ≤ (m : ℤ) := by
  have := i.isLt
  unfold zig
  split_ifs <;> constructor <;> omega

lemma zig_inj {m : ℕ} : Injective (@zig m) := by
  intro i j h
  apply Fin.ext
  unfold zig at h
  split_ifs at h <;> omega

lemma zig_succ {m i : ℕ} (hi : i + 1 < 2 * m) :
    zig (point m (i + 1) hi) =
      if i % 2 = 0 then 1 - zig (point m i (by omega)) else -zig (point m i (by omega)) := by
  simp only [zig, point]
  split_ifs <;> omega

lemma zig_first {m : ℕ} (hm : 0 < m) : zig (first m hm) = 0 := by simp [zig, first]

lemma zig_last {m : ℕ} (hm : 0 < m) : zig (last m hm) = (m : ℤ) := by
  simp only [zig, last]
  split_ifs <;> omega

noncomputable def layout {m : ℕ} (p : Wire m) (hp : goodWire p)
    (a : Row m) (ha : p.2 a = a) : Equiv.Perm (Row m) :=
  Equiv.ofBijective (fun i => ((p.1 * p.2) ^ zig i) a) (by
    apply (Finite.injective_iff_bijective).mp
    intro i j h
    have hcy : (p.1 * p.2).IsCycleOn ((Finset.univ : Finset (Row m)) : Set (Row m)) := by
      simpa using cycle_on_univ p hp a ha
    have hm := (hcy.zpow_apply_eq_zpow_apply (Finset.mem_univ a)).mp h
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hm
    have hi := zig_range i
    have hj := zig_range j
    apply zig_inj
    apply (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp hm) ?_)).symm
    rw [abs_lt]
    omega)

lemma layout_first {m : ℕ} (hm : 0 < m) (p : Wire m) (hp : goodWire p)
    (a : Row m) (ha : p.2 a = a) : layout p hp a ha (first m hm) = a := by
  simp [layout, zig_first]

lemma layout_last_fixed {m : ℕ} (hm : 0 < m) (p : Wire m) (hp : goodWire p)
    (a : Row m) (ha : p.2 a = a) :
    p.2 (layout p hp a ha (last m hm)) = layout p hp a ha (last m hm) := by
  change p.2 (((p.1 * p.2) ^ zig (last m hm)) a) = ((p.1 * p.2) ^ zig (last m hm)) a
  rw [zig_last, opposite_partner p hp.1.1 hp.2.1.1 a ha]
  have hcy : (p.1 * p.2).IsCycleOn ((Finset.univ : Finset (Row m)) : Set (Row m)) := by
    simpa using cycle_on_univ p hp a ha
  apply (hcy.zpow_apply_eq_zpow_apply (Finset.mem_univ a)).mpr
  rw [Int.modEq_iff_dvd]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨1, by ring⟩

lemma layout_succ {m : ℕ} (p : Wire m) (hp : goodWire p) (a : Row m) (ha : p.2 a = a)
    {i : ℕ} (hi : i + 1 < 2 * m) :
    layout p hp a ha (point m (i + 1) hi) =
      (if i % 2 = 0 then p.1 else p.2) (layout p hp a ha (point m i (by omega))) := by
  change ((p.1 * p.2) ^ zig (point m (i + 1) hi)) a =
    (if i % 2 = 0 then p.1 else p.2) (((p.1 * p.2) ^ zig (point m i (by omega))) a)
  rw [zig_succ hi]
  split_ifs
  · rw [even_partner p hp.1.1 hp.2.1.1 a ha]
  · rw [opposite_partner p hp.1.1 hp.2.1.1 a ha]

lemma between_swap (x a b : ℕ) : Between x a b ↔ Between x b a := by
  unfold Between
  omega

lemma cross_swap_left (a b c d : ℕ) : Crosses a b c d ↔ Crosses b a c d := by
  unfold Crosses Between
  omega

lemma cross_swap_right (a b c d : ℕ) : Crosses a b c d ↔ Crosses a b d c := by
  unfold Crosses Between
  omega

lemma cross_comm (a b c d : ℕ) : Crosses a b c d ↔ Crosses c d a b := by
  unfold Crosses Between
  omega

lemma no_cross_same (a b : ℕ) : ¬ Crosses a b a b := by
  unfold Crosses Between
  omega

lemma no_cross_left_point (a c d : ℕ) : ¬ Crosses a a c d := by
  unfold Crosses Between
  omega

lemma no_cross_right_point (a b c : ℕ) : ¬ Crosses a b c c := by
  unfold Crosses Between
  omega

def height {n : ℕ} (u : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then (u ⟨i, h⟩).val else 0

lemma height_eq {n : ℕ} (u : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    height u i = (u ⟨i, hi⟩).val := dif_pos hi

lemma height_at {n : ℕ} (u : Equiv.Perm (Fin n)) (i : Fin n) :
    height u i.val = (u i).val := height_eq u i.isLt

lemma height_lt {n : ℕ} (u : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    height u i < n := by rw [height_eq u hi]; exact (u ⟨i, hi⟩).isLt

lemma height_inj {n : ℕ} (u : Equiv.Perm (Fin n)) {i j : ℕ} (hi : i < n) (hj : j < n)
    (he : height u i = height u j) : i = j := by
  rw [height_eq u hi, height_eq u hj] at he
  exact congrArg Fin.val (u.injective (Fin.ext he))

def nc (n : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ i j, i + 1 < n → j + 1 < n → i % 2 = j % 2 →
    ¬ Crosses (p i) (p (i + 1)) (p j) (p (j + 1))

def exposed (n : ℕ) (p : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ i, i + 1 < n → i % 2 = 1 → ¬ Between x (p i) (p (i + 1))

def pathOK (m : ℕ) (u : Equiv.Perm (Row m)) : Prop :=
  nc (2 * m) (height u) ∧
    exposed (2 * m) (height u) (height u 0) ∧
    exposed (2 * m) (height u) (height u (2 * m - 1))

lemma conjugate_succ {m d i : ℕ} (u : Equiv.Perm (Row m)) (hi : i + 1 < 2 * m) (hd : i % 2 = d) :
    conjugate u d (u (point m i (by omega))) = u (point m (i + 1) hi) := by
  rw [conjugate_apply, mate_succ hi hd]

lemma conjugate_even_ne {m : ℕ} (u : Equiv.Perm (Row m)) (x : Row m) :
    conjugate u 0 x ≠ x := by
  obtain ⟨i, rfl⟩ := u.surjective x
  rw [conjugate_apply]
  exact fun h => mate_even_ne i (u.injective h)

lemma conjugate_odd_fixed {m : ℕ} (hm : 0 < m) (u : Equiv.Perm (Row m)) (x : Row m) :
    conjugate u 1 x = x ↔ x = u (first m hm) ∨ x = u (last m hm) := by
  obtain ⟨i, rfl⟩ := u.surjective x
  rw [conjugate_apply, u.injective.eq_iff, mate_odd_fixed hm, u.injective.eq_iff, u.injective.eq_iff]

lemma conjugate_edge_cases {m d : ℕ} (u : Equiv.Perm (Row m)) (x : Row m) :
    conjugate u d x = x ∨ ∃ i, i + 1 < 2 * m ∧ i % 2 = d ∧
      ((x.val = height u i ∧ (conjugate u d x).val = height u (i + 1)) ∨
       (x.val = height u (i + 1) ∧ (conjugate u d x).val = height u i)) := by
  obtain ⟨j, rfl⟩ := u.surjective x
  rw [conjugate_apply]
  rcases mate_edge (d := d) j with h | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact Or.inl (congrArg u h)
  · refine Or.inr ⟨j.val, ?_, hd, Or.inl ⟨(height_at u j).symm, ?_⟩⟩
    · rw [← hs]
      exact (mate m d j).isLt
    · rw [← hs, height_at]
  · refine Or.inr ⟨(mate m d j).val, ?_, hd, Or.inr ⟨?_, (height_at u _).symm⟩⟩
    · rw [← hs]
      exact j.isLt
    · rw [← hs, height_at]

lemma conjugate_reach {m : ℕ} (hm : 0 < m) (u : Equiv.Perm (Row m)) (x y : Row m) :
    Relation.ReflTransGen (fun a b => conjugate u 0 a = b ∨ conjugate u 1 a = b) x y := by
  let R : Row m → Row m → Prop := fun a b => conjugate u 0 a = b ∨ conjugate u 1 a = b
  have hsym : ∀ ⦃a b⦄, R a b → R b a := by
    intro a b h
    rcases h with h | h
    · exact Or.inl (h ▸ conj_invol u 0 a)
    · exact Or.inr (h ▸ conj_invol u 1 a)
  have hfirst (i : ℕ) (hi : i < 2 * m) :
      Relation.ReflTransGen R (u (first m hm)) (u (point m i hi)) := by
    induction i with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih =>
      refine (ih (by omega)).tail ?_
      by_cases hd : i % 2 = 0
      · exact Or.inl (conjugate_succ u hi hd)
      · exact Or.inr (conjugate_succ u hi (by omega))
  have hrev {a b : Row m} (h : Relation.ReflTransGen R a b) :
      Relation.ReflTransGen R b a := by
    induction h with
    | refl => exact .refl
    | tail _ h hs => exact (Relation.ReflTransGen.single (hsym h)).trans hs
  obtain ⟨i, rfl⟩ := u.surjective x
  obtain ⟨j, rfl⟩ := u.surjective y
  exact (hrev (hfirst i.val i.isLt)).trans (hfirst j.val j.isLt)

lemma conjugate_nc {m d : ℕ} (u : Equiv.Perm (Row m)) (hnc : nc (2 * m) (height u)) :
    NoncrossingInvolution (conjugate u d) := by
  refine ⟨conj_invol u d, ?_⟩
  intro x y
  rcases conjugate_edge_cases (d := d) u x with hx | ⟨i, hi, hid, he⟩
  · rw [hx]
    exact no_cross_left_point _ _ _
  rcases conjugate_edge_cases (d := d) u y with hy | ⟨j, hj, hjd, hf⟩
  · rw [hy]
    exact no_cross_right_point _ _ _
  have hn := hnc i j hi hj (hid.trans hjd.symm)
  rcases he with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
    rcases hf with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
    simpa only [hx, hx', hy, hy', cross_swap_left, cross_swap_right] using hn

lemma goodWire_pairs {m : ℕ} (hm : 0 < m) (u : Equiv.Perm (Row m)) :
    goodWire (pairs u) ↔ pathOK m u := by
  have hcut (t : Row m) (ht : conjugate u 1 t = t) (h : goodWire (pairs u)) :
      exposed (2 * m) (height u) t.val := by
    intro i hi hd
    have he := h.2.2.2.2.1 t (u (point m i (by omega))) ht
    change ¬ Between t.val _ (conjugate u 1 (u (point m i (by omega)))).val at he
    rw [conjugate_succ u hi hd] at he
    simpa only [← height_at, point] using he
  constructor
  · intro h
    have h0 := hcut (u (first m hm)) ((conjugate_odd_fixed hm u _).mpr (Or.inl rfl)) h
    have h1 := hcut (u (last m hm)) ((conjugate_odd_fixed hm u _).mpr (Or.inr rfl)) h
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi hj hp
      let d := i % 2
      have hnc : NoncrossingInvolution (conjugate u d) := by
        have hd : d = 0 ∨ d = 1 := by dsimp [d]; omega
        rcases hd with hd | hd
        · rw [hd]
          exact h.1
        · rw [hd]
          exact h.2.1
      have hi' : i % 2 = d := rfl
      have hj' : j % 2 = d := hp.symm
      have he := hnc.2 (u (point m i (by omega))) (u (point m j (by omega)))
      rw [conjugate_succ u hi hi', conjugate_succ u hj hj'] at he
      simpa only [← height_at, point] using he
    · rwa [← height_at] at h0
    · rwa [← height_at] at h1
  · rintro ⟨hn, ha, hb⟩
    refine ⟨conjugate_nc u hn, conjugate_nc u hn, conjugate_even_ne u, ?_, ?_, conjugate_reach hm u⟩
    · apply ncard_eq_two.mpr
      refine ⟨u (first m hm), u (last m hm), ?_, ?_⟩
      · intro h
        have he := congrArg Fin.val (u.injective h)
        change 0 = 2 * m - 1 at he
        omega
      · ext x
        change conjugate u 1 x = x ↔ x ∈ {u (first m hm), u (last m hm)}
        simpa only [mem_insert_iff, mem_singleton_iff] using conjugate_odd_fixed hm u x
    · intro x y hx
      have he : exposed (2 * m) (height u) x.val := by
        change conjugate u 1 x = x at hx
        rw [conjugate_odd_fixed hm u] at hx
        rcases hx with rfl | rfl
        · simpa only [← height_at, first] using ha
        · simpa only [← height_at, last] using hb
      change ¬ Between x.val y.val (conjugate u 1 y).val
      rcases conjugate_edge_cases (d := 1) u y with hy | ⟨i, hi, hd, ⟨hy, hy'⟩ | ⟨hy, hy'⟩⟩
      · rw [hy]
        unfold Between
        omega
      · rw [hy, hy']
        exact he i hi hd
      · rw [hy, hy', between_swap]
        exact he i hi hd

lemma layout_pairs {m : ℕ} (hm : 0 < m) (p : Wire m) (hp : goodWire p)
    (a : Row m) (ha : p.2 a = a) : pairs (layout p hp a ha) = p := by
  let u := layout p hp a ha
  have h (d : ℕ) (hd : d = 0 ∨ d = 1) :
      conjugate u d = if d = 0 then p.1 else p.2 := by
    let q := if d = 0 then p.1 else p.2
    have hqi : Involutive q := by rcases hd with rfl | rfl <;> simp [q, hp.1.1, hp.2.1.1]
    apply Equiv.ext
    intro x
    obtain ⟨i, rfl⟩ := u.surjective x
    rw [conjugate_apply]
    change u (mate m d i) = q (u i)
    rcases mate_edge (d := d) i with hf | ⟨hpar, hval⟩ | ⟨hpar, hval⟩
    · rw [hf]
      rcases hd with rfl | rfl
      · exact (mate_even_ne i hf).elim
      · rw [mate_odd_fixed hm] at hf
        rcases hf with rfl | rfl
        · simp [q, u, layout_first, ha]
        · exact (layout_last_fixed hm p hp a ha).symm
    · have hi : i.val + 1 < 2 * m := by rw [← hval]; exact (mate m d i).isLt
      have he : mate m d i = point m (i.val + 1) hi := Fin.ext hval
      rw [he, layout_succ p hp a ha hi]
      change (if i.val % 2 = 0 then p.1 else p.2) (u i) = q (u i)
      rw [hpar]
    · let j := mate m d i
      have hi : j.val + 1 < 2 * m := by rw [← hval]; exact i.isLt
      have he : i = point m (j.val + 1) hi := Fin.ext hval
      have hs := layout_succ p hp a ha hi
      have ht : u i = q (u j) := by
        change u (point m (j.val + 1) hi) = (if j.val % 2 = 0 then p.1 else p.2) (u j) at hs
        change j.val % 2 = d at hpar
        rwa [← he, hpar] at hs
      rw [ht, hqi]
  apply Prod.ext
  · change conjugate u 0 = p.1
    simpa using h 0 (Or.inl rfl)
  · change conjugate u 1 = p.2
    simpa using h 1 (Or.inr rfl)

lemma layout_unique {m : ℕ} (hm : 0 < m) {u v : Equiv.Perm (Row m)}
    (he : pairs u = pairs v) (h0 : u (first m hm) = v (first m hm)) : u = v := by
  have h (i : ℕ) (hi : i < 2 * m) : u (point m i hi) = v (point m i hi) := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      by_cases hd : i % 2 = 0
      · have he' : conjugate u 0 = conjugate v 0 := congrArg Prod.fst he
        rw [← conjugate_succ u hi hd, ← conjugate_succ v hi hd, ih (by omega), he']
      · have he' : conjugate u 1 = conjugate v 1 := congrArg Prod.snd he
        have hd' : i % 2 = 1 := by omega
        rw [← conjugate_succ u hi hd', ← conjugate_succ v hi hd', ih (by omega), he']
  exact Equiv.ext fun i => h i.val i.isLt

def Orient (up : Bool) (x y : ℕ) : Prop := if up then x < y else y < x

abbrev Chart (m : ℕ) (up : Bool) :=
  {u : Equiv.Perm (Row m) // pathOK m u ∧ Orient up (height u 0) (height u (2 * m - 1))}

lemma distinct_ends {m : ℕ} (hm : 0 < m) :
    first m hm ≠ last m hm := by
  intro h
  have hv := congrArg Fin.val h
  change 0 = 2 * m - 1 at hv
  omega

lemma ordered_wire_fiber {m : ℕ} (hm : 0 < m) (up : Bool) (p : Wire m) (hp : goodWire p) :
    ∃! u : Chart m up, pairs u.val = p := by
  classical
  obtain ⟨x, y, hxy, hfix⟩ := ncard_eq_two.mp hp.2.2.2.1
  have hfix' (z : Row m) : p.2 z = z ↔ z = x ∨ z = y := by
    change z ∈ {i | p.2 i = i} ↔ _
    rw [hfix]
    simp
  have hab : ∃ a b : Row m,
      p.2 a = a ∧ p.2 b = b ∧ a ≠ b ∧ Orient up a.val b.val ∧
        ∀ z, p.2 z = z → z = a ∨ z = b := by
    cases up <;> rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨y, x, (hfix' y).mpr (Or.inr rfl), (hfix' x).mpr (Or.inl rfl), hxy.symm,
        h, fun z hz => ((hfix' z).mp hz).symm⟩
    · exact ⟨x, y, (hfix' x).mpr (Or.inl rfl), (hfix' y).mpr (Or.inr rfl), hxy,
        h, fun z hz => (hfix' z).mp hz⟩
    · exact ⟨x, y, (hfix' x).mpr (Or.inl rfl), (hfix' y).mpr (Or.inr rfl), hxy,
        h, fun z hz => (hfix' z).mp hz⟩
    · exact ⟨y, x, (hfix' y).mpr (Or.inr rfl), (hfix' x).mpr (Or.inl rfl), hxy.symm,
        h, fun z hz => ((hfix' z).mp hz).symm⟩
  obtain ⟨a, b, ha, hb, hne, hor, hall⟩ := hab
  let u := layout p hp a ha
  have hfirst : u (first m hm) = a := layout_first hm p hp a ha
  have hlast : u (last m hm) = b := by
    rcases hall _ (layout_last_fixed hm p hp a ha) with hh | hh
    · exact ((distinct_ends hm) (u.injective (hfirst.trans hh.symm))).elim
    · exact hh
  have h1 : pairs u = p := layout_pairs hm p hp a ha
  have hor' : Orient up (height u 0) (height u (2 * m - 1)) := by
    have hx := congrArg Fin.val hfirst
    have hy := congrArg Fin.val hlast
    change (u (first m hm)).val = _ at hx
    rw [← height_at] at hx hy
    change height u 0 = a.val at hx
    change height u (2 * m - 1) = b.val at hy
    rwa [hx, hy]
  refine ⟨⟨u, (goodWire_pairs hm u).mp (h1 ▸ hp), hor'⟩, h1, ?_⟩
  intro v hv
  apply Subtype.ext
  apply layout_unique hm (hv.trans h1.symm)
  have hvs (i : Row m) (hi : i = first m hm ∨ i = last m hm) :
      p.2 (v.val i) = v.val i := by
    have h : conjugate v.val 1 (v.val i) = v.val i :=
      (conjugate_odd_fixed hm v.val _).mpr (hi.imp (congrArg v.val) (congrArg v.val))
    exact (congrArg Prod.snd hv) ▸ h
  rcases hall _ (hvs (first m hm) (Or.inl rfl)) with hf | hf
  · exact hf.trans hfirst.symm
  · rcases hall _ (hvs (last m hm) (Or.inr rfl)) with hl | hl
    · have hv' := v.property.2
      have hf' := congrArg Fin.val hf
      have hl' := congrArg Fin.val hl
      rw [← height_at] at hf' hl'
      change height v.val 0 = b.val at hf'
      change height v.val (2 * m - 1) = a.val at hl'
      cases up <;> simp [Orient] at hor hv' <;> omega
    · exact ((distinct_ends hm) (v.val.injective (hf.trans hl.symm))).elim

noncomputable def chartEquiv {m : ℕ} (hm : 0 < m) (up : Bool) :
    Chart m up ≃ {p : Wire m // goodWire p} :=
  Equiv.ofBijective (fun u => ⟨pairs u.val, (goodWire_pairs hm u.val).mpr u.property.1⟩) (by
    constructor
    · intro u v he
      obtain ⟨a, ha, ha'⟩ := ordered_wire_fiber hm up (pairs u.val)
        ((goodWire_pairs hm u.val).mpr u.property.1)
      exact (ha' u rfl).trans (ha' v (congrArg Subtype.val he).symm).symm
    · intro p
      obtain ⟨u, hu, _⟩ := ordered_wire_fiber hm up p.val p.property
      exact ⟨u, Subtype.ext hu⟩)

def segmentA (p : ℕ → ℕ) (i : ℕ) : ℕ := p (i + 2)

def segmentB (l : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then p 0 else p (l + 1 + i)

def Cuts (l b : ℕ) (up : Bool) (p : ℕ → ℕ) : Prop :=
  p 0 = 0 ∧ (∀ i, 0 < i → i < l + b + 2 → 0 < p i) ∧
    (∀ i, 2 ≤ i → i < l + 2 → Orient up (p 1) (p i)) ∧
    (∀ i, l + 2 ≤ i → i < l + b + 2 → Orient up (p i) (p 1))

lemma cross_outer_left {u v a b : ℕ} (ha : u < a) (hb : u < b) :
    Crosses u v a b ↔ Between v a b := by
  unfold Crosses Between
  omega

lemma cross_outer_right {u v a b : ℕ} (ha : a < u) (hb : b < u) :
    Crosses u v a b ↔ Between v a b := by
  unfold Crosses Between
  omega

lemma cross_outer {u v a b : ℕ} (up : Bool) (ha : Orient up u a) (hb : Orient up u b) :
    Crosses u v a b ↔ Between v a b := by
  cases up
  · exact cross_outer_right ha hb
  · exact cross_outer_left ha hb

lemma between_off {u a b : ℕ} (ha : a ≠ u) (hb : b ≠ u) (h : ¬ Between u a b) :
    a < u ↔ b < u := by
  unfold Between at h
  omega

lemma cut_classify {l b : ℕ} {p : ℕ → ℕ} (hl : 2 ≤ l) (hb : 0 < b)
    (h0 : p 0 = 0) (hpos : ∀ i, 0 < i → i < l + b + 2 → 0 < p i)
    (hinj : Set.InjOn p (Iio (l + b + 2)))
    (hc : ∀ i, i + 1 < l + b + 2 → (Between (p 1) (p i) (p (i + 1)) ↔ i = l + 1)) :
    ∃ up, Cuts l b up p := by
  have hne (i : ℕ) (hi : 2 ≤ i) (hti : i < l + b + 2) : p i ≠ p 1 := by
    intro he
    have hh := hinj (show i ∈ Iio _ from hti) (show 1 ∈ Iio (l + b + 2) from by
      exact mem_Iio.mpr (by omega)) he
    omega
  have hlink (i : ℕ) (hi : 2 ≤ i) (hj : i + 1 < l + b + 2) (hne' : i ≠ l + 1) :
      p i < p 1 ↔ p (i + 1) < p 1 :=
    between_off (hne i hi (by omega)) (hne _ (by omega) hj) (fun h => hne' ((hc _ hj).mp h))
  have hA (i : ℕ) (hi : 2 ≤ i) (hj : i < l + 2) : p i < p 1 ↔ p 2 < p 1 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i = 2
      · subst i; rfl
      · have he : i - 1 + 1 = i := by omega
        have hh := hlink (i - 1) (by omega) (by omega) (by omega)
        rw [he] at hh
        exact hh.symm.trans (ih (i - 1) (by omega) (by omega) (by omega))
  have hB (i : ℕ) (hi : l + 2 ≤ i) (hj : i < l + b + 2) : p i < p 1 ↔ p (l + 2) < p 1 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i = l + 2
      · subst i; rfl
      · have he : i - 1 + 1 = i := by omega
        have hh := hlink (i - 1) (by omega) (by omega) (by omega)
        rw [he] at hh
        exact hh.symm.trans (ih (i - 1) (by omega) (by omega) (by omega))
  have hmid := (hc (l + 1) (by omega)).mpr rfl
  have hAend := hA (l + 1) (by omega) (by omega)
  change Between (p 1) (p (l + 1)) (p (l + 2)) at hmid
  unfold Between at hmid
  by_cases h : p 2 < p 1
  · refine ⟨false, h0, hpos, ?_, ?_⟩
    · intro i hi hj
      exact (hA i hi hj).mpr h
    · intro i hi hj
      have hnot : ¬ p i < p 1 := by
        intro hl'
        have := (hB i hi hj).mp hl'
        have := hAend.mpr h
        omega
      exact lt_of_le_of_ne (le_of_not_gt hnot) (hne i (by omega) hj).symm
  · refine ⟨true, h0, hpos, ?_, ?_⟩
    · intro i hi hj
      have hnot : ¬ p i < p 1 := fun h' => h ((hA i hi hj).mp h')
      exact lt_of_le_of_ne (le_of_not_gt hnot) (hne i hi (by omega)).symm
    · intro i hi hj
      apply (hB i hi hj).mpr
      omega

lemma cuts_cover {l b : ℕ} {up : Bool} {p : ℕ → ℕ} (hl : 2 ≤ l) (_hb : 0 < b)
    (hc : Cuts l b up p) (i : ℕ) (hi : i + 1 < l + b + 2) :
    Between (p 1) (p i) (p (i + 1)) ↔ i = l + 1 := by
  by_cases hi0 : i = 0
  · subst i
    simp [Between]
  by_cases hi1 : i = 1
  · subst i
    simp [Between]
    omega
  by_cases hiA : i < l + 1
  · have hp := hc.2.2.1 i (by omega) (by omega)
    have hq := hc.2.2.1 (i + 1) (by omega) (by omega)
    cases up <;> simp only [Orient, Bool.false_eq_true, if_false, if_true] at hp hq <;>
      unfold Between <;> omega
  by_cases hiJ : i = l + 1
  · subst i
    have hp := hc.2.2.1 (l + 1) (by omega) (by omega)
    have hq := hc.2.2.2 (l + 1 + 1) (by omega) (by omega)
    cases up <;> simp only [Orient, Bool.false_eq_true, if_false, if_true] at hp hq <;>
      unfold Between <;> omega
  · have hp := hc.2.2.2 i (by omega) (by omega)
    have hq := hc.2.2.2 (i + 1) (by omega) (by omega)
    cases up <;> simp only [Orient, Bool.false_eq_true, if_false, if_true] at hp hq <;>
      unfold Between <;> omega

lemma bridge_order {up : Bool} {c a a' b : ℕ} (ha : Orient up c a)
    (ha' : Orient up c a') (hb : Orient up b c) (hne : a ≠ a') :
    ¬ Crosses c a a' b ↔ Orient up a a' := by
  cases up <;> simp only [Orient, Bool.false_eq_true, if_false, if_true] at * <;>
    unfold Crosses Between <;> omega

def cutRules (l b : ℕ) (up : Bool) (p : ℕ → ℕ) : Prop :=
  nc l (segmentA p) ∧
  exposed l (segmentA p) (segmentA p 0) ∧
  exposed l (segmentA p) (segmentA p (l - 1)) ∧
  Orient up (segmentA p 0) (segmentA p (l - 1)) ∧
  nc (b + 1) (segmentB l p)

lemma cut_nc_forward {l b : ℕ} {up : Bool} {p : ℕ → ℕ} (hl : 2 ≤ l) (heven : l % 2 = 0)
    (hb : 0 < b) (hc : Cuts l b up p) (hinj : Set.InjOn p (Iio (l + b + 2)))
    (hn : nc (l + b + 2) p) : cutRules l b up p := by
  have hA0 : Orient up (p 1) (p 2) := hc.2.2.1 2 (by omega) (by omega)
  have hAe : Orient up (p 1) (p (l + 1)) := hc.2.2.1 (l + 1) (by omega) (by omega)
  have hB0 : Orient up (p (l + 2)) (p 1) := hc.2.2.2 (l + 2) (by omega) (by omega)
  have hca : l - 1 + 2 = l + 1 := by omega
  have hne : p 2 ≠ p (l + 1) := by
    intro h
    have hh := hinj (mem_Iio.mpr (by omega : 2 < l + b + 2))
      (mem_Iio.mpr (by omega : l + 1 < l + b + 2)) h
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    simpa only [segmentA, Nat.add_right_comm i 2 1, Nat.add_right_comm j 2 1] using
      hn (i + 2) (j + 2) (by omega) (by omega) (by omega)
  · intro i hi hd
    have h₁ := hc.2.2.1 (i + 2) (by omega) (by omega)
    have h₂ := hc.2.2.1 (i + 1 + 2) (by omega) (by omega)
    have he := hn 1 (i + 2) (by omega) (by omega) (by omega)
    rw [Nat.add_right_comm i 2 1, cross_outer up h₁ h₂] at he
    exact he
  · intro i hi hd
    have hs₁ := hc.2.2.1 (i + 2) (by omega) (by omega)
    have hs₂ := hc.2.2.1 (i + 1 + 2) (by omega) (by omega)
    have h₁ : Orient up (p (l + 2)) (p (i + 2)) := by
      cases up <;> simp [Orient] at * <;> omega
    have h₂ : Orient up (p (l + 2)) (p (i + 1 + 2)) := by
      cases up <;> simp [Orient] at * <;> omega
    have he := hn (l + 1) (i + 2) (by omega) (by omega) (by omega)
    rw [Nat.add_right_comm i 2 1, show l + 1 + 1 = l + 2 by omega,
      cross_swap_left, cross_outer up h₁ h₂] at he
    simpa only [segmentA, hca] using he
  · have h := hn 1 (l + 1) (by omega) (by omega) (by omega)
    rw [show l + 1 + 1 = l + 2 by omega, bridge_order hA0 hAe hB0 hne] at h
    simpa only [segmentA, hca] using h
  · intro i j hi hj hij
    wlog hij' : i ≤ j generalizing i j
    · rw [cross_comm]
      exact this j i hj hi hij.symm (by omega)
    by_cases hi0 : i = 0
    · subst i
      by_cases hj0 : j = 0
      · subst j
        exact no_cross_same _ _
      have h₁ : 0 < p (l + 1 + j) := hc.2.1 _ (by omega) (by omega)
      have h₂ : 0 < p (l + 1 + (j + 1)) := hc.2.1 _ (by omega) (by omega)
      have he := hn (l + 1) (l + 1 + j) (by omega) (by omega) (by omega)
      have hB₁ := hc.2.2.2 (l + 1 + j) (by omega) (by omega)
      have hB₂ := hc.2.2.2 (l + 1 + (j + 1)) (by omega) (by omega)
      have ho₁ : Orient (!up) (p (l + 1)) (p (l + 1 + j)) := by
        cases up <;> simp [Orient] at * <;> omega
      have ho₂ : Orient (!up) (p (l + 1)) (p (l + 1 + (j + 1))) := by
        cases up <;> simp [Orient] at * <;> omega
      rw [show l + 1 + 1 = l + 2 by omega, add_assoc (l + 1) j 1,
        cross_outer (!up) ho₁ ho₂] at he
      simpa [segmentB, hc.1, hj0, cross_outer_left h₁ h₂, show l + 1 + (0 + 1) = l + 2 by omega] using he
    · have hj0 : j ≠ 0 := by omega
      have he := hn (l + 1 + i) (l + 1 + j) (by omega) (by omega) (by omega)
      simpa [segmentB, hi0, hj0, add_assoc (l + 1) i 1, add_assoc (l + 1) j 1] using he

lemma cut_nc_reverse {l b : ℕ} {up : Bool} {p : ℕ → ℕ} (hl : 2 ≤ l) (heven : l % 2 = 0)
    (hb : 0 < b) (hc : Cuts l b up p) (hinj : Set.InjOn p (Iio (l + b + 2)))
    (hr : cutRules l b up p) : nc (l + b + 2) p := by
  rcases hr with ⟨hnA, hxA, hyA, hoA, hnB⟩
  have hA0 : Orient up (p 1) (p 2) := hc.2.2.1 2 (by omega) (by omega)
  have hAe : Orient up (p 1) (p (l + 1)) := hc.2.2.1 (l + 1) (by omega) (by omega)
  have hB0 : Orient up (p (l + 2)) (p 1) := hc.2.2.2 (l + 2) (by omega) (by omega)
  have hca : l - 1 + 2 = l + 1 := by omega
  have hne : p 2 ≠ p (l + 1) := by
    intro h
    have hh := hinj (mem_Iio.mpr (by omega : 2 < l + b + 2))
      (mem_Iio.mpr (by omega : l + 1 < l + b + 2)) h
    omega
  intro i j hi hj hij
  wlog hij' : i ≤ j generalizing i j
  · rw [cross_comm]
    exact this j i hj hi hij.symm (by omega)
  by_cases hi0 : i = 0
  · subst i
    by_cases hj0 : j = 0
    · subst j
      exact no_cross_same _ _
    have hj1 : j ≠ 1 := by omega
    have hjJ : j ≠ l + 1 := by omega
    have hp := hc.2.1 j (by omega) (by omega)
    have hq := hc.2.1 (j + 1) (by omega) (by omega)
    rcases lt_or_ge j (l + 1) with hjA | hjB
    · have ha := hc.2.2.1 j (by omega) (by omega)
      have ha' := hc.2.2.1 (j + 1) (by omega) (by omega)
      cases up <;> simp [Orient, hc.1] at * <;> unfold Crosses Between <;> omega
    · have ha := hc.2.2.2 j (by omega) (by omega)
      have ha' := hc.2.2.2 (j + 1) (by omega) (by omega)
      cases up <;> simp [Orient, hc.1] at * <;> unfold Crosses Between <;> omega
  by_cases hi1 : i = 1
  · subst i
    by_cases hj1 : j = 1
    · subst j
      exact no_cross_same _ _
    by_cases hjA : j < l + 1
    · have ha := hc.2.2.1 j (by omega) (by omega)
      have ha' := hc.2.2.1 (j + 1) (by omega) (by omega)
      rw [cross_outer up ha ha']
      have hh := hxA (j - 2) (by omega) (by omega)
      simpa only [segmentA, Nat.sub_add_cancel (by omega : 2 ≤ j),
        show j - 2 + 1 + 2 = j + 1 by omega] using hh
    by_cases hjJ : j = l + 1
    · subst j
      rw [show l + 1 + 1 = l + 2 by omega, bridge_order hA0 hAe hB0 hne]
      simpa only [segmentA, hca] using hoA
    · have ha := hc.2.2.2 j (by omega) (by omega)
      have ha' := hc.2.2.2 (j + 1) (by omega) (by omega)
      cases up <;> simp [Orient] at * <;> unfold Crosses Between <;> omega
  by_cases hiA : i < l + 1
  · by_cases hjA : j < l + 1
    · have hh := hnA (i - 2) (j - 2) (by omega) (by omega) (by omega)
      simpa only [segmentA, Nat.sub_add_cancel (by omega : 2 ≤ i), Nat.sub_add_cancel (by omega : 2 ≤ j),
        show i - 2 + 1 + 2 = i + 1 by omega, show j - 2 + 1 + 2 = j + 1 by omega] using hh
    by_cases hjJ : j = l + 1
    · subst j
      have ha := hc.2.2.1 i (by omega) (by omega)
      have ha' := hc.2.2.1 (i + 1) (by omega) (by omega)
      have ho₁ : Orient up (p (l + 2)) (p i) := by cases up <;> simp [Orient] at * <;> omega
      have ho₂ : Orient up (p (l + 2)) (p (i + 1)) := by cases up <;> simp [Orient] at * <;> omega
      rw [cross_comm, cross_swap_left, show l + 1 + 1 = l + 2 by omega, cross_outer up ho₁ ho₂]
      have hh := hyA (i - 2) (by omega) (by omega)
      simpa only [segmentA, hca, Nat.sub_add_cancel (by omega : 2 ≤ i),
        show i - 2 + 1 + 2 = i + 1 by omega] using hh
    · have ha := hc.2.2.1 i (by omega) (by omega)
      have ha' := hc.2.2.1 (i + 1) (by omega) (by omega)
      have hb' := hc.2.2.2 j (by omega) (by omega)
      have hb'' := hc.2.2.2 (j + 1) (by omega) (by omega)
      cases up <;> simp [Orient] at * <;> unfold Crosses Between <;> omega
  by_cases hiJ : i = l + 1
  · subst i
    by_cases hjJ : j = l + 1
    · subst j
      exact no_cross_same _ _
    have hB₁ := hc.2.2.2 j (by omega) (by omega)
    have hB₂ := hc.2.2.2 (j + 1) (by omega) (by omega)
    have ho₁ : Orient (!up) (p (l + 1)) (p j) := by
      cases up <;> simp [Orient] at * <;> omega
    have ho₂ : Orient (!up) (p (l + 1)) (p (j + 1)) := by
      cases up <;> simp [Orient] at * <;> omega
    rw [show l + 1 + 1 = l + 2 by omega, cross_outer (!up) ho₁ ho₂]
    have he := hnB 0 (j - (l + 1)) (by omega) (by omega) (by omega)
    have hneq : j - (l + 1) ≠ 0 := by omega
    have h₁ : 0 < p j := hc.2.1 _ (by omega) (by omega)
    have h₂ : 0 < p (j + 1) := hc.2.1 _ (by omega) (by omega)
    simp [segmentB, hneq, hc.1,
      show l + 1 + 1 = l + 2 by omega, show l + 1 + (j - (l + 1)) = j by omega,
      show l + 1 + (j - (l + 1) + 1) = j + 1 by omega, cross_outer_left h₁ h₂] at he
    exact he
  · have he := hnB (i - (l + 1)) (j - (l + 1)) (by omega) (by omega) (by omega)
    have hi' : i - (l + 1) ≠ 0 := by omega
    have hj' : j - (l + 1) ≠ 0 := by omega
    simpa [segmentB, hi', hj',
      show l + 1 + (i - (l + 1)) = i by omega, show l + 1 + (j - (l + 1)) = j by omega,
      show l + 1 + (i - (l + 1) + 1) = i + 1 by omega,
      show l + 1 + (j - (l + 1) + 1) = j + 1 by omega] using he

lemma between_map {f : ℕ → ℕ} (hf : StrictMono f) {a b c : ℕ} :
    Between (f a) (f b) (f c) ↔ Between a b c := by
  simp only [Between, hf.lt_iff_lt]

lemma cross_map {f : ℕ → ℕ} (hf : StrictMono f) {a b c d : ℕ} :
    Crosses (f a) (f b) (f c) (f d) ↔ Crosses a b c d := by
  simp only [Crosses, between_map hf, Ne, hf.injective.eq_iff]

lemma nc_relabel {n : ℕ} {p q f : ℕ → ℕ} (hf : StrictMono f)
    (he : ∀ i < n, p i = f (q i)) : nc n p ↔ nc n q := by
  unfold nc
  constructor <;> intro h i j hi hj hd
  · have hc := h i j hi hj hd
    rwa [he i (by omega), he (i + 1) hi, he j (by omega), he (j + 1) hj, cross_map hf] at hc
  · rw [he i (by omega), he (i + 1) hi, he j (by omega), he (j + 1) hj, cross_map hf]
    exact h i j hi hj hd

lemma exposed_relabel {n x y : ℕ} {p q f : ℕ → ℕ} (hf : StrictMono f)
    (he : ∀ i < n, p i = f (q i)) (hx : x = f y) : exposed n p x ↔ exposed n q y := by
  unfold exposed
  constructor <;> intro h i hi hd
  · have hc := h i hi hd
    rwa [he i (by omega), he (i + 1) hi, hx, between_map hf] at hc
  · rw [he i (by omega), he (i + 1) hi, hx, between_map hf]
    exact h i hi hd

lemma orient_relabel {f : ℕ → ℕ} (hf : StrictMono f) (up : Bool) (x y : ℕ) :
    Orient up (f x) (f y) ↔ Orient up x y := by cases up <;> simp [Orient, hf.lt_iff_lt]

def offsetA (b : ℕ) (up : Bool) : ℕ := if up then b + 2 else 1
def offsetB (l : ℕ) (up : Bool) : ℕ := if up then 0 else l + 1
def cutAt (l b : ℕ) (up : Bool) : ℕ := if up then b + 1 else l + 1

def liftA (b : ℕ) (up : Bool) (x : ℕ) := offsetA b up + x
def liftB (l : ℕ) (up : Bool) (x : ℕ) := if x = 0 then 0 else offsetB l up + x

lemma liftA_mono (b : ℕ) (up : Bool) : StrictMono (liftA b up) :=
  fun _ _ h => Nat.add_lt_add_left h _

lemma liftB_mono (l : ℕ) (up : Bool) : StrictMono (liftB l up) := by
  intro x y hxy
  by_cases hx : x = 0
  · subst x
    simp [liftB, hxy.ne']
    omega
  · simp [liftB, hx, (Nat.zero_lt_of_ne_zero hx).trans hxy |>.ne']
    exact hxy

abbrev rooted (n : ℕ) :=
  {u : Equiv.Perm (Fin n) // height u 0 = 0 ∧ nc n (height u)}

abbrev rootedCut (m b : ℕ) :=
  {u : Equiv.Perm (Fin (2 * m + b + 2)) //
    height u 0 = 0 ∧ nc (2 * m + b + 2) (height u) ∧
      ∀ i, i + 1 < 2 * m + b + 2 →
        (Between (height u 1) (height u i) (height u (i + 1)) ↔ i = 2 * m + 1)}

abbrev pieces (m b : ℕ) := Σ up : Bool, Chart m up × rooted (b + 1)

lemma height_injOn {n : ℕ} (u : Equiv.Perm (Fin n)) : InjOn (height u) (Iio n) :=
  fun _ hi _ hj h => height_inj u (mem_Iio.mp hi) (mem_Iio.mp hj) h

lemma height_pos {n : ℕ} (u : Equiv.Perm (Fin n)) (h0 : height u 0 = 0)
    (i : ℕ) (hi : 0 < i) (hin : i < n) : 0 < height u i := by
  by_contra! hn
  have he : height u i = height u 0 := by omega
  have := height_inj u hin (show 0 < n by omega) he
  omega

noncomputable def asPerm {n : ℕ} (p : ℕ → ℕ) (hbound : ∀ i < n, p i < n)
    (hinj : InjOn p (Iio n)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i : Fin n => (⟨p i.val, hbound i.val i.isLt⟩ : Fin n)) (by
    apply Finite.injective_iff_bijective.mp
    intro i j he
    exact Fin.ext (hinj i.isLt j.isLt (congrArg Fin.val he)))

lemma asPerm_height {n : ℕ} (p : ℕ → ℕ) (hbound : ∀ i < n, p i < n)
    (hinj : InjOn p (Iio n)) (i : ℕ) (hi : i < n) :
    height (asPerm p hbound hinj) i = p i := by
  rw [height_eq _ hi]; rfl

lemma perm_ext_height {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : ∀ i < n, height u i = height v i) : u = v :=
  Equiv.ext fun i => Fin.ext (by simpa only [height_at] using h i.val i.isLt)

def glueHeight {m b : ℕ} (p : pieces m b) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then cutAt (2 * m) b p.1
  else if i < 2 * m + 2 then liftA b p.1 (height p.2.1.val (i - 2))
  else liftB (2 * m) p.1 (height p.2.2.val (i - (2 * m + 1)))

lemma glue_cut {m b : ℕ} (p : pieces m b) :
    glueHeight p 1 = cutAt (2 * m) b p.1 := by simp [glueHeight]

lemma glue_A {m b : ℕ} (p : pieces m b) (i : ℕ) (hi : i < 2 * m) :
    segmentA (glueHeight p) i = liftA b p.1 (height p.2.1.val i) := by
  have h1 : i + 2 ≠ 1 := by omega
  simp [segmentA, glueHeight, h1, Nat.add_lt_add_right hi]

lemma glue_B {m b : ℕ} (p : pieces m b) (i : ℕ) :
    segmentB (2 * m) (glueHeight p) i = liftB (2 * m) p.1 (height p.2.2.val i) := by
  by_cases hi : i = 0
  · subst i
    simp [segmentB, glueHeight, liftB, p.2.2.property.1]
  · have h0 : 2 * m + 1 + i ≠ 0 := by omega
    have h1 : 2 * m + 1 + i ≠ 1 := by omega
    have h2 : ¬ (2 * m + 1 + i < 2 * m + 2) := by omega
    simp [segmentB, glueHeight, hi, h1, h2]

lemma glue_pos_bound {m b : ℕ} (p : pieces m b) (i : ℕ)
    (hi : i < 2 * m + b + 2) : glueHeight p i < 2 * m + b + 2 := by
  by_cases hi0 : i = 0
  · subst i
    simp [glueHeight]
  by_cases hi1 : i = 1
  · subst i
    rw [glue_cut]
    by_cases hp : p.1 = true <;> simp [cutAt, hp]
  by_cases hiA : i < 2 * m + 2
  · have he := glue_A p (i - 2) (by omega)
    rw [segmentA, Nat.sub_add_cancel (by omega : 2 ≤ i)] at he
    rw [he]
    have h := height_lt p.2.1.val (show i - 2 < 2 * m by omega)
    by_cases hp : p.1 = true <;> simp [liftA, offsetA, hp] <;> omega
  · have hd : i - (2 * m + 1) ≠ 0 := by omega
    have he := glue_B p (i - (2 * m + 1))
    rw [segmentB, if_neg hd, Nat.add_sub_of_le (by omega : 2 * m + 1 ≤ i)] at he
    rw [he]
    have h := height_lt p.2.2.val (show i - (2 * m + 1) < b + 1 by omega)
    by_cases hp : p.1 = true <;> simp [liftB, offsetB, hp] <;> split_ifs <;> omega

lemma glue_cuts {m b : ℕ} (p : pieces m b) : Cuts (2 * m) b p.1 (glueHeight p) := by
  refine ⟨by simp [glueHeight], ?_, ?_, ?_⟩
  · intro i hi hin
    by_cases hi1 : i = 1
    · subst i
      rw [glue_cut]
      by_cases hp : p.1 = true <;> simp [cutAt, hp]
    by_cases hiA : i < 2 * m + 2
    · have he := glue_A p (i - 2) (by omega)
      rw [segmentA, Nat.sub_add_cancel (by omega : 2 ≤ i)] at he
      rw [he]
      by_cases hp : p.1 = true <;> simp [liftA, offsetA, hp]
    · have hd : i - (2 * m + 1) ≠ 0 := by omega
      have he := glue_B p (i - (2 * m + 1))
      rw [segmentB, if_neg hd, Nat.add_sub_of_le (by omega : 2 * m + 1 ≤ i)] at he
      rw [he]
      have h := height_pos p.2.2.val p.2.2.property.1 _ (by omega : 0 < i - (2 * m + 1))
        (by omega : i - (2 * m + 1) < b + 1)
      simp [liftB, h.ne']
      omega
  · intro i hi hin
    have he := glue_A p (i - 2) (by omega)
    rw [segmentA, Nat.sub_add_cancel hi] at he
    rw [glue_cut, he]
    have h := height_lt p.2.1.val (show i - 2 < 2 * m by omega)
    by_cases hp : p.1 = true <;> simp [Orient, cutAt, liftA, offsetA, hp] <;> omega
  · intro i hi hin
    have hd : i - (2 * m + 1) ≠ 0 := by omega
    have he := glue_B p (i - (2 * m + 1))
    rw [segmentB, if_neg hd, Nat.add_sub_of_le (by omega : 2 * m + 1 ≤ i)] at he
    rw [glue_cut, he]
    have hh : i - (2 * m + 1) < b + 1 := by omega
    have h := height_lt p.2.2.val hh
    have hpos := height_pos p.2.2.val p.2.2.property.1 _ (by omega : 0 < i - (2 * m + 1)) hh
    by_cases hp : p.1 = true <;> simp [Orient, cutAt, liftB, offsetB, hp, hpos.ne'] <;> omega

lemma glue_inj {m b : ℕ} (p : pieces m b) :
    InjOn (glueHeight p) (Iio (2 * m + b + 2)) := by
  have hc := glue_cuts p
  intro i hi j hj he
  have hi' := mem_Iio.mp hi
  have hj' := mem_Iio.mp hj
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi he.symm hj' hi' (by omega)).symm
  by_cases h : i = j
  · exact h
  have hij' : i < j := lt_of_le_of_ne hij h
  exfalso
  by_cases hi0 : i = 0
  · subst i
    have hn := hc.2.1 j (by omega) hj'
    rw [hc.1] at he
    omega
  by_cases hi1 : i = 1
  · subst i
    rcases lt_or_ge j (2 * m + 2) with hjA | hjB
    · have hn := hc.2.2.1 j (by omega) hjA
      cases hp : p.1 <;> simp [Orient, hp] at hn <;> omega
    · have hn := hc.2.2.2 j hjB hj'
      cases hp : p.1 <;> simp [Orient, hp] at hn <;> omega
  by_cases hiA : i < 2 * m + 2
  · by_cases hjA : j < 2 * m + 2
    · have hAi := glue_A p (i - 2) (by omega)
      have hAj := glue_A p (j - 2) (by omega)
      rw [segmentA, Nat.sub_add_cancel (by omega : 2 ≤ i)] at hAi
      rw [segmentA, Nat.sub_add_cancel (by omega : 2 ≤ j)] at hAj
      rw [hAi, hAj] at he
      have hh := height_inj p.2.1.val (show i - 2 < 2 * m by omega)
        (show j - 2 < 2 * m by omega) ((liftA_mono b p.1).injective he)
      omega
    · have hAi := hc.2.2.1 i (by omega) hiA
      have hBj := hc.2.2.2 j (by omega) hj'
      cases hp : p.1 <;> simp [Orient, hp] at hAi hBj <;> omega
  · have hBi := glue_B p (i - (2 * m + 1))
    have hBj := glue_B p (j - (2 * m + 1))
    rw [segmentB, if_neg (show i - (2 * m + 1) ≠ 0 by omega),
      Nat.add_sub_of_le (by omega : 2 * m + 1 ≤ i)] at hBi
    rw [segmentB, if_neg (show j - (2 * m + 1) ≠ 0 by omega),
      Nat.add_sub_of_le (by omega : 2 * m + 1 ≤ j)] at hBj
    rw [hBi, hBj] at he
    have hh := height_inj p.2.2.val (show i - (2 * m + 1) < b + 1 by omega)
      (show j - (2 * m + 1) < b + 1 by omega) ((liftB_mono (2 * m) p.1).injective he)
    omega

lemma glue_rules {m b : ℕ} (hm : 0 < m) (p : pieces m b) :
    cutRules (2 * m) b p.1 (glueHeight p) := by
  have hA := glue_A p
  have hB := glue_B p
  have he0 := hA 0 (by omega)
  have he1 := hA (2 * m - 1) (by omega)
  exact ⟨(nc_relabel (liftA_mono b p.1) hA).mpr p.2.1.property.1.1,
    (exposed_relabel (liftA_mono b p.1) hA he0).mpr p.2.1.property.1.2.1,
    (exposed_relabel (liftA_mono b p.1) hA he1).mpr p.2.1.property.1.2.2,
    by rw [he0, he1, orient_relabel (liftA_mono b p.1)]; exact p.2.1.property.2,
    (nc_relabel (liftB_mono (2 * m) p.1) (fun i _ => hB i)).mpr p.2.2.property.2⟩

noncomputable def glue {m b : ℕ} (hm : 0 < m) (hb : 0 < b) (p : pieces m b) : rootedCut m b := by
  let u := asPerm (glueHeight p) (glue_pos_bound p) (glue_inj p)
  have he (i : ℕ) (hi : i < 2 * m + b + 2) : height u i = glueHeight p i :=
    asPerm_height _ _ _ i hi
  have hn := cut_nc_reverse (p := glueHeight p) (by omega) (by omega) hb
    (glue_cuts p) (glue_inj p) (glue_rules hm p)
  refine ⟨u, by rw [he 0 (by omega), (glue_cuts p).1], ?_, ?_⟩
  · intro i j hi hj hd
    rw [he i (by omega), he (i + 1) hi, he j (by omega), he (j + 1) hj]
    exact hn i j hi hj hd
  · intro i hi
    rw [he 1 (by omega), he i (by omega), he (i + 1) hi]
    exact cuts_cover (by omega) hb (glue_cuts p) i hi

lemma glue_hei {m b : ℕ} (hm : 0 < m) (hb : 0 < b) (p : pieces m b) (i : ℕ)
    (hi : i < 2 * m + b + 2) : height (glue hm hb p).val i = glueHeight p i :=
  asPerm_height _ (glue_pos_bound p) (glue_inj p) i hi

lemma glue_injective {m b : ℕ} (hm : 0 < m) (hb : 0 < b) : Injective (glue hm hb) := by
  rintro ⟨e, A, B⟩ ⟨e', A', B'⟩ h
  have hfr (i : ℕ) (hi : i < 2 * m + b + 2) :
      glueHeight ⟨e, A, B⟩ i = glueHeight ⟨e', A', B'⟩ i := by
    calc
      _ = height (glue hm hb ⟨e, A, B⟩).val i := (glue_hei hm hb _ i hi).symm
      _ = height (glue hm hb ⟨e', A', B'⟩).val i := congrArg (fun u : rootedCut m b => height u.val i) h
      _ = _ := glue_hei hm hb _ i hi
  have he : e = e' := by
    have hA := glue_cuts (⟨e, A, B⟩ : pieces m b)
    have hA' := glue_cuts (⟨e', A', B'⟩ : pieces m b)
    have hs := hA.2.2.1 2 (by omega) (by omega)
    have hs' := hA'.2.2.1 2 (by omega) (by omega)
    rw [hfr 1 (by omega), hfr 2 (by omega)] at hs
    cases e <;> cases e' <;> simp [Orient] at hs hs' ⊢ <;> omega
  subst e'
  have hAe : A = A' := by
    apply Subtype.ext
    apply perm_ext_height
    intro i hi
    have h := hfr (i + 2) (by omega)
    change segmentA (glueHeight ⟨e, A, B⟩) i = segmentA (glueHeight ⟨e, A', B'⟩) i at h
    rw [glue_A _ i hi, glue_A _ i hi] at h
    exact (liftA_mono b e).injective h
  have hBe : B = B' := by
    apply Subtype.ext
    apply perm_ext_height
    intro i hi
    by_cases h0 : i = 0
    · subst i
      rw [B.property.1, B'.property.1]
    have h := hfr (2 * m + 1 + i) (by omega)
    have hh : segmentB (2 * m) (glueHeight ⟨e, A, B⟩) i =
        segmentB (2 * m) (glueHeight ⟨e, A', B'⟩) i := by
      simpa only [segmentB, if_neg h0] using h
    rw [glue_B, glue_B] at hh
    exact (liftB_mono (2 * m) e).injective hh
  rw [hAe, hBe]

lemma cardinal_below {n c : ℕ} {f : Fin n → ℕ} (hf : Injective f) (h : ∀ i, f i < c) : n ≤ c := by
  simpa using Fintype.card_le_of_injective (fun i : Fin n => (⟨f i, h i⟩ : Fin c))
    (fun i j he => hf (congrArg Fin.val he))

lemma cardinal_above {n N c : ℕ} {f : Fin n → ℕ} (hf : Injective f)
    (h : ∀ i, c < f i) (hN : ∀ i, f i < N) : n ≤ N - (c + 1) := by
  apply cardinal_below (f := fun i => f i - (c + 1))
  · intro i j he
    have hi := h i
    have hj := h j
    apply hf
    change f i - (c + 1) = f j - (c + 1) at he
    omega
  · intro i
    have hi := h i
    have hNi := hN i
    omega

lemma cut_position {m b : ℕ} {e : Bool} (u : rootedCut m b)
    (hc : Cuts (2 * m) b e (height u.val)) :
    height u.val 1 = cutAt (2 * m) b e := by
  let c := height u.val 1
  let l := 2 * m
  let N := l + b + 2
  have hcn : c < N := height_lt u.val (show 1 < 2 * m + b + 2 by omega)
  cases e with
  | false =>
    let A (i : Fin (l + 1)) : ℕ := height u.val (if i.val = 0 then 0 else i.val + 1)
    let B (i : Fin b) : ℕ := height u.val (l + 2 + i.val)
    have hAi : Injective A := by
      intro i j he
      have hi := i.isLt
      have hj := j.isLt
      unfold A at he
      have h := height_inj u.val (i := if i.val = 0 then 0 else i.val + 1)
        (j := if j.val = 0 then 0 else j.val + 1) (by split_ifs <;> omega)
        (by split_ifs <;> omega) he
      exact Fin.ext (by split_ifs at h <;> omega)
    have hBi : Injective B := by
      intro i j he
      have hi := i.isLt
      have hj := j.isLt
      have h := height_inj u.val (i := l + 2 + i.val) (j := l + 2 + j.val)
        (by omega) (by omega) he
      exact Fin.ext (by omega)
    have hAc : ∀ i, A i < c := by
      intro i
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · have hp := hc.2.1 1 (by omega) (by omega)
        change height u.val (if i.val = 0 then 0 else i.val + 1) < c
        rw [if_pos h0, hc.1]
        exact hp
      · change height u.val (if i.val = 0 then 0 else i.val + 1) < c
        rw [if_neg h0]
        exact hc.2.2.1 (i.val + 1) (by omega) (by omega)
    have hBc : ∀ i, c < B i := by
      intro i
      have hi := i.isLt
      simpa [B, l, c, Orient] using hc.2.2.2 (l + 2 + i.val) (by omega) (by omega)
    have hBN : ∀ i, B i < N := fun i => height_lt u.val (by have := i.isLt; omega)
    have ha := cardinal_below hAi hAc
    have hb := cardinal_above hBi hBc hBN
    change c = l + 1
    change l + 1 ≤ c at ha
    change b ≤ l + b + 2 - (c + 1) at hb
    change c < l + b + 2 at hcn
    omega
  | true =>
    let A (i : Fin l) : ℕ := height u.val (i.val + 2)
    let B (i : Fin (b + 1)) : ℕ := segmentB l (height u.val) i.val
    have hAi : Injective A := by
      intro i j he
      have hi := i.isLt
      have hj := j.isLt
      have h := height_inj u.val (i := i.val + 2) (j := j.val + 2) (by omega) (by omega) he
      exact Fin.ext (by omega)
    have hBi : Injective B := by
      intro i j he
      have hi := i.isLt
      have hj := j.isLt
      unfold B segmentB at he
      have h := height_inj u.val (i := if i.val = 0 then 0 else l + 1 + i.val)
        (j := if j.val = 0 then 0 else l + 1 + j.val) (by split_ifs <;> omega)
        (by split_ifs <;> omega) (by split_ifs at * <;> exact he)
      exact Fin.ext (by split_ifs at h <;> omega)
    have hAc : ∀ i, c < A i := by
      intro i
      have hi := i.isLt
      simpa [A, c, Orient] using hc.2.2.1 (i.val + 2) (by omega) (by omega)
    have hAN : ∀ i, A i < N := fun i => height_lt u.val (by have := i.isLt; omega)
    have hBc : ∀ i, B i < c := by
      intro i
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · have hp := hc.2.1 1 (by omega) (by omega)
        unfold B segmentB
        rw [if_pos h0, hc.1]
        exact hp
      · unfold B segmentB
        rw [if_neg h0]
        exact hc.2.2.2 (l + 1 + i.val) (by omega) (by omega)
    have ha := cardinal_above hAi hAc hAN
    have hb := cardinal_below hBi hBc
    change c = b + 1
    change l ≤ l + b + 2 - (c + 1) at ha
    change b + 1 ≤ c at hb
    change c < l + b + 2 at hcn
    omega

lemma glue_surjective {m b : ℕ} (hm : 0 < m) (hb : 0 < b) : Surjective (glue hm hb) := by
  intro u
  let p := height u.val
  let l := 2 * m
  have hp0 : p 0 = 0 := u.property.1
  obtain ⟨e, hc⟩ := cut_classify (l := l) (b := b) (by dsimp [l]; omega) hb hp0
    (height_pos u.val hp0) (height_injOn u.val) u.property.2.2
  have hc1 : p 1 = cutAt l b e := cut_position u hc
  have hr := cut_nc_forward (by dsimp [l]; omega) (by dsimp [l]; omega) hb hc
    (height_injOn u.val) u.property.2.1
  let A (i : ℕ) := segmentA p i - offsetA b e
  let B (i : ℕ) := if i = 0 then 0 else segmentB l p i - offsetB l e
  have ha (i : ℕ) (hi : i < l) : offsetA b e ≤ segmentA p i ∧ A i < l := by
    have hh := hc.2.2.1 (i + 2) (by omega) (by omega)
    have hp := height_lt u.val (show i + 2 < l + b + 2 by omega)
    change p (i + 2) < l + b + 2 at hp
    have hpos := hc.2.1 (i + 2) (by omega) (by omega)
    cases e <;> simp [Orient, cutAt, offsetA, A, segmentA] at hc1 hh ⊢ <;> omega
  have hb' (i : ℕ) (hi0 : 0 < i) (hi : i < b + 1) :
      offsetB l e < segmentB l p i ∧ B i < b + 1 := by
    have hh := hc.2.2.2 (l + 1 + i) (by omega) (by omega)
    have hp := height_lt u.val (show l + 1 + i < l + b + 2 by omega)
    change p (l + 1 + i) < l + b + 2 at hp
    have hpos := hc.2.1 (l + 1 + i) (by omega) (by omega)
    cases e <;> simp [Orient, cutAt, offsetB, B, segmentB, hi0.ne'] at hc1 hh ⊢ <;> omega
  have hA (i : ℕ) (hi : i < l) : segmentA p i = liftA b e (A i) := by
    have h := (ha i hi).1
    unfold A liftA
    omega
  have hB (i : ℕ) (hi : i < b + 1) : segmentB l p i = liftB l e (B i) := by
    by_cases hi0 : i = 0
    · subst i; simp [segmentB, B, liftB, hp0]
    · have h := (hb' i (Nat.zero_lt_of_ne_zero hi0) hi).1
      have hne : segmentB l p i - offsetB l e ≠ 0 := by omega
      simp [B, liftB, hi0, hne]
      omega
  have hAi : InjOn A (Iio l) := by
    intro i hi j hj he
    have hh : p (i + 2) = p (j + 2) := by
      change segmentA p i = segmentA p j
      rw [hA i hi, hA j hj, he]
    have h := height_inj u.val (i := i + 2) (j := j + 2)
      (show i + 2 < l + b + 2 by have := mem_Iio.mp hi; omega)
      (show j + 2 < l + b + 2 by have := mem_Iio.mp hj; omega) hh
    omega
  have hBi : InjOn B (Iio (b + 1)) := by
    intro i hi j hj he
    have hi' := mem_Iio.mp hi
    have hj' := mem_Iio.mp hj
    have hh : segmentB l p i = segmentB l p j := by rw [hB i hi', hB j hj', he]
    unfold segmentB at hh
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · rw [if_pos hi0, if_neg hj0, hp0] at hh
      have := hc.2.1 (l + 1 + j) (by omega) (by omega)
      omega
    · rw [if_neg hi0, if_pos hj0, hp0] at hh
      have := hc.2.1 (l + 1 + i) (by omega) (by omega)
      omega
    · rw [if_neg hi0, if_neg hj0] at hh
      have h := height_inj u.val (i := l + 1 + i) (j := l + 1 + j)
        (show l + 1 + i < l + b + 2 by omega) (show l + 1 + j < l + b + 2 by omega) hh
      omega
  let v := asPerm A (fun i hi => (ha i hi).2) hAi
  let w := asPerm B (fun i hi => by
    by_cases h : i = 0
    · subst i; simp [B]
    · exact (hb' i (Nat.zero_lt_of_ne_zero h) hi).2) hBi
  have hvl (i : ℕ) (hi : i < l) : height v i = A i := asPerm_height _ _ _ _ hi
  have hwl (i : ℕ) (hi : i < b + 1) : height w i = B i := asPerm_height _ _ _ _ hi
  have hAu (i : ℕ) (hi : i < l) : segmentA p i = liftA b e (height v i) := by rw [hvl i hi, hA i hi]
  have hBu (i : ℕ) (hi : i < b + 1) : segmentB l p i = liftB l e (height w i) := by rw [hwl i hi, hB i hi]
  have hnc := (nc_relabel (liftA_mono b e) hAu).mp hr.1
  have hExp0 := (exposed_relabel (liftA_mono b e) hAu (hAu 0 (by dsimp [l]; omega))).mp hr.2.1
  have hExp1 := (exposed_relabel (liftA_mono b e) hAu (hAu (l - 1) (by dsimp [l]; omega))).mp hr.2.2.1
  have hor := hr.2.2.2.1
  rw [hAu 0 (by dsimp [l]; omega), hAu (l - 1) (by dsimp [l]; omega), orient_relabel (liftA_mono b e)] at hor
  have hrootw : height w 0 = 0 := by rw [hwl 0 (by omega)]; simp [B]
  let r : pieces m b := ⟨e, ⟨v, ⟨hnc, hExp0, hExp1⟩, hor⟩,
    ⟨w, hrootw, (nc_relabel (liftB_mono l e) hBu).mp hr.2.2.2.2⟩⟩
  refine ⟨r, Subtype.ext (perm_ext_height fun i hi => ?_)⟩
  rw [glue_hei hm hb r i hi]
  by_cases hi0 : i = 0
  · subst i
    simpa [glueHeight] using hp0.symm
  by_cases hi1 : i = 1
  · subst i
    exact (glue_cut r).trans hc1.symm
  by_cases hiA : i < l + 2
  · have h := glue_A r (i - 2) (by omega)
    have ht := hAu (i - 2) (by omega)
    rw [segmentA, Nat.sub_add_cancel (by omega : 2 ≤ i)] at h ht
    exact h.trans ht.symm
  · have h := glue_B r (i - (l + 1))
    have ht := hBu (i - (l + 1)) (by omega)
    have hneq : i - (l + 1) ≠ 0 := by omega
    rw [segmentB, if_neg hneq, Nat.add_sub_of_le (by omega : l + 1 ≤ i)] at h ht
    exact h.trans ht.symm

def foldList {n : ℕ} (u : Equiv.Perm (Fin n)) : List ℕ := List.ofFn (fun i => (u i).val)

lemma foldList_len {n : ℕ} (u : Equiv.Perm (Fin n)) : (foldList u).length = n :=
  List.length_ofFn

lemma foldList_at {n : ℕ} (u : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    (foldList u)[i]! = height u i := by
  let f (j : Fin n) := (u j).val
  change (List.ofFn f)[i]! = _
  have hi' : i < (List.ofFn f).length := by simpa
  rw [getElem!_pos (List.ofFn f) i hi', List.getElem_ofFn, height_eq u hi]

def listRoot {n : ℕ} (hn : 0 < n) (u : rooted n) : {p : List ℕ // RootedFolding n p} := by
  refine ⟨foldList u.val, foldList_len _, ?_, ?_, ?_, ?_⟩
  · exact List.nodup_ofFn_ofInjective (Fin.val_injective.comp u.val.injective)
  · intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    exact (u.val i).isLt
  · rw [foldList_at u.val hn]
    exact u.property.1
  · intro i j hi hj hd
    rw [foldList_at _ (show i < n by omega), foldList_at _ hi,
      foldList_at _ (show j < n by omega), foldList_at _ hj]
    exact u.property.2 i j hi hj hd

lemma listRoot_bijective {n : ℕ} (hn : 0 < n) : Bijective (listRoot hn) := by
  constructor
  · intro u v h
    apply Subtype.ext
    apply perm_ext_height
    intro i hi
    rw [← foldList_at u.val hi, ← foldList_at v.val hi]
    have hh : foldList u.val = foldList v.val := congrArg Subtype.val h
    rw [hh]
  · rintro ⟨p, hlen, hnd, hall, h0, hnc⟩
    let f (i : ℕ) := p[i]!
    have hlim (i : ℕ) (hi : i < n) : f i < n := by
      have hip : i < p.length := by omega
      unfold f
      rw [getElem!_pos p i hip]
      exact hall _ (List.getElem_mem hip)
    have hj : InjOn f (Iio n) := by
      intro i hi j hj he
      have hip : i < p.length := by have := mem_Iio.mp hi; omega
      have hjp : j < p.length := by have := mem_Iio.mp hj; omega
      unfold f at he
      rw [getElem!_pos p i hip, getElem!_pos p j hjp] at he
      exact hnd.getElem_inj_iff.mp he
    let v := asPerm f hlim hj
    have hv (i : ℕ) (hi : i < n) : height v i = p[i]! := asPerm_height _ _ _ _ hi
    let r : rooted n := ⟨v, (hv 0 hn).trans h0, by
      intro i j hi hj hd
      rw [hv i (by omega), hv (i + 1) hi, hv j (by omega), hv (j + 1) hj]
      exact hnc i j hi hj hd⟩
    refine ⟨r, Subtype.ext ?_⟩
    change foldList v = p
    apply List.ext_getElem ((foldList_len v).trans hlen.symm)
    intro i hi hi'
    have hie : i < n := by rw [foldList_len] at hi; exact hi
    rw [← getElem!_pos (foldList v) i hi, ← getElem!_pos p i hi', foldList_at v hie, hv i hie]

noncomputable def rootedListEquiv {n : ℕ} (hn : 0 < n) :
    rooted n ≃ {p : List ℕ // RootedFolding n p} :=
  Equiv.ofBijective (listRoot hn) (listRoot_bijective hn)

def coverP (n k : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ i, i + 1 < n → (Between (p 1) (p i) (p (i + 1)) ↔ i = k)

lemma cover_equiv_list {n k : ℕ} (hn : 1 < n) (u : rooted n) :
    coverP n k (height u.val) ↔ coverP n k (fun i => (foldList u.val)[i]!) := by
  unfold coverP
  constructor <;> intro h i hi
  · change Between (foldList u.val)[1]! (foldList u.val)[i]! (foldList u.val)[i + 1]! ↔ i = k
    rw [foldList_at _ hn, foldList_at _ (show i < n by omega), foldList_at _ hi]
    exact h i hi
  · have hh := h i hi
    change Between (foldList u.val)[1]! (foldList u.val)[i]! (foldList u.val)[i + 1]! ↔ i = k at hh
    rw [foldList_at _ hn, foldList_at _ (show i < n by omega), foldList_at _ hi] at hh
    exact hh

noncomputable def coveredListEquiv (m b : ℕ) :
    rootedCut m b ≃ {p : List ℕ // RootedFolding (2 * m + b + 2) p ∧
      coverP (2 * m + b + 2) (2 * m + 1) (fun i => p[i]!)} := by
  let n := 2 * m + b + 2
  let k := 2 * m + 1
  let R (u : Equiv.Perm (Fin n)) := height u 0 = 0 ∧ nc n (height u)
  let C (u : Equiv.Perm (Fin n)) := coverP n k (height u)
  let Q (v : List ℕ) := RootedFolding n v
  let D (v : List ℕ) := coverP n k (fun i => v[i]!)
  have hn : 1 < n := by dsimp [n]; omega
  let e₁ := Equiv.subtypeEquivRight (fun u : Equiv.Perm (Fin n) =>
    show (height u 0 = 0 ∧ nc n (height u) ∧ C u) ↔ R u ∧ C u from and_assoc.symm)
  let e₂ := (Equiv.subtypeSubtypeEquivSubtypeInter R C).symm
  let e₃ := (rootedListEquiv hn.pos).subtypeEquiv (p := fun u : rooted n => C u.val)
    (q := fun v : {v // Q v} => D v.val) (fun u => cover_equiv_list hn u)
  let e₄ := Equiv.subtypeSubtypeEquivSubtypeInter Q D
  exact e₁.trans (e₂.trans (e₃.trans e₄))

lemma count_foldings {m b : ℕ} (hm : 0 < m) (hb : 0 < b) :
    coveredCount (2 * m + b + 2) (m + 1) = 2 * semiMeanders (b + 1) * meanders m := by
  let F := {p : List ℕ // RootedFolding (2 * m + b + 2) p ∧
    coverP (2 * m + b + 2) (2 * m + 1) (fun i => p[i]!)}
  have hF : coveredCount (2 * m + b + 2) (m + 1) = Nat.card F := by
    have he : {p : List ℕ | RootedFolding (2 * m + b + 2) p ∧
        ∀ i, i + 1 < 2 * m + b + 2 →
          (Between p[1]! p[i]! p[i + 1]! ↔ i + 1 = 2 * (m + 1))} =
        {p : List ℕ | RootedFolding (2 * m + b + 2) p ∧
          coverP (2 * m + b + 2) (2 * m + 1) (fun i => p[i]!)} := by
      ext p
      change (_ ∧ ∀ i, i + 1 < 2 * m + b + 2 → (_ ↔ i + 1 = 2 * (m + 1))) ↔
        (_ ∧ ∀ i, i + 1 < 2 * m + b + 2 → (_ ↔ i = 2 * m + 1))
      simp only [show ∀ i : ℕ, i + 1 = 2 * (m + 1) ↔ i = 2 * m + 1 from fun _ => by omega]
    rw [coveredCount, he]
    rfl
  let G := {p : Wire m // goodWire p}
  have hG : Nat.card G = meanders m := rfl
  have hS : Nat.card (rooted (b + 1)) = semiMeanders (b + 1) :=
    Nat.card_congr (rootedListEquiv (show 0 < b + 1 by omega))
  let e₁ := coveredListEquiv m b
  let e₂ := Equiv.ofBijective (glue hm hb) ⟨glue_injective hm hb, glue_surjective hm hb⟩
  let e₃ : pieces m b ≃ Bool × (G × rooted (b + 1)) :=
    Equiv.sigmaEquivProdOfEquiv (fun up => (chartEquiv hm up).prodCongr (Equiv.refl _))
  calc
    _ = Nat.card F := hF
    _ = Nat.card (rootedCut m b) := Nat.card_congr e₁.symm
    _ = Nat.card (pieces m b) := Nat.card_congr e₂.symm
    _ = Nat.card (Bool × (G × rooted (b + 1))) := Nat.card_congr e₃
    _ = _ := by
      rw [Nat.card_prod, Nat.card_prod, hG, hS, Nat.card_eq_fintype_card, Fintype.card_bool]
      ring

end OMA.X_oeis_a378944

open OMA.S_oeis_a378944 OMA.X_oeis_a378944

theorem OMA.solution : type_of% @OMA.S_oeis_a378944.main := by
  intro n k hk hn
  let m := k - 1
  let b := n - 2 * k
  have hm : 0 < m := by dsimp [m]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hn' : n = 2 * m + b + 2 := by dsimp [m, b]; omega
  have hk' : k = m + 1 := by dsimp [m]; omega
  have h : n + 1 - 2 * k = b + 1 := by dsimp [b]; omega
  have he := count_foldings hm hb
  rw [← hn', ← hk'] at he
  rw [h]
  exact he
