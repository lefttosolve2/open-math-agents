import OMAStatements.S_mo_232317
import Mathlib

namespace Mo232317

open OMA.S_mo_232317

/-! ### Section 1: Basic grid coordinates, `maxCoord`, `lastMax`, `drop`, `ins` -/

def maxCoord {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  Finset.univ.sup x

lemma le_maxCoord {n : ℕ} (x : Fin n → ℕ) (i : Fin n) : x i ≤ maxCoord x :=
  Finset.le_sup (f := x) (Finset.mem_univ i)

lemma maxCoord_le_iff {n : ℕ} {x : Fin n → ℕ} {M : ℕ} :
    maxCoord x ≤ M ↔ ∀ i, x i ≤ M := by
  simp [maxCoord, Finset.sup_le_iff]

lemma maxCoord_lt_iff {n : ℕ} {x : Fin n → ℕ} {M : ℕ} (hM : 0 < M) :
    maxCoord x < M ↔ ∀ i, x i < M := by
  constructor
  · intro h i
    exact lt_of_le_of_lt (le_maxCoord x i) h
  · intro h
    have : maxCoord x ≤ M - 1 := maxCoord_le_iff.mpr (fun i => Nat.le_sub_one_of_lt (h i))
    omega

lemma exists_eq_maxCoord {n : ℕ} (x : Fin (n + 1) → ℕ) : ∃ i, x i = maxCoord x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  refine ⟨i, le_antisymm (le_maxCoord x i) ?_⟩
  exact maxCoord_le_iff.mpr (fun j => hi j (Finset.mem_univ j))

lemma maxCoord_zero (n : ℕ) : maxCoord (0 : Fin n → ℕ) = 0 := by
  exact Nat.eq_zero_of_le_zero (maxCoord_le_iff.mpr (fun _ => le_refl 0))

lemma maxCoord_eq_zero_iff {n : ℕ} {x : Fin n → ℕ} : maxCoord x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi := le_maxCoord x i
    rw [h] at hi
    exact Nat.eq_zero_of_le_zero hi
  · rintro rfl
    exact maxCoord_zero n

def lastMax {n : ℕ} (x : Fin (n + 1) → ℕ) : Fin (n + 1) :=
  (Finset.univ.filter (fun i => x i = maxCoord x)).max'
    (by
      obtain ⟨i, hi⟩ := exists_eq_maxCoord x
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)

lemma apply_lastMax {n : ℕ} (x : Fin (n + 1) → ℕ) : x (lastMax x) = maxCoord x := by
  unfold lastMax
  exact (Finset.mem_filter.mp (Finset.max'_mem (Finset.univ.filter (fun i => x i = maxCoord x)) _)).2

lemma le_lastMax_of_eq {n : ℕ} (x : Fin (n + 1) → ℕ) {i : Fin (n + 1)}
    (hi : x i = maxCoord x) : i ≤ lastMax x := by
  unfold lastMax
  exact Finset.le_max' (Finset.univ.filter (fun r => x r = maxCoord x)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

lemma lt_maxCoord_of_lastMax_lt {n : ℕ} (x : Fin (n + 1) → ℕ) {i : Fin (n + 1)}
    (hi : lastMax x < i) : x i < maxCoord x := by
  have hle := le_maxCoord x i
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact not_le_of_gt hi (le_lastMax_of_eq x heq)

lemma lastMax_eq_iff {n : ℕ} {x : Fin (n + 1) → ℕ} {j : Fin (n + 1)} :
    lastMax x = j ↔ x j = maxCoord x ∧ ∀ i, j < i → x i < maxCoord x := by
  constructor
  · rintro rfl
    exact ⟨apply_lastMax x, fun i hi => lt_maxCoord_of_lastMax_lt x hi⟩
  · rintro ⟨hj, hlt⟩
    apply le_antisymm
    · by_contra h
      have hgt : j < lastMax x := lt_of_not_ge h
      have h1 := hlt (lastMax x) hgt
      rw [apply_lastMax x] at h1
      exact lt_irrefl _ h1
    · exact le_lastMax_of_eq x hj

abbrev drop {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℕ) : Fin n → ℕ :=
  fun r => x (i.succAbove r)

abbrev ins {n : ℕ} (i : Fin (n + 1)) (c : ℕ) (u : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.insertNth i c u

lemma ins_self {n : ℕ} (i : Fin (n + 1)) (c : ℕ) (u : Fin n → ℕ) :
    ins i c u i = c :=
  Fin.insertNth_apply_same (α := fun _ => ℕ) i c u

lemma ins_succAbove {n : ℕ} (i : Fin (n + 1)) (c : ℕ) (u : Fin n → ℕ) (r : Fin n) :
    ins i c u (i.succAbove r) = u r :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℕ) i c u r

lemma drop_ins {n : ℕ} (i : Fin (n + 1)) (c : ℕ) (u : Fin n → ℕ) :
    drop i (ins i c u) = u := by
  funext r
  exact ins_succAbove i c u r

lemma ins_drop {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℕ) :
    ins i (x i) (drop i x) = x := by
  funext r
  by_cases hr : r = i
  · rw [hr]
    exact ins_self i (x i) (drop i x)
  · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
    exact ins_succAbove i (x i) (drop i x) r'

lemma eq_of_drop_eq_of_apply_eq {n : ℕ} {i : Fin (n + 1)} {x y : Fin (n + 1) → ℕ}
    (h1 : x i = y i) (h2 : drop i x = drop i y) : x = y := by
  rw [← ins_drop i x, ← ins_drop i y, h1, h2]

lemma ins_injective {n : ℕ} (i : Fin (n + 1)) (c : ℕ) :
    Function.Injective (ins i c) := by
  intro u v h
  have := congrArg (drop i) h
  simpa [drop_ins] using this

lemma maxCoord_eq_max {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℕ) :
    maxCoord x = max (x i) (maxCoord (drop i x)) := by
  apply le_antisymm
  · refine maxCoord_le_iff.mpr (fun r => ?_)
    by_cases hr : r = i
    · subst hr
      exact le_max_left _ _
    · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
      exact le_trans (le_maxCoord (drop i x) r') (le_max_right _ _)
  · exact max_le (le_maxCoord x i)
      (maxCoord_le_iff.mpr (fun r' => le_maxCoord x (i.succAbove r')))

lemma succAbove_val {n : ℕ} (p : Fin (n + 1)) (r : Fin n) :
    (p.succAbove r).val = if r.val < p.val then r.val else r.val + 1 := by
  by_cases h : r.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt p r h]
    have hval : r.val < p.val := h
    simp [hval]
  · rw [Fin.succAbove_of_le_castSucc p r (le_of_not_gt h)]
    have hval : ¬ r.val < p.val := by
      intro hlt; exact h hlt
    simp [hval]

lemma succAbove_comm {n : ℕ} (i : Fin (n + 2)) (j' : Fin (n + 1)) :
    ∃ i' : Fin (n + 1), (i.succAbove j').succAbove i' = i ∧
      ∀ r : Fin n, (i.succAbove j').succAbove (i'.succAbove r) = i.succAbove (j'.succAbove r) := by
  let j := i.succAbove j'
  have hji : i ≠ j := (Fin.succAbove_ne i j').symm
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hji
  refine ⟨i', hi', fun r => ?_⟩
  apply Fin.ext
  have hj_val : j.val = if j'.val < i.val then j'.val else j'.val + 1 := succAbove_val i j'
  have hi'_val : i.val = if i'.val < j.val then i'.val else i'.val + 1 := by
    have := congrArg Fin.val hi'
    rw [succAbove_val] at this
    exact this.symm
  rw [succAbove_val j (i'.succAbove r), succAbove_val i' r,
      succAbove_val i (j'.succAbove r), succAbove_val j' r]
  split_ifs at hj_val hi'_val ⊢ <;> omega

/-! ### Section 2: The order `gridLt` on `Fin n → ℕ` -/

def gridLt : ∀ {n : ℕ}, (Fin n → ℕ) → (Fin n → ℕ) → Prop
  | 0, _, _ => False
  | _ + 1, x, y =>
    maxCoord x < maxCoord y ∨
      (maxCoord x = maxCoord y ∧
        (lastMax x < lastMax y ∨
          (lastMax x = lastMax y ∧ gridLt (drop (lastMax x) x) (drop (lastMax y) y))))

instance gridLtDec : ∀ {n : ℕ} (x y : Fin n → ℕ), Decidable (gridLt x y)
  | 0, _, _ => isFalse id
  | _ + 1, x, y => by
    unfold gridLt
    haveI := gridLtDec (drop (lastMax x) x) (drop (lastMax y) y)
    infer_instance

lemma gridLt_irrefl : ∀ {n : ℕ} (x : Fin n → ℕ), ¬ gridLt x x
  | 0, _ => id
  | _ + 1, x => by
    unfold gridLt
    rintro (h | ⟨_, h | ⟨_, h⟩⟩)
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
    · exact gridLt_irrefl _ h

lemma gridLt_trans : ∀ {n : ℕ} {x y z : Fin n → ℕ}, gridLt x y → gridLt y z → gridLt x z
  | 0, _, _, _, h, _ => False.elim h
  | _ + 1, x, y, z, hxy, hyz => by
    unfold gridLt at hxy hyz ⊢
    rcases hxy with hM1 | ⟨hM1, hp1 | ⟨hp1, hd1⟩⟩ <;>
      rcases hyz with hM2 | ⟨hM2, hp2 | ⟨hp2, hd2⟩⟩
    · exact Or.inl (lt_trans hM1 hM2)
    · exact Or.inl (hM2 ▸ hM1)
    · exact Or.inl (hM2 ▸ hM1)
    · exact Or.inl (hM1.symm ▸ hM2)
    · exact Or.inr ⟨hM1.trans hM2, Or.inl (lt_trans hp1 hp2)⟩
    · exact Or.inr ⟨hM1.trans hM2, Or.inl (hp2 ▸ hp1)⟩
    · exact Or.inl (hM1.symm ▸ hM2)
    · exact Or.inr ⟨hM1.trans hM2, Or.inl (hp1.symm ▸ hp2)⟩
    · exact Or.inr ⟨hM1.trans hM2, Or.inr ⟨hp1.trans hp2, gridLt_trans hd1 hd2⟩⟩

lemma gridLt_asymm {n : ℕ} {x y : Fin n → ℕ} (h : gridLt x y) : ¬ gridLt y x :=
  fun h' => gridLt_irrefl x (gridLt_trans h h')

lemma gridLt_trichotomous : ∀ {n : ℕ} (x y : Fin n → ℕ), gridLt x y ∨ x = y ∨ gridLt y x
  | 0, x, y => Or.inr (Or.inl (funext fun i => i.elim0))
  | _ + 1, x, y => by
    rcases lt_trichotomy (maxCoord x) (maxCoord y) with hM | hM | hM
    · exact Or.inl (Or.inl hM)
    · rcases lt_trichotomy (lastMax x) (lastMax y) with hp | hp | hp
      · exact Or.inl (Or.inr ⟨hM, Or.inl hp⟩)
      · rcases gridLt_trichotomous (drop (lastMax x) x) (drop (lastMax y) y) with hd | hd | hd
        · exact Or.inl (Or.inr ⟨hM, Or.inr ⟨hp, hd⟩⟩)
        · right; left
          have hval : x (lastMax x) = y (lastMax x) := by
            rw [apply_lastMax x, hM, hp, apply_lastMax y]
          have hdrop : drop (lastMax x) x = drop (lastMax x) y := by
            rwa [← hp] at hd
          exact eq_of_drop_eq_of_apply_eq hval hdrop
        · exact Or.inr (Or.inr (Or.inr ⟨hM.symm, Or.inr ⟨hp.symm, hd⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hM.symm, Or.inl hp⟩))
    · exact Or.inr (Or.inr (Or.inl hM))

lemma maxCoord_le_of_gridLt {n : ℕ} {x y : Fin n → ℕ} (h : gridLt x y) :
    maxCoord x ≤ maxCoord y := by
  cases n with
  | zero => exact False.elim h
  | succ m =>
    rcases h with hM | ⟨hM, _⟩
    · exact le_of_lt hM
    · exact le_of_eq hM

lemma gridLt_zero_of_ne {n : ℕ} {x : Fin n → ℕ} (hx : x ≠ 0) : gridLt 0 x := by
  cases n with
  | zero => exact False.elim (hx (funext fun i => i.elim0))
  | succ m =>
    left
    rw [maxCoord_zero]
    exact Nat.pos_of_ne_zero (fun h => hx (maxCoord_eq_zero_iff.mp h))

lemma not_gridLt_zero {n : ℕ} (x : Fin n → ℕ) : ¬ gridLt x 0 := by
  intro h
  by_cases hx : x = 0
  · subst hx; exact gridLt_irrefl 0 h
  · exact gridLt_asymm (gridLt_zero_of_ne hx) h

/-- Slice consistency: if `x` and `y` agree at coordinate `i`, then `gridLt x y` iff
`gridLt (drop i x) (drop i y)`. -/
lemma gridLt_of_drop_gridLt :
    ∀ {n : ℕ} {i : Fin (n + 1)} {x y : Fin (n + 1) → ℕ},
      x i = y i → gridLt (drop i x) (drop i y) → gridLt x y
  | 0, _, _, _, _, h => False.elim h
  | m + 1, i, x, y, hxy, hlt => by
    let c := x i
    have hyi : y i = c := hxy.symm
    let x' := drop i x
    let y' := drop i y
    have hMx : maxCoord x = max c (maxCoord x') := maxCoord_eq_max i x
    have hMy : maxCoord y = max c (maxCoord y') := by rw [maxCoord_eq_max i y, hyi]
    have lastMax_of_gt : ∀ (z : Fin (m + 2) → ℕ), z i = c → c < maxCoord (drop i z) →
        lastMax z = i.succAbove (lastMax (drop i z)) := by
      intro z hzi hgt
      have hMz : maxCoord z = maxCoord (drop i z) := by
        rw [maxCoord_eq_max i z, hzi, max_eq_right (le_of_lt hgt)]
      rw [lastMax_eq_iff]
      refine ⟨?_, fun k hk => ?_⟩
      · rw [hMz]; exact apply_lastMax (drop i z)
      · by_cases hki : k = i
        · subst hki; rw [hzi, hMz]; exact hgt
        · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
          have hk' : lastMax (drop i z) < k' := (Fin.succAbove_lt_succAbove_iff (p := i)).mp hk
          rw [hMz]; exact lt_maxCoord_of_lastMax_lt (drop i z) hk'
    have lastMax_of_lt : ∀ (z : Fin (m + 2) → ℕ), z i = c → maxCoord (drop i z) < c →
        lastMax z = i := by
      intro z hzi hltc
      have hMz : maxCoord z = c := by
        rw [maxCoord_eq_max i z, hzi, max_eq_left (le_of_lt hltc)]
      rw [lastMax_eq_iff]
      refine ⟨hzi.trans hMz.symm, fun k hk => ?_⟩
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hk)
      rw [hMz]; exact lt_of_le_of_lt (le_maxCoord (drop i z) k') hltc
    have lastMax_of_eq_lt : ∀ (z : Fin (m + 2) → ℕ), z i = c → maxCoord (drop i z) = c →
        i.succAbove (lastMax (drop i z)) < i → lastMax z = i := by
      intro z hzi heqc hpi
      have hMz : maxCoord z = c := by rw [maxCoord_eq_max i z, hzi, heqc, max_self]
      rw [lastMax_eq_iff]
      refine ⟨hzi.trans hMz.symm, fun k hk => ?_⟩
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hk)
      have hk' : lastMax (drop i z) < k' :=
        (Fin.succAbove_lt_succAbove_iff (p := i)).mp (lt_trans hpi hk)
      rw [hMz, ← heqc]; exact lt_maxCoord_of_lastMax_lt (drop i z) hk'
    have lastMax_of_eq_gt : ∀ (z : Fin (m + 2) → ℕ), z i = c → maxCoord (drop i z) = c →
        i < i.succAbove (lastMax (drop i z)) → lastMax z = i.succAbove (lastMax (drop i z)) := by
      intro z hzi heqc hpi
      have hMz : maxCoord z = c := by rw [maxCoord_eq_max i z, hzi, heqc, max_self]
      rw [lastMax_eq_iff]
      refine ⟨?_, fun k hk => ?_⟩
      · rw [hMz, ← heqc]; exact apply_lastMax (drop i z)
      · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt (lt_trans hpi hk))
        have hk' : lastMax (drop i z) < k' := (Fin.succAbove_lt_succAbove_iff (p := i)).mp hk
        rw [hMz, ← heqc]; exact lt_maxCoord_of_lastMax_lt (drop i z) hk'
    have step_same_succAbove : ∀ (j' : Fin (m + 1)),
        lastMax x = i.succAbove j' → lastMax y = i.succAbove j' →
        gridLt (drop j' x') (drop j' y') →
        gridLt (drop (lastMax x) x) (drop (lastMax y) y) := by
      intro j' hpx hpy hd
      obtain ⟨i', hi', hcomm⟩ := succAbove_comm i j'
      rw [hpx, hpy]
      apply gridLt_of_drop_gridLt (i := i')
      · change x ((i.succAbove j').succAbove i') = y ((i.succAbove j').succAbove i')
        rw [hi']; exact hxy
      · have hx_eq : drop i' (drop (i.succAbove j') x) = drop j' x' := by
          funext r; exact congrArg x (hcomm r)
        have hy_eq : drop i' (drop (i.succAbove j') y) = drop j' y' := by
          funext r; exact congrArg y (hcomm r)
        rw [hx_eq, hy_eq]; exact hd
    rcases hlt with hM' | ⟨hM', hp' | ⟨hp', hd'⟩⟩
    · rcases lt_trichotomy c (maxCoord y') with hcy | hcy | hcy
      · left
        rw [hMx, hMy, max_eq_right (le_of_lt hcy)]
        exact max_lt hcy hM'
      · have hMx' : maxCoord x' < c := hcy ▸ hM'
        have hM_eq : maxCoord x = maxCoord y := by
          rw [hMx, hMy, max_eq_left (le_of_lt hMx'), ← hcy, max_self]
        have hpx : lastMax x = i := lastMax_of_lt x rfl hMx'
        rcases lt_or_gt_of_ne (Fin.succAbove_ne i (lastMax y')) with hpy_lt | hpy_gt
        · have hpy : lastMax y = i := lastMax_of_eq_lt y hyi hcy.symm hpy_lt
          exact Or.inr ⟨hM_eq, Or.inr ⟨hpx.trans hpy.symm, by rw [hpx, hpy]; exact Or.inl hM'⟩⟩
        · have hpy : lastMax y = i.succAbove (lastMax y') :=
            lastMax_of_eq_gt y hyi hcy.symm hpy_gt
          exact Or.inr ⟨hM_eq, Or.inl (by rw [hpx, hpy]; exact hpy_gt)⟩
      · have hMx' : maxCoord x' < c := lt_trans hM' hcy
        have hM_eq : maxCoord x = maxCoord y := by
          rw [hMx, hMy, max_eq_left (le_of_lt hMx'), max_eq_left (le_of_lt hcy)]
        have hpx : lastMax x = i := lastMax_of_lt x rfl hMx'
        have hpy : lastMax y = i := lastMax_of_lt y hyi hcy
        exact Or.inr ⟨hM_eq, Or.inr ⟨hpx.trans hpy.symm, by rw [hpx, hpy]; exact Or.inl hM'⟩⟩
    · have hM_eq : maxCoord x = maxCoord y := by rw [hMx, hMy, hM']
      rcases lt_trichotomy c (maxCoord x') with hcx | hcx | hcx
      · have hpx : lastMax x = i.succAbove (lastMax x') := lastMax_of_gt x rfl hcx
        have hpy : lastMax y = i.succAbove (lastMax y') := lastMax_of_gt y hyi (hM' ▸ hcx)
        exact Or.inr ⟨hM_eq, Or.inl (by rw [hpx, hpy]; exact (Fin.succAbove_lt_succAbove_iff).mpr hp')⟩
      · have hsy : i.succAbove (lastMax x') < i.succAbove (lastMax y') :=
          (Fin.succAbove_lt_succAbove_iff).mpr hp'
        rcases lt_or_gt_of_ne (Fin.succAbove_ne i (lastMax x')) with hpx_lt | hpx_gt
        · have hpx := lastMax_of_eq_lt x rfl hcx.symm hpx_lt
          rcases lt_or_gt_of_ne (Fin.succAbove_ne i (lastMax y')) with hpy_lt | hpy_gt
          · have hpy := lastMax_of_eq_lt y hyi (hM'.symm.trans hcx.symm) hpy_lt
            exact Or.inr ⟨hM_eq, Or.inr ⟨hpx.trans hpy.symm, by
              rw [hpx, hpy]; exact Or.inr ⟨hM', Or.inl hp'⟩⟩⟩
          · have hpy := lastMax_of_eq_gt y hyi (hM'.symm.trans hcx.symm) hpy_gt
            exact Or.inr ⟨hM_eq, Or.inl (by rw [hpx, hpy]; exact hpy_gt)⟩
        · have hpy_gt : i < i.succAbove (lastMax y') := lt_trans hpx_gt hsy
          have hpx := lastMax_of_eq_gt x rfl hcx.symm hpx_gt
          have hpy := lastMax_of_eq_gt y hyi (hM'.symm.trans hcx.symm) hpy_gt
          exact Or.inr ⟨hM_eq, Or.inl (by rw [hpx, hpy]; exact hsy)⟩
      · have hpx := lastMax_of_lt x rfl hcx
        have hpy := lastMax_of_lt y hyi (hM' ▸ hcx)
        exact Or.inr ⟨hM_eq, Or.inr ⟨hpx.trans hpy.symm, by
          rw [hpx, hpy]; exact Or.inr ⟨hM', Or.inl hp'⟩⟩⟩
    · have hM_eq : maxCoord x = maxCoord y := by rw [hMx, hMy, hM']
      rcases lt_trichotomy c (maxCoord x') with hcx | hcx | hcx
      · have hpx := lastMax_of_gt x rfl hcx
        have hpy : lastMax y = i.succAbove (lastMax x') := by
          rw [lastMax_of_gt y hyi (hM' ▸ hcx), hp']
        refine Or.inr ⟨hM_eq, Or.inr ⟨hpx.trans hpy.symm, ?_⟩⟩
        exact step_same_succAbove (lastMax x') hpx hpy (by rwa [← hp'] at hd')
      · rcases lt_or_gt_of_ne (Fin.succAbove_ne i (lastMax x')) with hpx_lt | hpx_gt
        · have hpx := lastMax_of_eq_lt x rfl hcx.symm hpx_lt
          have hpy := lastMax_of_eq_lt y hyi (hM'.symm.trans hcx.symm) (hp' ▸ hpx_lt)
          exact Or.inr ⟨hM_eq, Or.inr ⟨hpx.trans hpy.symm, by
            rw [hpx, hpy]; exact Or.inr ⟨hM', Or.inr ⟨hp', hd'⟩⟩⟩⟩
        · have hpx := lastMax_of_eq_gt x rfl hcx.symm hpx_gt
          have hpy : lastMax y = i.succAbove (lastMax x') := by
            rw [lastMax_of_eq_gt y hyi (hM'.symm.trans hcx.symm) (hp' ▸ hpx_gt), hp']
          refine Or.inr ⟨hM_eq, Or.inr ⟨hpx.trans hpy.symm, ?_⟩⟩
          exact step_same_succAbove (lastMax x') hpx hpy (by rwa [← hp'] at hd')
      · have hpx := lastMax_of_lt x rfl hcx
        have hpy := lastMax_of_lt y hyi (hM' ▸ hcx)
        exact Or.inr ⟨hM_eq, Or.inr ⟨hpx.trans hpy.symm, by
          rw [hpx, hpy]; exact Or.inr ⟨hM', Or.inr ⟨hp', hd'⟩⟩⟩⟩

lemma gridLt_iff_drop {n : ℕ} {i : Fin (n + 1)} {x y : Fin (n + 1) → ℕ} (hxy : x i = y i) :
    gridLt x y ↔ gridLt (drop i x) (drop i y) := by
  constructor
  · intro h
    rcases gridLt_trichotomous (drop i x) (drop i y) with hlt | heq | hgt
    · exact hlt
    · exfalso; exact gridLt_irrefl x (eq_of_drop_eq_of_apply_eq hxy heq ▸ h)
    · exfalso; exact gridLt_asymm h (gridLt_of_drop_gridLt hxy.symm hgt)
  · exact gridLt_of_drop_gridLt hxy

lemma gridLt_update_succ :
    ∀ {n : ℕ} (x : Fin n → ℕ) (i : Fin n), gridLt x (Function.update x i (x i + 1))
  | 0, _, i => i.elim0
  | m + 1, x, i => by
    let z := Function.update x i (x i + 1)
    have hle : maxCoord x ≤ maxCoord z := by
      refine maxCoord_le_iff.mpr (fun r => ?_)
      by_cases hr : r = i
      · subst hr; exact le_trans (Nat.le_succ _) (by simpa [z] using le_maxCoord z r)
      · exact le_trans (by simp [z, hr]) (le_maxCoord z r)
    rcases lt_or_eq_of_le hle with hM | hM
    · exact Or.inl hM
    · right
      refine ⟨hM, ?_⟩
      have hxi_lt : x i < maxCoord x := by
        have hz : z i ≤ maxCoord z := le_maxCoord z i
        simp only [z, Function.update_self, ← hM] at hz
        omega
      have hpx_ne : lastMax x ≠ i := by
        intro h; rw [← h, apply_lastMax x] at hxi_lt; exact lt_irrefl _ hxi_lt
      have hzi_le : x i + 1 ≤ maxCoord x := by
        have := le_maxCoord z i; simpa [z, ← hM] using this
      rcases lt_or_eq_of_le hzi_le with hzi_lt | hzi_eq
      · have hpz : lastMax z = lastMax x := by
          rw [lastMax_eq_iff]
          refine ⟨?_, fun k hk => ?_⟩
          · rw [← hM]; simp [z, hpx_ne]; exact apply_lastMax x
          · rw [← hM]
            by_cases hki : k = i
            · subst hki; simpa [z] using hzi_lt
            · simp [z, hki]; exact lt_maxCoord_of_lastMax_lt x hk
        right
        refine ⟨hpz.symm, ?_⟩
        rw [hpz]
        obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hpx_ne.symm
        have hdz : drop (lastMax x) z =
            Function.update (drop (lastMax x) x) i' (drop (lastMax x) x i' + 1) := by
          funext r
          by_cases hr : r = i'
          · subst hr; simp [drop, z, hi']
          · have hne : (lastMax x).succAbove r ≠ i := by
              rw [← hi']; exact fun h => hr ((Fin.succAbove_right_injective) h)
            simp [drop, z, hr, hne]
        rw [hdz]
        exact gridLt_update_succ (drop (lastMax x) x) i'
      · rcases lt_or_gt_of_ne hpx_ne with hlt | hgt
        · have hpz : lastMax z = i := by
            rw [lastMax_eq_iff]
            refine ⟨?_, fun k hk => ?_⟩
            · rw [← hM]; simp [z, hzi_eq]
            · rw [← hM]
              have hki : k ≠ i := ne_of_gt hk
              simp [z, hki]
              exact lt_maxCoord_of_lastMax_lt x (lt_trans hlt hk)
          left; rw [hpz]; exact hlt
        · have hpz : lastMax z = lastMax x := by
            rw [lastMax_eq_iff]
            refine ⟨by rw [← hM]; simp [z, hpx_ne]; exact apply_lastMax x, fun k hk => ?_⟩
            rw [← hM]
            have hki : k ≠ i := ne_of_gt (lt_trans hgt hk)
            simp [z, hki]
            exact lt_maxCoord_of_lastMax_lt x hk
          right
          refine ⟨hpz.symm, ?_⟩
          rw [hpz]
          obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hpx_ne.symm
          have hdz : drop (lastMax x) z =
              Function.update (drop (lastMax x) x) i' (drop (lastMax x) x i' + 1) := by
            funext r
            by_cases hr : r = i'
            · subst hr; simp [drop, z, hi']
            · have hne : (lastMax x).succAbove r ≠ i := by
                rw [← hi']; exact fun h => hr ((Fin.succAbove_right_injective) h)
              simp [drop, z, hr, hne]
          rw [hdz]
          exact gridLt_update_succ (drop (lastMax x) x) i'

lemma gridLt_of_le_of_ne {n : ℕ} {x y : Fin n → ℕ}
    (hle : ∀ i, x i ≤ y i) (hne : x ≠ y) : gridLt x y := by
  suffices h : ∀ d : ℕ, ∀ x y : Fin n → ℕ, (∀ i, x i ≤ y i) → x ≠ y →
      (∑ i, (y i - x i)) = d → gridLt x y from h _ x y hle hne rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x y hle hne hd
    have hex : ∃ i, x i < y i := by
      by_contra h
      push Not at h
      exact hne (funext fun i => le_antisymm (hle i) (h i))
    obtain ⟨i, hi⟩ := hex
    let x' := Function.update x i (x i + 1)
    have hxx' : gridLt x x' := gridLt_update_succ x i
    have hle' : ∀ r, x' r ≤ y r := by
      intro r
      by_cases hr : r = i
      · subst hr; simpa [x'] using hi
      · simp [x', hr]; exact hle r
    by_cases heq : x' = y
    · exact heq ▸ hxx'
    · have hsum_lt : (∑ r, (y r - x' r)) < d := by
        rw [← hd]
        apply Finset.sum_lt_sum
        · intro r _
          by_cases hr : r = i
          · subst hr; simp [x']; omega
          · simp [x', hr]
        · refine ⟨i, Finset.mem_univ i, ?_⟩
          simp [x']; omega
      exact gridLt_trans hxx' (ih _ hsum_lt x' y hle' heq rfl)

/-! ### Section 3: Cubes, `below`, `rank`, `initSeg`, `enum` -/

def cube (n B : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.range B)

lemma mem_cube {n B : ℕ} {x : Fin n → ℕ} : x ∈ cube n B ↔ ∀ i, x i < B := by
  simp [cube, Fintype.mem_piFinset]

lemma card_cube (n B : ℕ) : (cube n B).card = B ^ n := by
  simp [cube, Fintype.card_piFinset]

def below (n : ℕ) (y : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (cube n (maxCoord y + 1)).filter (fun x => gridLt x y)

lemma mem_below {n : ℕ} {x y : Fin n → ℕ} : x ∈ below n y ↔ gridLt x y := by
  simp only [below, Finset.mem_filter, mem_cube, and_iff_right_iff_imp]
  intro h i
  have h1 := le_maxCoord x i
  have h2 := maxCoord_le_of_gridLt h
  omega

def rank (n : ℕ) (y : Fin n → ℕ) : ℕ :=
  (below n y).card

lemma rank_lt_rank_of_gridLt {n : ℕ} {x y : Fin n → ℕ} (h : gridLt x y) :
    rank n x < rank n y := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, mem_below.mpr h, fun hx => gridLt_irrefl x (mem_below.mp hx)⟩
  · intro z hz
    exact mem_below.mpr (gridLt_trans (mem_below.mp hz) h)

lemma rank_lt_rank_iff {n : ℕ} {x y : Fin n → ℕ} :
    rank n x < rank n y ↔ gridLt x y := by
  constructor
  · intro h
    rcases gridLt_trichotomous x y with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_asymm h (rank_lt_rank_of_gridLt hgt))
  · exact rank_lt_rank_of_gridLt

lemma rank_le_rank_iff {n : ℕ} {x y : Fin n → ℕ} :
    rank n x ≤ rank n y ↔ ¬ gridLt y x := by
  rw [← not_lt, rank_lt_rank_iff]

lemma rank_injective (n : ℕ) : Function.Injective (rank n) := by
  intro x y h
  rcases gridLt_trichotomous x y with hlt | heq | hgt
  · exact False.elim (ne_of_lt (rank_lt_rank_of_gridLt hlt) h)
  · exact heq
  · exact False.elim (ne_of_gt (rank_lt_rank_of_gridLt hgt) h)

lemma rank_zero (n : ℕ) : rank n 0 = 0 := by
  simp only [rank, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  exact not_gridLt_zero x (mem_below.mp hx)

lemma rank_lt_pow_of_mem_cube {n B : ℕ} {y : Fin n → ℕ} (hy : y ∈ cube n B) :
    rank n y < B ^ n := by
  rw [← card_cube n B]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨y, hy, fun h => gridLt_irrefl y (mem_below.mp h)⟩
  · intro x hx
    rw [mem_cube] at hy ⊢
    intro i
    have hM : maxCoord x ≤ maxCoord y := maxCoord_le_of_gridLt (mem_below.mp hx)
    have hMy : maxCoord y < B := by
      cases n with
      | zero => exact False.elim (mem_below.mp hx)
      | succ m =>
        obtain ⟨j, hj⟩ := exists_eq_maxCoord y
        rw [← hj]; exact hy j
    exact lt_of_le_of_lt (le_trans (le_maxCoord x i) hM) hMy

lemma rank_surjective (n m : ℕ) : ∃ x : Fin (n + 1) → ℕ, rank (n + 1) x = m := by
  have hsub : (cube (n + 1) (m + 1)).image (rank (n + 1)) ⊆ Finset.range ((m + 1) ^ (n + 1)) := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (rank_lt_pow_of_mem_cube hy)
  have hcard : (Finset.range ((m + 1) ^ (n + 1))).card ≤
      ((cube (n + 1) (m + 1)).image (rank (n + 1))).card := by
    rw [Finset.card_range, Finset.card_image_of_injective _ (rank_injective (n + 1)), card_cube]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hm : m ∈ Finset.range ((m + 1) ^ (n + 1)) := by
    rw [Finset.mem_range]
    calc m < m + 1 := Nat.lt_succ_self m
      _ = (m + 1) ^ 1 := (pow_one _).symm
      _ ≤ (m + 1) ^ (n + 1) := Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.succ_le_succ (Nat.zero_le n))
  rw [← heq] at hm
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
  exact ⟨x, hx⟩

def initSeg (n m : ℕ) : Finset (Fin n → ℕ) :=
  (cube n (m + 1)).filter (fun x => rank n x < m)

lemma mem_initSeg {n m : ℕ} {x : Fin (n + 1) → ℕ} :
    x ∈ initSeg (n + 1) m ↔ rank (n + 1) x < m := by
  simp only [initSeg, Finset.mem_filter, mem_cube, and_iff_right_iff_imp]
  intro hr
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hsub : cube (n + 1) (m + 1) ⊆ below (n + 1) x := by
    intro z hz
    rw [mem_below]
    left
    have hMz : maxCoord z < m + 1 := (maxCoord_lt_iff (Nat.succ_pos m)).mpr (mem_cube.mp hz)
    exact lt_of_lt_of_le hMz (le_trans hi (le_maxCoord x i))
  have hcard := Finset.card_le_card hsub
  rw [card_cube] at hcard
  have hm_le : m + 1 ≤ (m + 1) ^ (n + 1) := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.succ_le_succ (Nat.zero_le n))
  change (m + 1) ^ (n + 1) ≤ rank (n + 1) x at hcard
  omega

lemma card_initSeg (n m : ℕ) : (initSeg (n + 1) m).card = m := by
  have hbij : (initSeg (n + 1) m).image (rank (n + 1)) = Finset.range m := by
    ext k
    simp only [Finset.mem_image, mem_initSeg, Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hk
      obtain ⟨x, hx⟩ := rank_surjective n k
      exact ⟨x, hx.symm ▸ hk, hx⟩
  calc (initSeg (n + 1) m).card
      = ((initSeg (n + 1) m).image (rank (n + 1))).card :=
        (Finset.card_image_of_injective _ (rank_injective (n + 1))).symm
    _ = (Finset.range m).card := by rw [hbij]
    _ = m := Finset.card_range m

lemma initSeg_mono {n m1 m2 : ℕ} (h : m1 ≤ m2) :
    initSeg (n + 1) m1 ⊆ initSeg (n + 1) m2 := by
  intro x hx
  exact mem_initSeg.mpr (lt_of_lt_of_le (mem_initSeg.mp hx) h)

lemma initSeg_eq_below (n : ℕ) (y : Fin (n + 1) → ℕ) :
    initSeg (n + 1) (rank (n + 1) y) = below (n + 1) y := by
  ext x
  rw [mem_initSeg, mem_below, rank_lt_rank_iff]

noncomputable def enum (n k : ℕ) : Fin (n + 1) → ℕ :=
  Classical.choose (rank_surjective n k)

lemma rank_enum (n k : ℕ) : rank (n + 1) (enum n k) = k :=
  Classical.choose_spec (rank_surjective n k)

lemma enum_rank (n : ℕ) (x : Fin (n + 1) → ℕ) : enum n (rank (n + 1) x) = x :=
  rank_injective (n + 1) (rank_enum n (rank (n + 1) x))

lemma enum_injective (n : ℕ) : Function.Injective (enum n) := by
  intro a b h
  have := congrArg (rank (n + 1)) h
  simpa [rank_enum] using this

lemma enum_lt_iff {n a b : ℕ} : gridLt (enum n a) (enum n b) ↔ a < b := by
  rw [← rank_lt_rank_iff, rank_enum, rank_enum]

lemma initSeg_eq_image_enum (n m : ℕ) :
    initSeg (n + 1) m = (Finset.range m).image (enum n) := by
  ext x
  simp only [mem_initSeg, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hx
    exact ⟨rank (n + 1) x, hx, enum_rank n x⟩
  · rintro ⟨k, hk, rfl⟩
    rwa [rank_enum]

/-! ### Section 4: Boxes, `ePoint`, `zeroCount`, `projSum`, and `projSum (initSeg n m) = σ n m` -/

def zeroCount {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i => x i = 0)).card

def projSum {n : ℕ} (S : Finset (Fin n → ℕ)) : ℕ :=
  ∑ x ∈ S, zeroCount x

lemma zeroCount_zero (n : ℕ) : zeroCount (0 : Fin n → ℕ) = n := by
  simp [zeroCount]

lemma zeroCount_eq_zero_iff {n : ℕ} {x : Fin n → ℕ} :
    zeroCount x = 0 ↔ ∀ i, x i ≠ 0 := by
  simp [zeroCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]

lemma zeroCount_ins {n : ℕ} (i : Fin (n + 1)) (c : ℕ) (u : Fin n → ℕ) :
    zeroCount (ins i c u) = (if c = 0 then 1 else 0) + zeroCount u := by
  unfold zeroCount
  have hpart : (Finset.univ.filter (fun r : Fin (n + 1) => ins i c u r = 0)) =
      (if c = 0 then ({i} : Finset (Fin (n + 1))) else ∅) ∪
        (Finset.univ.filter (fun r' : Fin n => u r' = 0)).image i.succAbove := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    by_cases hr : r = i
    · subst hr
      simp only [ins_self]
      constructor
      · intro hc; left; simp [hc]
      · rintro (h1 | ⟨r', _, h2⟩)
        · split_ifs at h1 with hc
          · exact hc
          · simp at h1
        · exact False.elim (Fin.succAbove_ne r r' h2)
    · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
      simp only [ins_succAbove]
      constructor
      · intro hu; right; exact ⟨r', hu, rfl⟩
      · rintro (h1 | ⟨r'', hu'', h2⟩)
        · split_ifs at h1 with hc
          · simp only [Finset.mem_singleton] at h1
            exact False.elim (Fin.succAbove_ne i r' h1)
          · simp at h1
        · have := Fin.succAbove_right_injective h2
          rwa [← this]
  have hdisj : Disjoint (if c = 0 then ({i} : Finset (Fin (n + 1))) else ∅)
      ((Finset.univ.filter (fun r' : Fin n => u r' = 0)).image i.succAbove) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hr2
    split_ifs at hr1 with hc
    · exact Fin.succAbove_ne i r' (Finset.mem_singleton.mp hr1)
    · simp at hr1
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Fin.succAbove_right_injective)]
  split_ifs <;> simp

def box (n K j : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun r : Fin n => Finset.range (if r.val < j then K + 1 else K))

lemma mem_box {n K j : ℕ} {x : Fin n → ℕ} :
    x ∈ box n K j ↔ ∀ r : Fin n, x r < (if r.val < j then K + 1 else K) := by
  simp [box, Fintype.mem_piFinset]

lemma box_zero (n K : ℕ) : box n K 0 = cube n K := by
  ext x; simp [mem_box, mem_cube]

lemma box_full (n K : ℕ) : box n K n = cube n (K + 1) := by
  ext x
  simp only [mem_box, mem_cube]
  refine forall_congr' (fun r => ?_)
  simp [r.isLt]

lemma box_mono_j {n K j1 j2 : ℕ} (h : j1 ≤ j2) : box n K j1 ⊆ box n K j2 := by
  intro x hx
  rw [mem_box] at hx ⊢
  intro r
  have hr := hx r
  split_ifs at hr ⊢ <;> omega

lemma card_filter_fin_lt {n j : ℕ} (hj : j ≤ n) :
    (Finset.univ.filter (fun r : Fin n => r.val < j)).card = j := by
  have heq : Finset.univ.filter (fun r : Fin n => r.val < j) =
      (Finset.range j).attach.image
        (fun ⟨a, ha⟩ => ⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hj⟩) := by
    ext ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Fin.mk.injEq, Subtype.exists, Finset.mem_range, true_and]
    exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨_, hb, h⟩ => h ▸ hb⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro ⟨a, _⟩ ⟨b, _⟩ h; simp only [Fin.mk.injEq] at h; exact Subtype.ext h

lemma card_box {n K j : ℕ} (hj : j ≤ n) : (box n K j).card = K ^ (n - j) * (K + 1) ^ j := by
  rw [box, Fintype.card_piFinset]
  simp only [Finset.card_range]
  have hpart : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun r : Fin n => r.val < j) ∪
      Finset.univ.filter (fun r : Fin n => ¬ r.val < j) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em (r.val < j)
  have hdisj : Disjoint (Finset.univ.filter (fun r : Fin n => r.val < j))
      (Finset.univ.filter (fun r : Fin n => ¬ r.val < j)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  rw [hpart, Finset.prod_union hdisj]
  have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin n => r.val < j),
      (if r.val < j then K + 1 else K) = (K + 1) ^ j := by
    have heq : ∀ r ∈ Finset.univ.filter (fun r : Fin n => r.val < j),
        (if r.val < j then K + 1 else K) = K + 1 := fun r hr => by
      simp [(Finset.mem_filter.mp hr).2]
    rw [Finset.prod_congr rfl heq, Finset.prod_const, card_filter_fin_lt hj]
  have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.val < j),
      (if r.val < j then K + 1 else K) = K ^ (n - j) := by
    have heq : ∀ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.val < j),
        (if r.val < j then K + 1 else K) = K := fun r hr => by
      simp [(Finset.mem_filter.mp hr).2]
    rw [Finset.prod_congr rfl heq, Finset.prod_const]
    congr 1
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun r : Fin n => r.val < j)
    rw [Finset.card_univ, Fintype.card_fin, card_filter_fin_lt hj] at htot
    omega
  rw [h1, h2, mul_comm]

def ePoint {n : ℕ} (K : ℕ) (j : Fin (n + 1)) : Fin (n + 1) → ℕ :=
  Function.update 0 j K

lemma maxCoord_ePoint {n : ℕ} (K : ℕ) (j : Fin (n + 1)) :
    maxCoord (ePoint K j) = K := by
  apply le_antisymm
  · refine maxCoord_le_iff.mpr (fun r => ?_)
    by_cases hr : r = j
    · subst hr; simp [ePoint]
    · simp [ePoint, hr]
  · simpa [ePoint] using le_maxCoord (ePoint K j) j

lemma lastMax_ePoint {n : ℕ} {K : ℕ} (hK : 1 ≤ K) (j : Fin (n + 1)) :
    lastMax (ePoint K j) = j := by
  rw [lastMax_eq_iff, maxCoord_ePoint]
  refine ⟨by simp [ePoint], fun i hi => ?_⟩
  have hne : i ≠ j := ne_of_gt hi
  simp [ePoint, hne]
  omega

lemma drop_ePoint {n : ℕ} (K : ℕ) (j : Fin (n + 1)) :
    drop j (ePoint K j) = 0 := by
  funext r
  simp [drop, ePoint, Fin.succAbove_ne]

lemma zeroCount_ePoint {n : ℕ} {K : ℕ} (hK : 1 ≤ K) (j : Fin (n + 1)) :
    zeroCount (ePoint K j) = n := by
  have heq : ePoint K j = ins j K 0 := by
    rw [← ins_drop j (ePoint K j), drop_ePoint]
    simp [ePoint]
  rw [heq, zeroCount_ins, zeroCount_zero]
  have hK0 : K ≠ 0 := by omega
  simp [hK0]

lemma mem_box_iff_gridLt_ePoint {n K : ℕ} (hK : 1 ≤ K) (j : Fin (n + 1)) (x : Fin (n + 1) → ℕ) :
    x ∈ box (n + 1) K j.val ↔ gridLt x (ePoint K j) := by
  rw [mem_box]
  unfold gridLt
  rw [maxCoord_ePoint, lastMax_ePoint hK, drop_ePoint]
  constructor
  · intro hx
    have hle : maxCoord x ≤ K := maxCoord_le_iff.mpr (fun r => by
      have := hx r; split_ifs at this <;> omega)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · right
      refine ⟨heq, Or.inl ?_⟩
      by_contra h
      have hge : j ≤ lastMax x := le_of_not_gt h
      have hval := hx (lastMax x)
      have hnotlt : ¬ (lastMax x).val < j.val := not_lt.mpr hge
      simp only [hnotlt, ↓reduceIte] at hval
      rw [apply_lastMax x, heq] at hval
      exact lt_irrefl _ hval
  · rintro (hM | ⟨hM, hp | ⟨_, hzero⟩⟩)
    · intro r
      have hr : x r < K := lt_of_le_of_lt (le_maxCoord x r) hM
      split_ifs <;> omega
    · intro r
      split_ifs with hr
      · have := le_maxCoord x r; omega
      · have hgt : lastMax x < r := lt_of_lt_of_le hp (not_lt.mp hr)
        have := lt_maxCoord_of_lastMax_lt x hgt
        omega
    · exact False.elim (not_gridLt_zero _ hzero)

lemma box_eq_below_ePoint {n K : ℕ} (hK : 1 ≤ K) (j : Fin (n + 1)) :
    box (n + 1) K j.val = below (n + 1) (ePoint K j) := by
  ext x
  rw [mem_box_iff_gridLt_ePoint hK, mem_below]

lemma rank_ePoint {n K : ℕ} (hK : 1 ≤ K) (j : Fin (n + 1)) :
    rank (n + 1) (ePoint K j) = K ^ (n + 1 - j.val) * (K + 1) ^ j.val := by
  rw [rank, ← box_eq_below_ePoint hK, card_box (Nat.le_of_lt j.isLt)]

lemma initSeg_box {n K j : ℕ} (hK : 1 ≤ K) (hj : j ≤ n + 1) :
    initSeg (n + 1) (K ^ (n + 1 - j) * (K + 1) ^ j) = box (n + 1) K j := by
  rcases lt_or_eq_of_le hj with hlt | rfl
  · let j' : Fin (n + 1) := ⟨j, hlt⟩
    rw [← rank_ePoint hK j', initSeg_eq_below, ← box_eq_below_ePoint hK j']
  · rw [Nat.sub_self, pow_zero, one_mul, box_full]
    have h := initSeg_eq_below n (ePoint (K + 1) (0 : Fin (n + 1)))
    rw [rank_ePoint (by omega) (0 : Fin (n + 1)),
      ← box_eq_below_ePoint (by omega) (0 : Fin (n + 1))] at h
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, box_zero] at h
    exact h

lemma maxCoord_ins_of_mem_box {n K : ℕ} (_hK : 1 ≤ K) (j : Fin (n + 1))
    {u : Fin n → ℕ} (hu : u ∈ box n K j.val) :
    maxCoord (ins j K u) = K ∧ lastMax (ins j K u) = j := by
  rw [mem_box] at hu
  have hM : maxCoord (ins j K u) = K := by
    apply le_antisymm
    · refine maxCoord_le_iff.mpr (fun r => ?_)
      by_cases hr : r = j
      · subst hr; rw [ins_self]
      · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
        rw [ins_succAbove]
        have := hu r'; split_ifs at this <;> omega
    · have := le_maxCoord (ins j K u) j
      rwa [ins_self] at this
  refine ⟨hM, ?_⟩
  rw [lastMax_eq_iff, hM]
  refine ⟨ins_self j K u, fun r hr => ?_⟩
  obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hr)
  rw [ins_succAbove]
  have hr'_ge : ¬ r'.val < j.val := by
    have hv : j.val < (j.succAbove r').val := hr
    rw [succAbove_val] at hv
    split_ifs at hv with h1 <;> omega
  have := hu r'
  simpa [hr'_ge] using this

lemma below_ins_of_mem_box {n K : ℕ} (hK : 1 ≤ K) (j : Fin (n + 1))
    {u : Fin n → ℕ} (hu : u ∈ box n K j.val) :
    below (n + 1) (ins j K u) = box (n + 1) K j.val ∪ (below n u).image (ins j K) := by
  obtain ⟨hM, hp⟩ := maxCoord_ins_of_mem_box hK j hu
  ext x
  rw [mem_below, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hx
    unfold gridLt at hx
    rw [hM, hp, drop_ins] at hx
    rcases hx with hMx | ⟨hMx, hpx | ⟨hpx, hd⟩⟩
    · left
      rw [mem_box_iff_gridLt_ePoint hK]
      left; rw [maxCoord_ePoint]; exact hMx
    · left
      rw [mem_box_iff_gridLt_ePoint hK]
      right; rw [maxCoord_ePoint, lastMax_ePoint hK]; exact ⟨hMx, Or.inl hpx⟩
    · right
      refine ⟨drop j x, mem_below.mpr (by rwa [hpx] at hd), ?_⟩
      have hxj : x j = K := by rw [← hpx, apply_lastMax x, hMx]
      rw [← hxj, ins_drop]
  · rintro (hx | ⟨v, hv, rfl⟩)
    · rw [mem_box_iff_gridLt_ePoint hK] at hx
      have he_le : ePoint K j = ins j K u ∨ gridLt (ePoint K j) (ins j K u) := by
        by_cases hu0 : u = 0
        · left; subst hu0
          apply eq_of_drop_eq_of_apply_eq (i := j)
          · simp [ePoint]
          · rw [drop_ePoint, drop_ins]
        · right
          rw [gridLt_iff_drop (i := j) (by simp [ePoint]), drop_ePoint, drop_ins]
          exact gridLt_zero_of_ne hu0
      rcases he_le with heq | hlt
      · exact heq ▸ hx
      · exact gridLt_trans hx hlt
    · rw [gridLt_iff_drop (i := j) (by simp), drop_ins, drop_ins]
      exact mem_below.mp hv

lemma disjoint_box_image_ins {n K : ℕ} (j : Fin (n + 1)) (T : Finset (Fin n → ℕ)) :
    Disjoint (box (n + 1) K j.val) (T.image (ins j K)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx2
  have := (mem_box.mp hx1) j
  simp at this

lemma rank_ins_of_mem_box {n K : ℕ} (hK : 1 ≤ K) (j : Fin (n + 1))
    {u : Fin n → ℕ} (hu : u ∈ box n K j.val) :
    rank (n + 1) (ins j K u) = K ^ (n + 1 - j.val) * (K + 1) ^ j.val + rank n u := by
  rw [rank, below_ins_of_mem_box hK j hu,
    Finset.card_union_of_disjoint (disjoint_box_image_ins j _),
    card_box (Nat.le_of_lt j.isLt),
    Finset.card_image_of_injective _ (ins_injective j K)]
  rfl

lemma projSum_box {n K j : ℕ} (hK : 1 ≤ K) (hj : j ≤ n) :
    projSum (box (n + 1) K j) = OMA.S_mo_232317.deriv (n + 1) K j := by
  unfold projSum zeroCount
  have hswap : ∑ x ∈ box (n + 1) K j, (Finset.univ.filter (fun r : Fin (n + 1) => x r = 0)).card =
      ∑ r : Fin (n + 1), ((box (n + 1) K j).filter (fun x => x r = 0)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hfiber : ∀ r : Fin (n + 1),
      ((box (n + 1) K j).filter (fun x => x r = 0)).card =
        if r.val < j then K ^ (n + 1 - j) * (K + 1) ^ (j - 1)
        else K ^ (n - j) * (K + 1) ^ j := by
    intro r
    let B : Fin (n + 1) → ℕ := fun i => if i.val < j then K + 1 else K
    have heq : (box (n + 1) K j).filter (fun x => x r = 0) =
        (Fintype.piFinset (fun i : Fin n => Finset.range (B (r.succAbove i)))).image (ins r 0) := by
      ext x
      simp only [Finset.mem_filter, mem_box, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
      constructor
      · rintro ⟨hx, hxr⟩
        refine ⟨drop r x, fun i => hx (r.succAbove i), ?_⟩
        rw [← hxr, ins_drop]
      · rintro ⟨u, hu, rfl⟩
        refine ⟨fun i => ?_, ins_self r 0 u⟩
        by_cases hi : i = r
        · subst hi; rw [ins_self]; split_ifs <;> omega
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
          rw [ins_succAbove]; exact hu i'
    rw [heq, Finset.card_image_of_injective _ (ins_injective r 0), Fintype.card_piFinset]
    simp only [Finset.card_range]
    have hprod_mul : (∏ i : Fin n, B (r.succAbove i)) * B r = ∏ i : Fin (n + 1), B i := by
      rw [mul_comm, ← Fin.prod_univ_succAbove B r]
    have hfull : ∏ i : Fin (n + 1), B i = K ^ (n + 1 - j) * (K + 1) ^ j := by
      have := card_box (n := n + 1) (K := K) (j := j) (Nat.le_succ_of_le hj)
      simpa [box, Fintype.card_piFinset, B] using this
    rw [hfull] at hprod_mul
    split_ifs with hr
    · have hBr : B r = K + 1 := by simp [B, hr]
      have hj1 : 1 ≤ j := by omega
      rw [hBr] at hprod_mul
      have hpow : K ^ (n + 1 - j) * (K + 1) ^ j =
          (K ^ (n + 1 - j) * (K + 1) ^ (j - 1)) * (K + 1) := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hj1]
      rw [hpow] at hprod_mul
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos K) hprod_mul
    · have hBr : B r = K := by simp [B, hr]
      rw [hBr] at hprod_mul
      have hpow : K ^ (n + 1 - j) * (K + 1) ^ j =
          (K ^ (n - j) * (K + 1) ^ j) * K := by
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, pow_succ]; ring
      rw [hpow] at hprod_mul
      exact Nat.eq_of_mul_eq_mul_right hK hprod_mul
  simp_rw [hfiber]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hlt_card : (Finset.univ.filter (fun r : Fin (n + 1) => r.val < j)).card = j :=
    card_filter_fin_lt (Nat.le_succ_of_le hj)
  have hge_card : (Finset.univ.filter (fun r : Fin (n + 1) => ¬ r.val < j)).card = n + 1 - j := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
      (p := fun r : Fin (n + 1) => r.val < j)
    rw [Finset.card_univ, Fintype.card_fin, hlt_card] at htot
    omega
  rw [hlt_card, hge_card]
  unfold OMA.S_mo_232317.deriv
  by_cases hj0 : j = 0
  · subst hj0; simp
  · simp only [hj0, ↓reduceIte]
    have hsub1 : n + 1 - j - 1 = n - j := by omega
    have hsub2 : n + 1 - j = (n - j) + 1 := by omega
    have hpow1 : K ^ (n + 1 - j) = K ^ (n - j) * K := by rw [hsub2, pow_succ]
    have hpow2 : (K + 1) ^ j = (K + 1) ^ (j - 1) * (K + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hsub1]
    calc j * (K ^ (n + 1 - j) * (K + 1) ^ (j - 1)) + (n + 1 - j) * (K ^ (n - j) * (K + 1) ^ j)
        = j * (K ^ (n - j) * K * (K + 1) ^ (j - 1)) +
            (n + 1 - j) * (K ^ (n - j) * ((K + 1) ^ (j - 1) * (K + 1))) := by
              rw [hpow1, hpow2]
      _ = (j * K + (n + 1 - j) * (K + 1)) * K ^ (n - j) * (K + 1) ^ (j - 1) := by ring
      _ = (K * (n + 1) + (n + 1) - j) * K ^ (n - j) * (K + 1) ^ (j - 1) := by
            congr 2
            have hle : j ≤ K * (n + 1) + (n + 1) := by omega
            zify [hj, Nat.le_succ_of_le hj, hle]
            ring

lemma initSeg_split {n K R : ℕ} (hK : 1 ≤ K) (j : Fin (n + 2))
    (hR : R ≤ K ^ (n + 1 - j.val) * (K + 1) ^ j.val) :
    initSeg (n + 2) (K ^ (n + 2 - j.val) * (K + 1) ^ j.val + R) =
      box (n + 2) K j.val ∪ (initSeg (n + 1) R).image (ins j K) := by
  have hKF : K ^ (n + 2 - j.val) * (K + 1) ^ j.val + K ^ (n + 1 - j.val) * (K + 1) ^ j.val =
      K ^ (n + 1 - j.val) * (K + 1) ^ (j.val + 1) := by
    have hsub : n + 2 - j.val = (n + 1 - j.val) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]; ring
  have hboxF : initSeg (n + 1) (K ^ (n + 1 - j.val) * (K + 1) ^ j.val) = box (n + 1) K j.val :=
    initSeg_box hK (Nat.le_of_lt_succ j.isLt)
  ext x
  rw [mem_initSeg, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hx
    change rank (n + 2) x < K ^ (n + 2 - j.val) * (K + 1) ^ j.val + R at hx
    by_cases hlt : rank (n + 2) x < K ^ (n + 2 - j.val) * (K + 1) ^ j.val
    · left
      rw [← initSeg_box hK (Nat.le_of_lt j.isLt)]
      exact mem_initSeg.mpr hlt
    · right
      push Not at hlt
      have hge_e : ePoint K j = x ∨ gridLt (ePoint K j) x := by
        rw [← rank_ePoint hK j] at hlt
        rcases lt_or_eq_of_le hlt with h1 | h1
        · exact Or.inr (rank_lt_rank_iff.mp h1)
        · exact Or.inl (rank_injective _ h1)
      have hlt_next : rank (n + 2) x < K ^ (n + 2 - (j.val + 1)) * (K + 1) ^ (j.val + 1) := by
        have hsub : n + 2 - (j.val + 1) = n + 1 - j.val := by omega
        rw [hsub]
        omega
      have hx_in_next : x ∈ box (n + 2) K (j.val + 1) := by
        rw [← initSeg_box hK (Nat.succ_le_of_lt j.isLt)]
        exact mem_initSeg.mpr hlt_next
      have hMx_le : maxCoord x ≤ K := maxCoord_le_iff.mpr (fun r => by
        have := (mem_box.mp hx_in_next) r; split_ifs at this <;> omega)
      have hMx_ge : K ≤ maxCoord x := by
        rcases hge_e with rfl | hgt
        · rw [maxCoord_ePoint]
        · simpa [maxCoord_ePoint] using maxCoord_le_of_gridLt hgt
      have hMx : maxCoord x = K := le_antisymm hMx_le hMx_ge
      have hpx_le : lastMax x ≤ j := by
        by_contra h
        have hgt : j < lastMax x := lt_of_not_ge h
        have hv := (mem_box.mp hx_in_next) (lastMax x)
        have hnotlt : ¬ (lastMax x).val < j.val + 1 := by omega
        simp only [hnotlt, ↓reduceIte, apply_lastMax x, hMx] at hv
        exact lt_irrefl _ hv
      have hpx_ge : j ≤ lastMax x := by
        rcases hge_e with rfl | hgt
        · rw [lastMax_ePoint hK]
        · unfold gridLt at hgt
          rw [maxCoord_ePoint, lastMax_ePoint hK, hMx] at hgt
          rcases hgt with h1 | ⟨_, h1 | ⟨h1, _⟩⟩
          · exact False.elim (lt_irrefl _ h1)
          · exact le_of_lt h1
          · exact le_of_eq h1
      have hpx : lastMax x = j := le_antisymm hpx_le hpx_ge
      have hxj : x j = K := by rw [← hpx, apply_lastMax x, hMx]
      have hu_box : drop j x ∈ box (n + 1) K j.val := by
        rw [mem_box]
        intro r'
        have hv := (mem_box.mp hx_in_next) (j.succAbove r')
        have hval := succAbove_val j r'
        simp only [drop]
        split_ifs at hv hval ⊢ <;> omega
      have hx_ins : ins j K (drop j x) = x := by rw [← hxj, ins_drop]
      refine ⟨drop j x, ?_, hx_ins⟩
      rw [mem_initSeg]
      have hrk := rank_ins_of_mem_box hK j hu_box
      rw [hx_ins] at hrk
      change rank (n + 2) x = K ^ (n + 2 - j.val) * (K + 1) ^ j.val + rank (n + 1) (drop j x) at hrk
      omega
  · rintro (hx | ⟨u, hu, rfl⟩)
    · rw [← initSeg_box hK (Nat.le_of_lt j.isLt), mem_initSeg] at hx
      change rank (n + 2) x < K ^ (n + 2 - j.val) * (K + 1) ^ j.val at hx
      change rank (n + 2) x < K ^ (n + 2 - j.val) * (K + 1) ^ j.val + R
      omega
    · have hu_box : u ∈ box (n + 1) K j.val := by
        rw [← hboxF]; exact initSeg_mono hR hu
      have hrk := rank_ins_of_mem_box hK j hu_box
      have hru := mem_initSeg.mp hu
      change rank (n + 2) (ins j K u) = K ^ (n + 2 - j.val) * (K + 1) ^ j.val + rank (n + 1) u at hrk
      change rank (n + 2) (ins j K u) < K ^ (n + 2 - j.val) * (K + 1) ^ j.val + R
      omega

lemma projSum_initSeg_eq_sigma : ∀ (n m : ℕ), projSum (initSeg (n + 1) m) = σ (n + 1) m
  | 0, m => by
    unfold σ
    by_cases hm : m = 0
    · subst hm
      have hempty : initSeg 1 0 = ∅ := by
        ext x; simp [mem_initSeg]
      simp [hempty, projSum]
    · simp only [hm, ↓reduceIte]
      have hK : Nat.findGreatest (fun K => K ^ 1 ≤ m) m = m := by
        apply le_antisymm (Nat.findGreatest_le m)
        exact Nat.le_findGreatest (le_refl m) (by simp)
      simp only [hK, Nat.findGreatest_zero, σ, add_zero]
      have hderiv : OMA.S_mo_232317.deriv 1 m 0 = 1 := by
        simp [OMA.S_mo_232317.deriv]
      rw [hderiv]
      have h0 : (0 : Fin 1 → ℕ) ∈ initSeg 1 m := by
        rw [mem_initSeg, rank_zero]; omega
      rw [projSum, ← Finset.add_sum_erase _ _ h0, zeroCount_zero]
      have hrest : ∑ x ∈ (initSeg 1 m).erase 0, zeroCount x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [zeroCount_eq_zero_iff]
        intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        intro hx0
        have : x = 0 := funext fun r => by rw [Subsingleton.elim r 0]; exact hx0
        exact (Finset.mem_erase.mp hx).1 this
      omega
  | n + 1, m => by
    unfold σ
    by_cases hm : m = 0
    · subst hm
      have hempty : initSeg (n + 2) 0 = ∅ := by
        ext x; simp [mem_initSeg]
      simp [hempty, projSum]
    · simp only [hm, ↓reduceIte]
      set K := Nat.findGreatest (fun K => K ^ (n + 2) ≤ m) m
      set j := Nat.findGreatest (fun j => K ^ (n + 2 - j) * (K + 1) ^ j ≤ m) (n + 1)
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hK1 : 1 ≤ K := Nat.le_findGreatest hm1 (by simp [hm1])
      have hK_le : K ^ (n + 2) ≤ m :=
        Nat.findGreatest_spec (P := fun K => K ^ (n + 2) ≤ m) (m := 1) hm1 (by simp [hm1])
      have hK_lt : m < (K + 1) ^ (n + 2) := by
        by_cases hKm : K + 1 ≤ m
        · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun K => K ^ (n + 2) ≤ m) (Nat.lt_succ_self K) hKm)
        · have : m ≤ K := by omega
          calc m < K + 1 := by omega
            _ = (K + 1) ^ 1 := (pow_one _).symm
            _ ≤ (K + 1) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hj_le : j ≤ n + 1 := Nat.findGreatest_le (n + 1)
      have hj_spec : K ^ (n + 2 - j) * (K + 1) ^ j ≤ m :=
        Nat.findGreatest_spec (P := fun j => K ^ (n + 2 - j) * (K + 1) ^ j ≤ m) (m := 0)
          (Nat.zero_le (n + 1)) (by simpa using hK_le)
      have hj_lt : m < K ^ (n + 1 - j) * (K + 1) ^ (j + 1) := by
        by_cases hjn : j < n + 1
        · have hnot := Nat.findGreatest_is_greatest (P := fun j => K ^ (n + 2 - j) * (K + 1) ^ j ≤ m)
            (Nat.lt_succ_self j) (Nat.succ_le_of_lt hjn)
          have hsub : n + 2 - (j + 1) = n + 1 - j := by omega
          rw [hsub] at hnot
          exact lt_of_not_ge hnot
        · have hjeq : j = n + 1 := by omega
          rw [hjeq]
          simpa using hK_lt
      let j' : Fin (n + 2) := ⟨j, Nat.lt_succ_of_le hj_le⟩
      set R := m - K ^ (n + 2 - j) * (K + 1) ^ j
      have hR_le : R ≤ K ^ (n + 1 - j) * (K + 1) ^ j := by
        have hsum : K ^ (n + 2 - j) * (K + 1) ^ j + K ^ (n + 1 - j) * (K + 1) ^ j =
            K ^ (n + 1 - j) * (K + 1) ^ (j + 1) := by
          have hsub : n + 2 - j = (n + 1 - j) + 1 := by omega
          rw [hsub, pow_succ, pow_succ]; ring
        omega
      have hm_eq : m = K ^ (n + 2 - j'.val) * (K + 1) ^ j'.val + R := by
        change m = K ^ (n + 2 - j) * (K + 1) ^ j + R
        omega
      rw [hm_eq, initSeg_split hK1 j' hR_le]
      rw [projSum, Finset.sum_union (disjoint_box_image_ins j' _)]
      rw [Finset.sum_image (fun _ _ _ _ h => ins_injective j' K h)]
      have hzc : ∀ u ∈ initSeg (n + 1) R, zeroCount (ins j' K u) = zeroCount u := by
        intro u _
        rw [zeroCount_ins]
        have hK0 : K ≠ 0 := by omega
        simp [hK0]
      rw [Finset.sum_congr rfl hzc]
      change projSum (box (n + 2) K j) + projSum (initSeg (n + 1) R) =
        OMA.S_mo_232317.deriv (n + 2) K j + σ (n + 1) R
      rw [projSum_box hK1 hj_le, projSum_initSeg_eq_sigma n R]

lemma sigma_eq_sum_enum (n m : ℕ) :
    σ (n + 1) m = ∑ k ∈ Finset.range m, zeroCount (enum n k) := by
  rw [← projSum_initSeg_eq_sigma, initSeg_eq_image_enum, projSum,
    Finset.sum_image (fun _ _ _ _ h => enum_injective n h)]

lemma sigma_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) : σ (n + 1) a ≤ σ (n + 1) b := by
  rw [sigma_eq_sum_enum, sigma_eq_sum_enum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma sigma_split {n K R : ℕ} (hK : 1 ≤ K) (j : Fin (n + 2))
    (hR : R ≤ K ^ (n + 1 - j.val) * (K + 1) ^ j.val) :
    σ (n + 2) (K ^ (n + 2 - j.val) * (K + 1) ^ j.val + R) =
      σ (n + 2) (K ^ (n + 2 - j.val) * (K + 1) ^ j.val) + σ (n + 1) R := by
  rw [← projSum_initSeg_eq_sigma, initSeg_split hK j hR,
    projSum, Finset.sum_union (disjoint_box_image_ins j _),
    Finset.sum_image (fun _ _ _ _ h => ins_injective j K h)]
  have hzc : ∀ u ∈ initSeg (n + 1) R, zeroCount (ins j K u) = zeroCount u := by
    intro u _
    rw [zeroCount_ins]
    have hK0 : K ≠ 0 := by omega
    simp [hK0]
  rw [Finset.sum_congr rfl hzc]
  change projSum (box (n + 2) K j.val) + projSum (initSeg (n + 1) R) = _
  rw [← initSeg_box hK (Nat.le_of_lt j.isLt), projSum_initSeg_eq_sigma, projSum_initSeg_eq_sigma]

/-! ### Section 5: Max Zero-Free Run Lemma -/

lemma exists_zeroCount_pos_of_range_subset_box :
    ∀ {n K r : ℕ}, 1 ≤ K → r + K ≤ (box (n + 1) K n).card →
      ∃ s < K, 1 ≤ zeroCount (enum n (r + s))
  | 0, K, r, hK, hbound => by
    rw [card_box (show 0 ≤ 0 + 1 by omega)] at hbound
    simp only [Nat.sub_zero, zero_add, pow_one, pow_zero, mul_one] at hbound
    have hr : r = 0 := by omega
    refine ⟨0, hK, ?_⟩
    have h0 : enum 0 (r + 0) = 0 := by
      apply rank_injective 1
      rw [rank_enum, rank_zero, hr]
    rw [h0, zeroCount_zero]
  | n + 1, K, r, hK, hbound => by
    let x : ℕ → Fin (n + 2) → ℕ := fun s => enum (n + 1) (r + s)
    have hbox_card : (box (n + 2) K (n + 1)).card = K ^ (n + 2 - (n + 1)) * (K + 1) ^ (n + 1) :=
      card_box (by omega)
    have hbound' : r + K ≤ (box (n + 2) K (n + 1)).card := hbound
    have hx_box : ∀ s < K, x s ∈ box (n + 2) K (n + 1) := by
      intro s hs
      rw [← initSeg_box hK (show n + 1 ≤ n + 2 by omega), mem_initSeg]
      have hrk : rank (n + 2) (x s) = r + s := rank_enum (n + 1) (r + s)
      change rank (n + 2) (x s) < K ^ (n + 2 - (n + 1)) * (K + 1) ^ (n + 1)
      omega
    by_cases hM0 : maxCoord (x 0) = 0
    · refine ⟨0, hK, ?_⟩
      have hx0 : x 0 = 0 := maxCoord_eq_zero_iff.mp hM0
      change 1 ≤ zeroCount (x 0)
      rw [hx0, zeroCount_zero]
      omega
    · by_cases hsame : ∀ s < K, maxCoord (x s) = maxCoord (x 0) ∧ lastMax (x s) = lastMax (x 0)
      · set L := maxCoord (x 0)
        set l := lastMax (x 0)
        have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hM0
        have hxl_box : ∀ s < K, drop l (x s) ∈ box (n + 1) L l.val := by
          intro s hs
          have ⟨hMs, hps⟩ := hsame s hs
          rw [mem_box]
          intro r'
          change x s (l.succAbove r') < if r'.val < l.val then L + 1 else L
          split_ifs with hr'
          · have := le_maxCoord (x s) (l.succAbove r')
            omega
          · have hgt : lastMax (x s) < l.succAbove r' := by
              rw [hps, Fin.lt_def, succAbove_val, if_neg hr']
              omega
            have := lt_maxCoord_of_lastMax_lt (x s) hgt
            omega
        have hxs_ins : ∀ s < K, x s = ins l L (drop l (x s)) := by
          intro s hs
          have ⟨hMs, hps⟩ := hsame s hs
          have hval : x s l = L := by rw [← hps, apply_lastMax (x s), hMs]
          rw [← hval, ins_drop]
        set q := rank (n + 1) (drop l (x 0))
        have hdrop_rank : ∀ s < K, rank (n + 1) (drop l (x s)) = q + s := by
          intro s hs
          have hrk0 := rank_ins_of_mem_box hL1 l (hxl_box 0 hK)
          have hrks := rank_ins_of_mem_box hL1 l (hxl_box s hs)
          rw [← hxs_ins 0 hK] at hrk0
          rw [← hxs_ins s hs] at hrks
          have he0 : rank (n + 2) (x 0) = r + 0 := rank_enum (n + 1) (r + 0)
          have hes : rank (n + 2) (x s) = r + s := rank_enum (n + 1) (r + s)
          change rank (n + 2) (x 0) = L ^ (n + 2 - l.val) * (L + 1) ^ l.val + q at hrk0
          change rank (n + 2) (x s) = L ^ (n + 2 - l.val) * (L + 1) ^ l.val + rank (n + 1) (drop l (x s)) at hrks
          omega
        have hlast_in : drop l (x (K - 1)) ∈ box (n + 1) K n := by
          have hLK : L ≤ K := by
            have := (mem_box.mp (hx_box 0 hK)) l
            have hxl : x 0 l = L := apply_lastMax (x 0)
            rw [hxl] at this
            split_ifs at this <;> omega
          rcases lt_or_eq_of_le hLK with hlt | heq
          · have hsub1 : box (n + 1) L l.val ⊆ box (n + 1) L (n + 1) :=
              box_mono_j (Nat.le_of_lt_succ l.isLt)
            have hsub2 : box (n + 1) L (n + 1) ⊆ box (n + 1) K 0 := by
              rw [box_full, box_zero]
              intro u hu
              rw [mem_cube] at hu ⊢
              intro i; have := hu i; omega
            have hsub3 : box (n + 1) K 0 ⊆ box (n + 1) K n := box_mono_j (Nat.zero_le n)
            exact hsub3 (hsub2 (hsub1 (hxl_box (K - 1) (by omega))))
          · have hl_lt : l.val < n + 1 := by
              by_contra hge
              have hleq : l = Fin.last (n + 1) := Fin.ext (by
                have := l.isLt; simp only [Fin.val_last]; omega)
              have hv := (mem_box.mp (hx_box 0 hK)) (Fin.last (n + 1))
              have hval : x 0 (Fin.last (n + 1)) = K := by
                rw [← hleq, apply_lastMax (x 0)]
                exact heq
              simp [hval] at hv
            have hsub : box (n + 1) K l.val ⊆ box (n + 1) K n := box_mono_j (by omega)
            exact hsub (heq ▸ hxl_box (K - 1) (by omega))
        have hq_bound : q + K ≤ (box (n + 1) K n).card := by
          rw [← initSeg_box hK (show n ≤ n + 1 by omega), mem_initSeg, hdrop_rank (K - 1) (by omega)] at hlast_in
          rw [card_box (show n ≤ n + 1 by omega)]
          omega
        obtain ⟨s, hs, hzs⟩ := exists_zeroCount_pos_of_range_subset_box hK hq_bound
        refine ⟨s, hs, ?_⟩
        have heq : drop l (x s) = enum n (q + s) := by
          apply rank_injective (n + 1)
          rw [hdrop_rank s hs, rank_enum]
        change 1 ≤ zeroCount (x s)
        rw [hxs_ins s hs, heq, zeroCount_ins]
        omega
      · push Not at hsame
        have hex : ∃ s, s < K ∧ ¬ (maxCoord (x s) = maxCoord (x 0) ∧ lastMax (x s) = lastMax (x 0)) := by
          obtain ⟨s, hs, hne⟩ := hsame
          exact ⟨s, hs, fun ⟨h1, h2⟩ => hne h1 h2⟩
        classical
        let s := Nat.find hex
        have hs_spec := Nat.find_spec hex
        have hs_lt : s < K := hs_spec.1
        have hs_ne : ¬ (maxCoord (x s) = maxCoord (x 0) ∧ lastMax (x s) = lastMax (x 0)) := hs_spec.2
        have hs_pos : 1 ≤ s := by
          by_contra h
          have hs0 : s = 0 := by omega
          exact hs_ne (by simp [hs0])
        have hprev : maxCoord (x (s - 1)) = maxCoord (x 0) ∧ lastMax (x (s - 1)) = lastMax (x 0) := by
          by_contra h
          have := Nat.find_min hex (show s - 1 < s by omega)
          exact this ⟨by omega, h⟩
        have hlt_step : gridLt (x (s - 1)) (x s) := by
          simp only [x, enum_lt_iff]; omega
        set L := maxCoord (x s)
        set l := lastMax (x s)
        have hL1 : 1 ≤ L := by
          have := maxCoord_le_of_gridLt hlt_step
          omega
        have hprev_lt_e : gridLt (x (s - 1)) (ePoint L l) := by
          unfold gridLt at hlt_step ⊢
          rw [maxCoord_ePoint, lastMax_ePoint hL1]
          rcases hlt_step with hM | ⟨hM, hp | ⟨hp, _⟩⟩
          · exact Or.inl hM
          · exact Or.inr ⟨hM, Or.inl hp⟩
          · exfalso
            exact hs_ne ⟨hM.symm.trans hprev.1, hp.symm.trans hprev.2⟩
        have he_le_s : rank (n + 2) (ePoint L l) ≤ rank (n + 2) (x s) := by
          rw [rank_le_rank_iff]
          intro hgt
          unfold gridLt at hgt
          rw [maxCoord_ePoint, lastMax_ePoint hL1, drop_ePoint] at hgt
          rcases hgt with hM | ⟨_, hp | ⟨_, hzero⟩⟩
          · exact lt_irrefl _ hM
          · exact lt_irrefl _ hp
          · exact not_gridLt_zero _ hzero
        have hrk_prev : rank (n + 2) (x (s - 1)) < rank (n + 2) (ePoint L l) :=
          rank_lt_rank_of_gridLt hprev_lt_e
        simp only [x, rank_enum] at hrk_prev he_le_s
        have hxs_eq : x s = ePoint L l := by
          apply rank_injective (n + 2)
          simp only [x, rank_enum]
          omega
        refine ⟨s, hs_lt, ?_⟩
        change 1 ≤ zeroCount (x s)
        rw [hxs_eq, zeroCount_ePoint hL1]
        omega

lemma exists_zeroCount_pos_of_range_subset_top {n K aK r : ℕ} (hK : 1 ≤ K)
    (haK : aK ≤ K ^ (n + 1))
    (hbound : r + K ≤ (box (n + 2) K (n + 1)).card + aK) :
    ∃ s < K, 1 ≤ zeroCount (enum (n + 1) (r + s)) := by
  set B := (box (n + 2) K (n + 1)).card
  have hB_eq : B = K ^ (n + 2 - (n + 1)) * (K + 1) ^ (n + 1) := card_box (by omega)
  by_cases h1 : r + K ≤ B
  · exact exists_zeroCount_pos_of_range_subset_box hK h1
  · by_cases h2 : r < B
    · refine ⟨B - r, by omega, ?_⟩
      have heq : enum (n + 1) (r + (B - r)) = ePoint K (Fin.last (n + 1)) := by
        apply rank_injective (n + 2)
        rw [rank_enum, rank_ePoint hK (Fin.last (n + 1))]
        simp only [Fin.val_last]
        change r + (B - r) = K ^ (n + 2 - (n + 1)) * (K + 1) ^ (n + 1)
        omega
      rw [heq, zeroCount_ePoint hK]
      omega
    · set q := r - B
      have hq_bound : q + K ≤ (box (n + 1) K n).card := by
        have hbc : (box (n + 1) K n).card = K ^ (n + 1 - n) * (K + 1) ^ n := card_box (by omega)
        have hpow : K ^ (n + 1) ≤ K ^ (n + 1 - n) * (K + 1) ^ n := by
          have : K ^ (n + 1) = K * K ^ n := by rw [pow_succ, mul_comm]
          rw [this, Nat.add_sub_cancel_left, pow_one]
          exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.le_succ K) n)
        omega
      obtain ⟨s, hs, hzs⟩ := exists_zeroCount_pos_of_range_subset_box hK hq_bound
      refine ⟨s, hs, ?_⟩
      have hu_box : enum n (q + s) ∈ box (n + 1) K (Fin.last (n + 1)).val := by
        rw [Fin.val_last, ← initSeg_box hK (le_refl (n + 1)), mem_initSeg, rank_enum]
        simp only [Nat.sub_self, pow_zero, one_mul]
        have hpow : K ^ (n + 1) ≤ (K + 1) ^ (n + 1) := Nat.pow_le_pow_left (Nat.le_succ K) (n + 1)
        omega
      have heq : enum (n + 1) (r + s) = ins (Fin.last (n + 1)) K (enum n (q + s)) := by
        apply rank_injective (n + 2)
        have hrk := rank_ins_of_mem_box hK (Fin.last (n + 1)) hu_box
        simp only [Fin.val_last] at hrk
        rw [rank_enum, hrk, rank_enum]
        change r + s = K ^ (n + 2 - (n + 1)) * (K + 1) ^ (n + 1) + (q + s)
        omega
      rw [heq, zeroCount_ins]
      omega

lemma sigma_add_le_of_step {n K m d0 : ℕ}
    (hstep : ∀ t < d0, ∃ s < K, 1 ≤ zeroCount (enum n (m + t * K + s))) :
    σ (n + 1) m + d0 ≤ σ (n + 1) (m + d0 * K) := by
  induction d0 with
  | zero => simp
  | succ d ih =>
    have ih' := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    obtain ⟨s, hs, hzs⟩ := hstep d (Nat.lt_succ_self d)
    have hblock : 1 ≤ ∑ i ∈ Finset.range K, zeroCount (enum n (m + d * K + i)) := by
      calc 1 ≤ zeroCount (enum n (m + d * K + s)) := hzs
        _ ≤ ∑ i ∈ Finset.range K, zeroCount (enum n (m + d * K + i)) :=
          Finset.single_le_sum (f := fun i => zeroCount (enum n (m + d * K + i)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
    have hsplit : σ (n + 1) (m + (d + 1) * K) =
        σ (n + 1) (m + d * K) + ∑ i ∈ Finset.range K, zeroCount (enum n (m + d * K + i)) := by
      rw [sigma_eq_sum_enum, sigma_eq_sum_enum]
      have heq : m + (d + 1) * K = (m + d * K) + K := by ring
      rw [heq, Finset.sum_range_add]
    omega

/-! ### Section 6: Downsets, slices, compression, and the main grid theorem -/

def IsDownset {n : ℕ} (S : Finset (Fin n → ℕ)) : Prop :=
  ∀ x ∈ S, ∀ y : Fin n → ℕ, (∀ i, y i ≤ x i) → y ∈ S

lemma initSeg_downset (n m : ℕ) : IsDownset (initSeg (n + 1) m) := by
  intro x hx y hy
  rw [mem_initSeg] at hx ⊢
  by_cases heq : y = x
  · exact heq ▸ hx
  · exact lt_trans (rank_lt_rank_of_gridLt (gridLt_of_le_of_ne hy heq)) hx

lemma sum_initSeg_le_and_lt {n : ℕ} (f : (Fin (n + 1) → ℕ) → ℕ)
    (hf : ∀ x y, gridLt x y → f x < f y) (A : Finset (Fin (n + 1) → ℕ)) :
    (∑ u ∈ initSeg (n + 1) A.card, f u ≤ ∑ u ∈ A, f u) ∧
      (A ≠ initSeg (n + 1) A.card → ∑ u ∈ initSeg (n + 1) A.card, f u < ∑ u ∈ A, f u) := by
  set I := initSeg (n + 1) A.card
  have hcard : (I \ A).card = (A \ I).card := by
    have h1 := Finset.card_sdiff_add_card_inter I A
    have h2 := Finset.card_sdiff_add_card_inter A I
    rw [Finset.inter_comm] at h2
    have hIA : I.card = A.card := card_initSeg n A.card
    omega
  have hsumI : ∑ u ∈ I, f u = (∑ u ∈ I \ A, f u) + ∑ u ∈ I ∩ A, f u := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I A), Finset.sdiff_union_inter]
  have hsumA : ∑ u ∈ A, f u = (∑ u ∈ A \ I, f u) + ∑ u ∈ I ∩ A, f u := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter A I), Finset.sdiff_union_inter]
  by_cases hemp : (I \ A).Nonempty
  · have hemp' : (A \ I).Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hemp)
    obtain ⟨b0, hb0, hmax⟩ := Finset.exists_max_image (I \ A) f hemp
    obtain ⟨c0, hc0, hmin⟩ := Finset.exists_min_image (A \ I) f hemp'
    have hbc_lt : f b0 < f c0 := by
      apply hf
      rw [← rank_lt_rank_iff]
      have hb_lt : rank (n + 1) b0 < A.card := mem_initSeg.mp (Finset.mem_sdiff.mp hb0).1
      have hc_ge : A.card ≤ rank (n + 1) c0 := by
        by_contra h
        exact (Finset.mem_sdiff.mp hc0).2 (mem_initSeg.mpr (lt_of_not_ge h))
      omega
    have hle1 : ∑ u ∈ I \ A, f u ≤ (I \ A).card * f b0 := by
      simpa [smul_eq_mul] using Finset.sum_le_card_nsmul (I \ A) f (f b0) hmax
    have hle2 : (I \ A).card * f c0 ≤ ∑ u ∈ A \ I, f u := by
      rw [hcard]
      simpa [smul_eq_mul] using Finset.card_nsmul_le_sum (A \ I) f (f c0) hmin
    have hpos : 0 < (I \ A).card := Finset.card_pos.mpr hemp
    have hstrict : ∑ u ∈ I \ A, f u < ∑ u ∈ A \ I, f u := by
      have : (I \ A).card * f b0 < (I \ A).card * f c0 := Nat.mul_lt_mul_of_pos_left hbc_lt hpos
      omega
    exact ⟨by omega, fun _ => by omega⟩
  · have h1 : I \ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have h2 : A \ I = ∅ := Finset.card_eq_zero.mp (by rw [← hcard, h1, Finset.card_empty])
    have heq : A = I := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h2)
      (Finset.sdiff_eq_empty_iff_subset.mp h1)
    exact ⟨by rw [heq], fun hne => False.elim (hne heq)⟩

def slice {n : ℕ} (S : Finset (Fin (n + 1) → ℕ)) (i : Fin (n + 1)) (c : ℕ) : Finset (Fin n → ℕ) :=
  (S.filter (fun x => x i = c)).image (drop i)

lemma mem_slice {n : ℕ} {S : Finset (Fin (n + 1) → ℕ)} {i : Fin (n + 1)} {c : ℕ}
    {u : Fin n → ℕ} : u ∈ slice S i c ↔ ins i c u ∈ S := by
  simp only [slice, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
    rwa [← hxi, ins_drop]
  · intro h
    exact ⟨ins i c u, ⟨h, ins_self i c u⟩, drop_ins i c u⟩

lemma slice_downset {n : ℕ} {S : Finset (Fin (n + 1) → ℕ)} (hS : IsDownset S)
    (i : Fin (n + 1)) (c : ℕ) : IsDownset (slice S i c) := by
  intro u hu v hv
  rw [mem_slice] at hu ⊢
  refine hS _ hu _ (fun r => ?_)
  by_cases hr : r = i
  · subst hr; simp
  · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
    simp only [ins_succAbove]; exact hv r'

lemma slice_anti {n : ℕ} {S : Finset (Fin (n + 1) → ℕ)} (hS : IsDownset S)
    (i : Fin (n + 1)) {c1 c2 : ℕ} (hc : c1 ≤ c2) : slice S i c2 ⊆ slice S i c1 := by
  intro u hu
  rw [mem_slice] at hu ⊢
  refine hS _ hu _ (fun r => ?_)
  by_cases hr : r = i
  · subst hr; simp [hc]
  · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
    simp

lemma pairwiseDisjoint_image_ins {n : ℕ} (i : Fin (n + 1)) (F : ℕ → Finset (Fin n → ℕ)) (C : ℕ) :
    ((Finset.range C : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun c => (F c).image (ins i c)) := by
  intro c1 _ c2 _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨u2, _, h⟩ := Finset.mem_image.mp hx2
  have := congrArg (fun f => f i) h
  simp only [ins_self] at this
  exact hne this.symm

lemma eq_biUnion_slices {n : ℕ} (S : Finset (Fin (n + 1) → ℕ)) (i : Fin (n + 1)) (C : ℕ)
    (hC : ∀ x ∈ S, x i < C) :
    S = (Finset.range C).biUnion (fun c => (slice S i c).image (ins i c)) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_slice]
  constructor
  · intro hx
    exact ⟨x i, hC x hx, drop i x, by rwa [ins_drop], ins_drop i x⟩
  · rintro ⟨c, _, u, hu, rfl⟩
    exact hu

lemma card_eq_sum_slice {n : ℕ} (S : Finset (Fin (n + 1) → ℕ)) (i : Fin (n + 1)) (C : ℕ)
    (hC : ∀ x ∈ S, x i < C) :
    S.card = ∑ c ∈ Finset.range C, (slice S i c).card := by
  conv_lhs => rw [eq_biUnion_slices S i C hC]
  rw [Finset.card_biUnion (pairwiseDisjoint_image_ins i (slice S i) C)]
  refine Finset.sum_congr rfl (fun c _ => Finset.card_image_of_injective _ (ins_injective i c))

lemma projSum_eq_sum_slice {n : ℕ} (S : Finset (Fin (n + 1) → ℕ)) (i : Fin (n + 1)) (C : ℕ)
    (hC1 : 1 ≤ C) (hC : ∀ x ∈ S, x i < C) :
    projSum S = (slice S i 0).card + ∑ c ∈ Finset.range C, projSum (slice S i c) := by
  conv_lhs => rw [projSum, eq_biUnion_slices S i C hC]
  rw [Finset.sum_biUnion (pairwiseDisjoint_image_ins i (slice S i) C)]
  have hterm : ∀ c ∈ Finset.range C,
      ∑ x ∈ (slice S i c).image (ins i c), zeroCount x =
        (if c = 0 then (slice S i c).card else 0) + projSum (slice S i c) := by
    intro c _
    rw [Finset.sum_image (fun _ _ _ _ h => ins_injective i c h)]
    simp_rw [zeroCount_ins]
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    split_ifs <;> simp [projSum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (show 0 < C by omega))]

lemma sum_rank_eq_sum_slice {n : ℕ} (S : Finset (Fin (n + 1) → ℕ)) (i : Fin (n + 1)) (C : ℕ)
    (hC : ∀ x ∈ S, x i < C) :
    ∑ x ∈ S, rank (n + 1) x =
      ∑ c ∈ Finset.range C, ∑ u ∈ slice S i c, rank (n + 1) (ins i c u) := by
  conv_lhs => rw [eq_biUnion_slices S i C hC]
  rw [Finset.sum_biUnion (pairwiseDisjoint_image_ins i (slice S i) C)]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_image (fun _ _ _ _ h => ins_injective i c h))

def compress {n : ℕ} (S : Finset (Fin (n + 2) → ℕ)) (i : Fin (n + 2)) (C : ℕ) :
    Finset (Fin (n + 2) → ℕ) :=
  (Finset.range C).biUnion (fun c => (initSeg (n + 1) (slice S i c).card).image (ins i c))

lemma mem_compress {n : ℕ} {S : Finset (Fin (n + 2) → ℕ)} {i : Fin (n + 2)} {C : ℕ}
    {x : Fin (n + 2) → ℕ} :
    x ∈ compress S i C ↔ x i < C ∧ drop i x ∈ initSeg (n + 1) (slice S i (x i)).card := by
  simp only [compress, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, u, hu, rfl⟩
    rw [ins_self, drop_ins]
    exact ⟨hc, hu⟩
  · rintro ⟨hc, hu⟩
    exact ⟨x i, hc, drop i x, hu, ins_drop i x⟩

lemma slice_compress {n : ℕ} (S : Finset (Fin (n + 2) → ℕ)) (i : Fin (n + 2)) (C c : ℕ) :
    slice (compress S i C) i c = if c < C then initSeg (n + 1) (slice S i c).card else ∅ := by
  ext u
  rw [mem_slice, mem_compress, ins_self, drop_ins]
  split_ifs with hc
  · simp [hc]
  · simp [hc]

lemma compress_downset {n : ℕ} {S : Finset (Fin (n + 2) → ℕ)} (hS : IsDownset S)
    (i : Fin (n + 2)) (C : ℕ) : IsDownset (compress S i C) := by
  intro x hx y hy
  rw [mem_compress] at hx ⊢
  refine ⟨lt_of_le_of_lt (hy i) hx.1, ?_⟩
  have hcard_le : (slice S i (x i)).card ≤ (slice S i (y i)).card :=
    Finset.card_le_card (slice_anti hS i (hy i))
  have h1 : drop i y ∈ initSeg (n + 1) (slice S i (x i)).card :=
    initSeg_downset n _ (drop i x) hx.2 (drop i y) (fun r => hy (i.succAbove r))
  exact initSeg_mono hcard_le h1

lemma card_compress {n : ℕ} (S : Finset (Fin (n + 2) → ℕ)) (i : Fin (n + 2)) (C : ℕ)
    (hC : ∀ x ∈ S, x i < C) : (compress S i C).card = S.card := by
  rw [compress, Finset.card_biUnion (pairwiseDisjoint_image_ins i _ C), card_eq_sum_slice S i C hC]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.card_image_of_injective _ (ins_injective i c), card_initSeg]

lemma slice_box_eq {n K : ℕ} (j : Fin (n + 2)) {c : ℕ} (hc : c < K) :
    slice (box (n + 2) K j.val) j c = box (n + 1) K j.val := by
  ext u
  rw [mem_slice, mem_box, mem_box]
  constructor
  · intro hu r'
    have h := hu (j.succAbove r')
    rw [ins_succAbove] at h
    have hval := succAbove_val j r'
    split_ifs at h hval ⊢ <;> omega
  · intro hu r
    by_cases hr : r = j
    · subst hr; rw [ins_self]; simp [hc]
    · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
      rw [ins_succAbove]
      have h := hu r'
      have hval := succAbove_val j r'
      split_ifs at h hval ⊢ <;> omega

lemma sigma_box_decomp {n K : ℕ} (hK : 1 ≤ K) (j : Fin (n + 2)) :
    σ (n + 2) (K ^ (n + 2 - j.val) * (K + 1) ^ j.val) =
      K ^ (n + 1 - j.val) * (K + 1) ^ j.val +
        K * σ (n + 1) (K ^ (n + 1 - j.val) * (K + 1) ^ j.val) := by
  rw [← projSum_initSeg_eq_sigma, initSeg_box hK (Nat.le_of_lt j.isLt)]
  have hC : ∀ x ∈ box (n + 2) K j.val, x j < K := by
    intro x hx; have := (mem_box.mp hx) j; simpa using this
  rw [projSum_eq_sum_slice (box (n + 2) K j.val) j K hK hC]
  rw [slice_box_eq j hK, card_box (Nat.le_of_lt_succ j.isLt)]
  congr 1
  have hterm : ∀ c ∈ Finset.range K,
      projSum (slice (box (n + 2) K j.val) j c) =
        σ (n + 1) (K ^ (n + 1 - j.val) * (K + 1) ^ j.val) := by
    intro c hc
    rw [slice_box_eq j (Finset.mem_range.mp hc),
      ← initSeg_box hK (Nat.le_of_lt_succ j.isLt), projSum_initSeg_eq_sigma]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- The core extremal theorem: every finite downset `S ⊆ ℕ^{n+1}` has `σ (n + 1) |S| ≤ projSum S`. -/
theorem sigma_le_projSum : ∀ (n : ℕ) (S : Finset (Fin (n + 1) → ℕ)),
    IsDownset S → σ (n + 1) S.card ≤ projSum S
  | 0, S, hS => by
    by_cases hemp : S = ∅
    · subst hemp; simp [σ, projSum]
    · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have h0 : (0 : Fin 1 → ℕ) ∈ S := hS x0 hx0 0 (fun _ => Nat.zero_le _)
      have h1 : 1 ≤ projSum S := by
        calc 1 = zeroCount (0 : Fin 1 → ℕ) := (zeroCount_zero 1).symm
          _ ≤ ∑ x ∈ S, zeroCount x := Finset.single_le_sum (f := zeroCount) (fun _ _ => Nat.zero_le _) h0
      have hcard_pos : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨x0, hx0⟩
      have hsig : σ 1 S.card = 1 := by
        unfold σ
        simp only [hcard_pos, ↓reduceIte]
        simp [OMA.S_mo_232317.deriv, σ]
      change σ 1 S.card ≤ projSum S
      omega
  | n + 1, S, hS => by
    have ih_dim : ∀ T : Finset (Fin (n + 1) → ℕ), IsDownset T → σ (n + 1) T.card ≤ projSum T :=
      sigma_le_projSum n
    suffices hW : ∀ W : ℕ, ∀ S : Finset (Fin (n + 2) → ℕ),
        IsDownset S → (∑ x ∈ S, rank (n + 2) x) = W → σ (n + 2) S.card ≤ projSum S from
      hW _ S hS rfl
    intro W
    induction W using Nat.strong_induction_on with
    | h W ihW =>
      intro S hS hWS
      by_cases hcomp : ∀ (i : Fin (n + 2)) (c : ℕ), slice S i c = initSeg (n + 1) (slice S i c).card
      · -- S is compressed in all coordinates!
        by_cases hemp : S = ∅
        · subst hemp; simp [σ, projSum]
        · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
          obtain ⟨y, hyS, hymax⟩ := Finset.exists_max_image S (rank (n + 2)) hne
          by_cases hMy0 : maxCoord y = 0
          · have hy0 : y = 0 := maxCoord_eq_zero_iff.mp hMy0
            have hSeq : S = initSeg (n + 2) 1 := by
              ext x
              rw [mem_initSeg]
              constructor
              · intro hx
                have hle := hymax x hx
                rw [hy0, rank_zero] at hle
                change rank (n + 2) x < 1
                omega
              · intro hlt
                change rank (n + 2) x < 1 at hlt
                have hr0 : rank (n + 2) x = 0 := by omega
                have hx0 : x = 0 := rank_injective (n + 2) (hr0.trans (rank_zero (n + 2)).symm)
                rwa [hx0, ← hy0]
            rw [hSeq, card_initSeg, projSum_initSeg_eq_sigma]
          · set K := maxCoord y
            set j := lastMax y
            have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hMy0
            set F := K ^ (n + 1 - j.val) * (K + 1) ^ j.val
            have hF_card : (box (n + 1) K j.val).card = F := card_box (Nat.le_of_lt_succ j.isLt)
            have hboxF : initSeg (n + 1) F = box (n + 1) K j.val :=
              initSeg_box hK1 (Nat.le_of_lt_succ j.isLt)
            -- Every x ∈ S has x j ≤ K and drop j x ∈ box (n + 1) K j.val
            have hx_bounds : ∀ x ∈ S, x j ≤ K ∧ drop j x ∈ box (n + 1) K j.val := by
              intro x hx
              have hnotgt : ¬ gridLt y x := rank_le_rank_iff.mp (hymax x hx)
              have hMx_le : maxCoord x ≤ K := by
                by_contra h
                exact hnotgt (Or.inl (lt_of_not_ge h))
              have hxj_le : x j ≤ K := le_trans (le_maxCoord x j) hMx_le
              refine ⟨hxj_le, ?_⟩
              rw [mem_box]
              intro r'
              change x (j.succAbove r') < if r'.val < j.val then K + 1 else K
              split_ifs with hr'
              · have := le_maxCoord x (j.succAbove r'); omega
              · have hgt_j : j < j.succAbove r' := by
                  rw [Fin.lt_def, succAbove_val, if_neg hr']
                  omega
                by_contra hge
                have hvalK : x (j.succAbove r') = K := by
                  have := le_maxCoord x (j.succAbove r'); omega
                have hMx_eq : maxCoord x = K := le_antisymm hMx_le (hvalK ▸ le_maxCoord x _)
                have hpx_gt : j < lastMax x := lt_of_lt_of_le hgt_j (le_lastMax_of_eq x (hvalK.trans hMx_eq.symm))
                exact hnotgt (Or.inr ⟨hMx_eq.symm, Or.inl hpx_gt⟩)
            have hC_bound : ∀ x ∈ S, x j < K + 1 := fun x hx => Nat.lt_succ_of_le (hx_bounds x hx).1
            have hslice_sub : ∀ c, slice S j c ⊆ box (n + 1) K j.val := by
              intro c u hu
              have hx := mem_slice.mp hu
              simpa [drop_ins] using (hx_bounds _ hx).2
            let a : ℕ → ℕ := fun c => (slice S j c).card
            have ha_le : ∀ c, a c ≤ F := fun c => by
              rw [← hF_card]; exact Finset.card_le_card (hslice_sub c)
            have ha_anti : ∀ c1 c2, c1 ≤ c2 → a c2 ≤ a c1 := fun c1 c2 h =>
              Finset.card_le_card (slice_anti hS j h)
            have haK_pos : 1 ≤ a K := by
              have hyj : y j = K := apply_lastMax y
              have : drop j y ∈ slice S j K := by
                rw [mem_slice, ← hyj, ins_drop]; exact hyS
              exact Finset.card_pos.mpr ⟨drop j y, this⟩
            by_cases haK_full : a K = F
            · -- S = initSeg (n + 2) (K * F + F)
              have hslice_full : ∀ c < K + 1, slice S j c = box (n + 1) K j.val := by
                intro c hc
                have hge : F ≤ a c := haK_full ▸ ha_anti c K (Nat.le_of_lt_succ hc)
                exact Finset.eq_of_subset_of_card_le (hslice_sub c) (by rw [hF_card]; exact hge)
              have hKF_eq : K ^ (n + 2 - j.val) * (K + 1) ^ j.val + F = (K + 1) * F := by
                have hsub : n + 2 - j.val = (n + 1 - j.val) + 1 := by omega
                rw [hsub, pow_succ]; simp only [F]; ring
              have hSeq : S = initSeg (n + 2) (K ^ (n + 2 - j.val) * (K + 1) ^ j.val + F) := by
                rw [initSeg_split hK1 j (le_refl F), hboxF]
                rw [eq_biUnion_slices S j (K + 1) hC_bound, Finset.range_add_one, Finset.biUnion_insert]
                rw [hslice_full K (Nat.lt_succ_self K), Finset.union_comm]
                congr 1
                have hbox_bi : box (n + 2) K j.val =
                    (Finset.range K).biUnion (fun c => (box (n + 1) K j.val).image (ins j c)) := by
                  conv_lhs => rw [eq_biUnion_slices (box (n + 2) K j.val) j K
                    (fun x hx => by have := (mem_box.mp hx) j; simpa using this)]
                  refine Finset.biUnion_congr rfl (fun c hc => ?_)
                  rw [slice_box_eq j (Finset.mem_range.mp hc)]
                rw [hbox_bi]
                refine Finset.biUnion_congr rfl (fun c hc => ?_)
                rw [hslice_full c (Nat.lt_succ_of_lt (Finset.mem_range.mp hc))]
              rw [hSeq, card_initSeg, projSum_initSeg_eq_sigma]
            · -- a K < F
              have haK_lt : a K < F := lt_of_le_of_ne (ha_le K) haK_full
              let d : ℕ → ℕ := fun c => F - a c
              set D := ∑ c ∈ Finset.range K, d c
              have hKF_mul : K ^ (n + 2 - j.val) * (K + 1) ^ j.val = K * F := by
                have hsub : n + 2 - j.val = (n + 1 - j.val) + 1 := by omega
                rw [hsub, pow_succ]; simp only [F]; ring
              have hcard_rel : S.card + D = K ^ (n + 2 - j.val) * (K + 1) ^ j.val + a K := by
                rw [card_eq_sum_slice S j (K + 1) hC_bound, Finset.sum_range_succ, hKF_mul]
                have hsum_ad : (∑ c ∈ Finset.range K, a c) + D = K * F := by
                  rw [← Finset.sum_add_distrib]
                  have hterm : ∀ c ∈ Finset.range K, a c + d c = F := fun c _ => by
                    have := ha_le c; simp only [d]; omega
                  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
                change (∑ c ∈ Finset.range K, a c) + a K + D = K * F + a K
                omega
              have hd0_le_D : d 0 * K ≤ D := by
                calc d 0 * K = ∑ _c ∈ Finset.range K, d 0 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
                  _ ≤ ∑ c ∈ Finset.range K, d c := by
                    refine Finset.sum_le_sum (fun c _ => ?_)
                    have := ha_anti 0 c (Nat.zero_le c)
                    have := ha_le 0
                    simp only [d]; omega
              -- Critical Claim 1: every missing point in slice c < K has zeroCount = 0!
              have hcrit1 : ∀ c < K, ∀ u ∈ box (n + 1) K j.val, u ∉ slice S j c → zeroCount u = 0 := by
                intro c hc u hu hnot
                rw [zeroCount_eq_zero_iff]
                intro r' hu0
                let r := j.succAbove r'
                let w := ins j c u
                have hw_box : w ∈ box (n + 2) K j.val := by
                  rw [← mem_slice, slice_box_eq j hc]; exact hu
                have hw_lt_e : gridLt w (ePoint K j) := (mem_box_iff_gridLt_ePoint hK1 j w).mp hw_box
                have he_mem : ePoint K j ∈ S := by
                  refine hS y hyS (ePoint K j) (fun t => ?_)
                  by_cases ht : t = j
                  · rw [ht]; simp only [ePoint, Function.update_self]; exact le_of_eq (apply_lastMax y).symm
                  · simp [ePoint, ht]
                have hwr : w r = ePoint K j r := by
                  have hne : r ≠ j := Fin.succAbove_ne j r'
                  simp only [w, r, ins_succAbove, hu0, ePoint, Function.update_of_ne hne, Pi.zero_apply]
                have hdrop_lt : gridLt (drop r w) (drop r (ePoint K j)) :=
                  (gridLt_iff_drop hwr).mp hw_lt_e
                have he_slice : drop r (ePoint K j) ∈ slice S r (w r) := by
                  rw [mem_slice, hwr, ins_drop]; exact he_mem
                rw [hcomp r (w r), mem_initSeg] at he_slice
                have hw_slice : drop r w ∈ slice S r (w r) := by
                  rw [hcomp r (w r), mem_initSeg]
                  exact lt_trans (rank_lt_rank_of_gridLt hdrop_lt) he_slice
                have hw_mem : w ∈ S := by
                  have := mem_slice.mp hw_slice
                  rwa [ins_drop] at this
                exact hnot (mem_slice.mpr hw_mem)
              -- Hence every slice c < K has projSum = σ (n + 1) F!
              have hproj_slice : ∀ c < K, projSum (slice S j c) = σ (n + 1) F := by
                intro c hc
                have hsdiff : projSum (box (n + 1) K j.val) =
                    projSum (box (n + 1) K j.val \ slice S j c) + projSum (slice S j c) := by
                  unfold projSum
                  rw [Finset.sum_sdiff (hslice_sub c)]
                have hzero_sdiff : projSum (box (n + 1) K j.val \ slice S j c) = 0 := by
                  apply Finset.sum_eq_zero
                  intro u hu
                  obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
                  exact hcrit1 c hc u hu1 hu2
                rw [hzero_sdiff, zero_add, ← hboxF, projSum_initSeg_eq_sigma] at hsdiff
                exact hsdiff.symm
              -- Exact identity: projSum S + d 0 = σ (n + 2) (S.card + D)
              have hproj_id : projSum S + d 0 = σ (n + 2) (S.card + D) := by
                rw [hcard_rel, sigma_split hK1 j (le_of_lt haK_lt), sigma_box_decomp hK1 j]
                rw [projSum_eq_sum_slice S j (K + 1) (by omega) hC_bound, Finset.sum_range_succ]
                have hsumK : ∑ c ∈ Finset.range K, projSum (slice S j c) = K * σ (n + 1) F := by
                  rw [Finset.sum_congr rfl (fun c hc => hproj_slice c (Finset.mem_range.mp hc)),
                    Finset.sum_const, Finset.card_range, smul_eq_mul]
                have hlast : projSum (slice S j K) = σ (n + 1) (a K) := by
                  rw [hcomp j K, projSum_initSeg_eq_sigma]
                rw [hsumK, hlast]
                have ha0_le : a 0 ≤ F := ha_le 0
                change a 0 + (K * σ (n + 1) F + σ (n + 1) (a K)) + (F - a 0) =
                  F + K * σ (n + 1) F + σ (n + 1) (a K)
                omega
              -- Now finish by splitting on d 0 = 0 vs 1 ≤ d 0!
              by_cases hd0 : d 0 = 0
              · have hle : σ (n + 2) S.card ≤ σ (n + 2) (S.card + D) :=
                  sigma_mono (n + 1) (Nat.le_add_right _ _)
                omega
              · have hd0_pos : 1 ≤ d 0 := Nat.pos_of_ne_zero hd0
                have hstep : ∀ t < d 0, ∃ s < K, 1 ≤ zeroCount (enum (n + 1) (S.card + t * K + s)) := by
                  intro t ht
                  have hbound_t : S.card + t * K + K ≤ S.card + D := by
                    have hmul : (t + 1) * K ≤ d 0 * K := Nat.mul_le_mul_right K (Nat.succ_le_of_lt ht)
                    have heq : S.card + t * K + K = S.card + (t + 1) * K := by ring
                    omega
                  rw [hcard_rel] at hbound_t
                  by_cases hj_last : j.val < n + 1
                  · apply exists_zeroCount_pos_of_range_subset_box hK1
                    have hbox_le : K ^ (n + 2 - j.val) * (K + 1) ^ j.val + a K ≤
                        (box (n + 2) K (n + 1)).card := by
                      have hstep_box : K ^ (n + 2 - j.val) * (K + 1) ^ j.val + F =
                          (box (n + 2) K (j.val + 1)).card := by
                        rw [card_box (Nat.succ_le_of_lt j.isLt)]
                        have hsub1 : n + 2 - j.val = (n + 1 - j.val) + 1 := by omega
                        have hsub2 : n + 2 - (j.val + 1) = n + 1 - j.val := by omega
                        rw [hsub1, hsub2, pow_succ, pow_succ]; simp only [F]; ring
                      have hmono := Finset.card_le_card (box_mono_j (n := n + 2) (K := K) (j1 := j.val + 1) (j2 := n + 1) (by omega))
                      omega
                    exact le_trans hbound_t hbox_le
                  · -- j = Fin.last (n + 1): Critical Claim 2 gives a K ≤ K ^ (n + 1)!
                    have hjeq : j = Fin.last (n + 1) := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
                    have haK_le_pow : a K ≤ K ^ (n + 1) := by
                      by_contra hgt
                      push Not at hgt
                      let e0 : Fin (n + 1) → ℕ := ePoint K (0 : Fin (n + 1))
                      have he0_mem : e0 ∈ slice S j K := by
                        rw [hcomp j K, mem_initSeg, rank_ePoint hK1 (0 : Fin (n + 1))]
                        simpa using hgt
                      let xv := ins j K e0
                      have hxv_mem : xv ∈ S := mem_slice.mp he0_mem
                      let w := ins j 0 (fun _ : Fin (n + 1) => K)
                      have hw_box : w ∈ box (n + 2) K j.val := by
                        rw [mem_box]
                        intro r
                        by_cases hr : r = j
                        · rw [hr]; dsimp only [w]; rw [ins_self]; simp; omega
                        · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hr
                          dsimp only [w]; rw [ins_succAbove]
                          have hlt : (j.succAbove r').val < j.val := by
                            rw [hjeq, Fin.val_last, succAbove_val, Fin.val_last]
                            have := r'.isLt
                            simp [this]
                          simp [hlt]
                      have hw_lt_xv : gridLt w xv := by
                        have h1 : gridLt w (ePoint K j) := (mem_box_iff_gridLt_ePoint hK1 j w).mp hw_box
                        have he0_box : e0 ∈ box (n + 1) K j.val := by
                          rw [hjeq, Fin.val_last, box_full, mem_cube]
                          intro r
                          by_cases hr : r = 0
                          · subst hr; simp [e0, ePoint]
                          · simp [e0, ePoint, hr]
                        have h2 : rank (n + 2) (ePoint K j) ≤ rank (n + 2) xv := by
                          rw [rank_ePoint hK1 j, rank_ins_of_mem_box hK1 j he0_box]
                          omega
                        have h1' : rank (n + 2) w < rank (n + 2) (ePoint K j) := rank_lt_rank_of_gridLt h1
                        exact rank_lt_rank_iff.mp (lt_of_lt_of_le h1' h2)
                      have h0_succ : j.succAbove (0 : Fin (n + 1)) = (0 : Fin (n + 2)) := by
                        apply Fin.ext
                        rw [succAbove_val, hjeq, Fin.val_last]
                        simp
                      have hw0 : w 0 = xv 0 := by
                        rw [← h0_succ]
                        simp [w, xv, e0, ePoint]
                      have hxv_slice0 : drop 0 xv ∈ slice S 0 (w 0) := by
                        rw [mem_slice, hw0, ins_drop]; exact hxv_mem
                      rw [hcomp 0 (w 0), mem_initSeg] at hxv_slice0
                      have hw_slice0 : drop 0 w ∈ slice S 0 (w 0) := by
                        rw [hcomp 0 (w 0), mem_initSeg]
                        exact lt_trans (rank_lt_rank_of_gridLt ((gridLt_iff_drop hw0).mp hw_lt_xv)) hxv_slice0
                      have hw_mem : w ∈ S := by
                        have := mem_slice.mp hw_slice0
                        rwa [ins_drop] at this
                      have hallK_mem : (fun _ : Fin (n + 1) => K) ∈ slice S j 0 := by
                        rw [mem_slice]; exact hw_mem
                      have hbox_sub : box (n + 1) K j.val ⊆ slice S j 0 := by
                        intro u hu
                        refine slice_downset hS j 0 _ hallK_mem u (fun r => ?_)
                        rw [hjeq, Fin.val_last, box_full, mem_cube] at hu
                        exact Nat.le_of_lt_succ (hu r)
                      have hF_le : F ≤ a 0 := by
                        rw [← hF_card]; exact Finset.card_le_card hbox_sub
                      have : d 0 = 0 := by simp only [d]; omega
                      omega
                    apply exists_zeroCount_pos_of_range_subset_top hK1 haK_le_pow
                    have hB_eq : (box (n + 2) K (n + 1)).card = K ^ (n + 2 - j.val) * (K + 1) ^ j.val := by
                      rw [hjeq, Fin.val_last, card_box (by omega)]
                    omega
                have hgain : σ (n + 2) S.card + d 0 ≤ σ (n + 2) (S.card + d 0 * K) :=
                  sigma_add_le_of_step hstep
                have hmono : σ (n + 2) (S.card + d 0 * K) ≤ σ (n + 2) (S.card + D) :=
                  sigma_mono (n + 1) (show S.card + d 0 * K ≤ S.card + D by omega)
                omega
      · -- Not compressed: pick `(i, c0)` where slice differs from `initSeg` and compress!
        push Not at hcomp
        obtain ⟨i, c0, hc0_ne⟩ := hcomp
        let C := (S.sup (fun x => x i)) + 1
        have hC_bound : ∀ x ∈ S, x i < C := fun x hx =>
          Nat.lt_succ_of_le (Finset.le_sup (f := fun x => x i) hx)
        have hC1 : 1 ≤ C := Nat.succ_pos _
        have hc0_lt : c0 < C := by
          by_contra hge
          have hemp : slice S i c0 = ∅ := by
            ext u
            simp only [mem_slice, Finset.notMem_empty, iff_false]
            intro hmem
            have := hC_bound _ hmem
            rw [ins_self] at this
            omega
          apply hc0_ne
          rw [hemp, Finset.card_empty]
          ext u; simp [mem_initSeg]
        let S' := compress S i C
        have hS'_down : IsDownset S' := compress_downset hS i C
        have hS'_card : S'.card = S.card := card_compress S i C hC_bound
        have hS'_C : ∀ x ∈ S', x i < C := fun x hx => (mem_compress.mp hx).1
        have hS'_proj : projSum S' ≤ projSum S := by
          rw [projSum_eq_sum_slice S' i C hC1 hS'_C, projSum_eq_sum_slice S i C hC1 hC_bound]
          have h0_eq : (slice S' i 0).card = (slice S i 0).card := by
            rw [slice_compress, if_pos (show 0 < C by omega), card_initSeg]
          rw [h0_eq]
          refine Nat.add_le_add_left ?_ _
          refine Finset.sum_le_sum (fun c hc => ?_)
          rw [slice_compress, if_pos (Finset.mem_range.mp hc), projSum_initSeg_eq_sigma]
          exact ih_dim (slice S i c) (slice_downset hS i c)
        have hS'_weight : ∑ x ∈ S', rank (n + 2) x < W := by
          rw [← hWS, sum_rank_eq_sum_slice S' i C hS'_C, sum_rank_eq_sum_slice S i C hC_bound]
          have hmono_c : ∀ c, ∀ u v : Fin (n + 1) → ℕ, gridLt u v →
              rank (n + 2) (ins i c u) < rank (n + 2) (ins i c v) := by
            intro c u v huv
            rw [rank_lt_rank_iff, gridLt_iff_drop (i := i) (by simp), drop_ins, drop_ins]
            exact huv
          apply Finset.sum_lt_sum
          · intro c hc
            rw [slice_compress, if_pos (Finset.mem_range.mp hc)]
            exact (sum_initSeg_le_and_lt _ (hmono_c c) (slice S i c)).1
          · refine ⟨c0, Finset.mem_range.mpr hc0_lt, ?_⟩
            rw [slice_compress, if_pos hc0_lt]
            exact (sum_initSeg_le_and_lt _ (hmono_c c0) (slice S i c0)).2 hc0_ne
        calc σ (n + 2) S.card
            = σ (n + 2) S'.card := by rw [hS'_card]
          _ ≤ projSum S' := ihW _ hS'_weight S' hS'_down rfl
          _ ≤ projSum S := hS'_proj

/-! ### Section 7: Deduction of the main theorem -/

theorem main_proof : ∀ (k n : ℕ) (m : Fin k → ℕ), 1 ≤ k → 1 ≤ n → (∀ i, 1 ≤ m i) →
    σ n (∑ i, m i) ≤ ∑ i, σ (n - 1) (m i) + Finset.univ.sup m := by
  intro k n m hk hn hm
  cases n with
  | zero => omega
  | succ d =>
    cases d with
    | zero =>
      -- n = 1
      let i0 : Fin k := ⟨0, hk⟩
      have hsup1 : 1 ≤ Finset.univ.sup m :=
        le_trans (hm i0) (Finset.le_sup (f := m) (Finset.mem_univ i0))
      have hsum_pos : 1 ≤ ∑ i : Fin k, m i :=
        le_trans (hm i0) (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0))
      have hsig1 : σ 1 (∑ i, m i) = 1 := by
        unfold σ
        have hne0 : ∑ i, m i ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        simp [OMA.S_mo_232317.deriv, σ]
      change σ 1 (∑ i, m i) ≤ ∑ i, σ 0 (m i) + Finset.univ.sup m
      rw [hsig1]
      simp only [σ, Finset.sum_const_zero, zero_add]
      exact hsup1
    | succ d' =>
      -- n = d' + 2
      let e : Equiv.Perm (Fin k) := (Fin.revPerm).trans (Tuple.sort m)
      let m' : Fin k → ℕ := fun i => m (e i)
      have hm'_anti : ∀ i j : Fin k, i ≤ j → m' j ≤ m' i := by
        intro i j hij
        have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
        exact Tuple.monotone_sort m hrev
      have hsum_m : ∑ i : Fin k, m' i = ∑ i : Fin k, m i :=
        Equiv.sum_comp e m
      have hsum_sig : ∑ i : Fin k, σ (d' + 1) (m' i) = ∑ i : Fin k, σ (d' + 1) (m i) :=
        Equiv.sum_comp e (fun i => σ (d' + 1) (m i))
      have hsup_eq : m' ⟨0, hk⟩ = Finset.univ.sup m := by
        apply le_antisymm
        · exact Finset.le_sup (f := m) (Finset.mem_univ (e ⟨0, hk⟩))
        · refine Finset.sup_le (fun i _ => ?_)
          have h0le : (⟨0, hk⟩ : Fin k) ≤ e.symm i := Fin.le_def.mpr (Nat.zero_le _)
          have := hm'_anti ⟨0, hk⟩ (e.symm i) h0le
          simpa [m'] using this
      let S : Finset (Fin (d' + 2) → ℕ) :=
        (Finset.univ : Finset (Fin k)).biUnion (fun c => (initSeg (d' + 1) (m' c)).image (ins 0 c.val))
      have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
          (fun c => (initSeg (d' + 1) (m' c)).image (ins 0 c.val)) := by
        intro c1 _ c2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨u2, _, h⟩ := Finset.mem_image.mp hx2
        have hval := congrArg (fun f => f 0) h
        simp only [ins_self] at hval
        exact hne (Fin.ext hval.symm)
      have hS_down : IsDownset S := by
        intro x hx y hy
        simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hx ⊢
        obtain ⟨c, u, hu, rfl⟩ := hx
        have hy0_lt : y 0 < k := lt_of_le_of_lt (by simpa [ins_self] using hy 0) c.isLt
        let c' : Fin k := ⟨y 0, hy0_lt⟩
        have hc'_le : c' ≤ c := by simpa [c', Fin.le_def, ins_self] using hy 0
        have hm'_le : m' c ≤ m' c' := hm'_anti c' c hc'_le
        refine ⟨c', drop 0 y, ?_, ins_drop 0 y⟩
        have h1 : drop 0 y ∈ initSeg (d' + 1) (m' c) :=
          initSeg_downset d' (m' c) u hu (drop 0 y) (fun r => by
            have := hy ((0 : Fin (d' + 2)).succAbove r)
            rwa [ins_succAbove] at this)
        exact initSeg_mono hm'_le h1
      have hS_card : S.card = ∑ i : Fin k, m i := by
        rw [Finset.card_biUnion hdisj, ← hsum_m]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.card_image_of_injective _ (ins_injective 0 c.val), card_initSeg]
      have hS_proj : projSum S = ∑ i : Fin k, σ (d' + 1) (m i) + Finset.univ.sup m := by
        rw [projSum, Finset.sum_biUnion hdisj]
        have hterm : ∀ c : Fin k,
            ∑ x ∈ (initSeg (d' + 1) (m' c)).image (ins 0 c.val), zeroCount x =
              (if c = ⟨0, hk⟩ then m' c else 0) + σ (d' + 1) (m' c) := by
          intro c
          rw [Finset.sum_image (fun _ _ _ _ h => ins_injective 0 c.val h)]
          simp_rw [zeroCount_ins]
          rw [Finset.sum_add_distrib, Finset.sum_const, card_initSeg, smul_eq_mul]
          change m' c * (if c.val = 0 then 1 else 0) + projSum (initSeg (d' + 1) (m' c)) = _
          rw [projSum_initSeg_eq_sigma]
          have hiff : c.val = 0 ↔ c = ⟨0, hk⟩ := by
            constructor
            · intro h; exact Fin.ext h
            · intro h; rw [h]
          by_cases hc0 : c = ⟨0, hk⟩
          · simp [hc0]
          · have : c.val ≠ 0 := fun h => hc0 (hiff.mp h)
            simp [hc0, this]
        rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib,
          Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hsup_eq, hsum_sig, add_comm]
      have hmain := sigma_le_projSum (d' + 1) S hS_down
      rw [hS_card, hS_proj] at hmain
      simpa using hmain

end Mo232317

theorem OMA.solution : type_of% @OMA.S_mo_232317.main :=
  Mo232317.main_proof
