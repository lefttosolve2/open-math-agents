import OMAStatements.S_mo_456826

namespace OMA.X_mo_456826

open OMA.S_mo_456826 BigOperators Finset
open scoped Topology

abbrev Draw (n : ℕ) := Fin (2 * n) → Fin n

def firstDraws (n t : ℕ) : Finset (Fin (2 * n)) := univ.filter (fun i => i.val < t)

lemma mem_firstDraws {n t : ℕ} {i : Fin (2 * n)} : i ∈ firstDraws n t ↔ i.val < t := by
  simp [firstDraws]

lemma firstDraws_mono (n : ℕ) : Monotone (firstDraws n) := by
  intro i j hij a ha
  exact mem_firstDraws.mpr ((mem_firstDraws.mp ha).trans_le hij)

lemma firstDraws_succ {n t : ℕ} (ht : t < 2 * n) :
    firstDraws n (t + 1) = insert ⟨t, ht⟩ (firstDraws n t) := by
  ext i
  simp only [mem_firstDraws, mem_insert]
  constructor
  · intro hi
    by_cases h : i.val = t
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (by omega)
  · rintro (rfl | hi)
    · exact Nat.lt_succ_self _
    · omega

lemma firstDraws_card {n t : ℕ} (ht : t ≤ 2 * n) : (firstDraws n t).card = t := by
  induction t with
  | zero => simp [firstDraws]
  | succ t ih =>
    rw [firstDraws_succ (show t < 2 * n by omega), card_insert_of_notMem, ih (by omega)]
    simp [mem_firstDraws]

def seen {n : ℕ} (w : Draw n) (t : ℕ) := (firstDraws n t).image w

lemma seen_card {n : ℕ} (w : Draw n) (t : ℕ) :
    distinctCount w t = (seen w t).card := rfl

lemma seen_mono {n : ℕ} (w : Draw n) : Monotone (seen w) :=
  fun _ _ hij => image_subset_image (firstDraws_mono n hij)

lemma count_mono {n : ℕ} (w : Draw n) : Monotone (distinctCount w) :=
  fun _ _ hij => card_le_card (seen_mono w hij)

lemma count_le {n : ℕ} (w : Draw n) (t : ℕ) : distinctCount w t ≤ n := by
  rw [seen_card]
  simpa using card_le_univ (seen w t)

lemma count_one {n : ℕ} (hn : 0 < n) (w : Draw n) : distinctCount w 1 = 1 := by
  have hfirst : firstDraws n 1 = {⟨0, by omega⟩} := by
    rw [firstDraws_succ (t := 0) (by omega)]
    simp [firstDraws]
  rw [seen_card, seen, hfirst, image_singleton, card_singleton]

lemma stop_member_le {n T : ℕ} (hn : 0 < n) (w : Draw n)
    (hT : 1 ≤ T) (hle : 2 * distinctCount w T ≤ T) :
    (1 ≤ stopTime w ∧ stopTime w = 2 * distinctCount w (stopTime w)) ∧ stopTime w ≤ T := by
  let U := {t : ℕ | 1 ≤ t ∧ 2 * distinctCount w t ≤ t}
  have hU : U.Nonempty := ⟨T, hT, hle⟩
  let j := sInf U
  have hj : 1 ≤ j ∧ 2 * distinctCount w j ≤ j := Nat.sInf_mem hU
  have hj1 : 1 < j := by
    by_contra! h
    have he : j = 1 := by omega
    rw [he, count_one hn] at hj
    omega
  have hprev : j - 1 ∉ U := by
    intro hh
    have := Nat.sInf_le hh
    change j ≤ j - 1 at this
    omega
  have hlt : j - 1 < 2 * distinctCount w (j - 1) := by
    by_contra! hh
    exact hprev ⟨by omega, hh⟩
  have hm := count_mono w (show j - 1 ≤ j by omega)
  have hhit : j = 2 * distinctCount w j := by omega
  let V := {t : ℕ | 1 ≤ t ∧ t = 2 * distinctCount w t}
  have hjV : j ∈ V := ⟨hj.1, hhit⟩
  exact ⟨Nat.sInf_mem ⟨j, hjV⟩, (Nat.sInf_le hjV).trans (Nat.sInf_le (show T ∈ U from ⟨hT, hle⟩))⟩

lemma stop_spec {n : ℕ} (hn : 0 < n) (w : Draw n) :
    (1 ≤ stopTime w ∧ stopTime w = 2 * finalN w) ∧ stopTime w ≤ 2 * n :=
  stop_member_le hn w (by omega) (by have := count_le w (2 * n); omega)

def old {n : ℕ} (w : Draw n) (j : Fin (2 * n)) : Prop :=
  ∃ i : Fin (2 * n), i.val < j.val ∧ w i = w j

lemma old_seen {n : ℕ} (w : Draw n) (j : Fin (2 * n)) :
    old w j ↔ w j ∈ seen w j.val := by
  simp [old, seen, mem_image, mem_firstDraws]

noncomputable def oldSet {n : ℕ} (w : Draw n) (t : ℕ) : Finset (Fin (2 * n)) := by
  classical
  exact (firstDraws n t).filter (old w)

lemma decomposition {n : ℕ} (w : Draw n) {t : ℕ} (ht : t ≤ 2 * n) :
    (oldSet w t).card + distinctCount w t = t := by
  classical
  induction t with
  | zero => simp [oldSet, seen_card, seen, firstDraws]
  | succ t ih =>
    let j : Fin (2 * n) := ⟨t, by omega⟩
    have hpre : firstDraws n (t + 1) = insert j (firstDraws n t) := firstDraws_succ j.isLt
    have hn : j ∉ firstDraws n t := by simp [mem_firstDraws, j]
    have ho : j ∉ oldSet w t := fun h => hn (mem_filter.mp h).1
    specialize ih (by omega)
    rw [seen_card, oldSet, hpre]
    have hs : seen w (t + 1) = insert (w j) (seen w t) := by rw [seen, hpre, image_insert]; rfl
    rw [hs, filter_insert]
    by_cases hj : old w j
    · have hv : w j ∈ seen w t := (old_seen w j).mp hj
      rw [if_pos hj, insert_eq_of_mem hv]
      change (insert j (oldSet w t)).card + (seen w t).card = t + 1
      rw [card_insert_of_notMem ho]
      change (oldSet w t).card + 1 + distinctCount w t = t + 1
      omega
    · have hv : w j ∉ seen w t := fun h => hj ((old_seen w j).mpr h)
      rw [if_neg hj, card_insert_of_notMem hv]
      change (oldSet w t).card + (distinctCount w t + 1) = t + 1
      omega

noncomputable def avg (n : ℕ) (g : Draw n → ℝ) : ℝ :=
  (∑ w, g w) / (n : ℝ) ^ (2 * n)

noncomputable def ind (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

lemma ind_pos {p : Prop} (hp : p) : ind p = 1 := by simp [ind, hp]
lemma ind_neg {p : Prop} (hp : ¬p) : ind p = 0 := by simp [ind, hp]
lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by
  classical
  by_cases hp : p <;> simp [ind, hp]
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by
  classical
  by_cases hp : p <;> simp [ind, hp]

lemma avg_mono {n : ℕ} {f g : Draw n → ℝ} (h : ∀ w, f w ≤ g w) :
    avg n f ≤ avg n g := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum (fun w _ => h w)) (by positivity)

lemma avg_nonneg {n : ℕ} {f : Draw n → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ avg n f := by
  exact div_nonneg (sum_nonneg (fun w _ => h w)) (by positivity)

lemma avg_const {n : ℕ} (hn : 0 < n) (x : ℝ) : avg n (fun _ => x) = x := by
  simp [avg, nsmul_eq_mul, Nat.cast_pow, mul_comm, ne_of_gt (by positivity : 0 < (n : ℝ))]
  
lemma avg_add (n : ℕ) (f g : Draw n → ℝ) :
    avg n (fun w => f w + g w) = avg n f + avg n g := by
  simp [avg, sum_add_distrib, add_div]

lemma avg_sub (n : ℕ) (f g : Draw n → ℝ) :
    avg n (fun w => f w - g w) = avg n f - avg n g := by
  simp [avg, sum_sub_distrib, sub_div]

lemma avg_mul (n : ℕ) (f : Draw n → ℝ) (x : ℝ) :
    avg n (fun w => x * f w) = x * avg n f := by
  simp [avg, ← mul_sum, mul_div_assoc]

lemma avg_sum {ι : Type} (n : ℕ) (s : Finset ι) (g : ι → Draw n → ℝ) :
    avg n (fun w => ∑ i ∈ s, g i w) = ∑ i ∈ s, avg n (g i) := by
  unfold avg
  rw [sum_comm, sum_div]

lemma avg_ind_eq_card {n : ℕ} (P : Draw n → Prop) :
    avg n (fun w => ind (P w)) = (Nat.card {w // P w} : ℝ) / (n : ℝ) ^ (2 * n) := by
  classical
  rw [avg, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [ind]

def fits {n : ℕ} (s : Fin (2 * n) → Finset (Fin n)) : Draw n → Prop :=
  fun w => ∀ i, w i ∈ s i

def fitsEquiv {n : ℕ} (s : Fin (2 * n) → Finset (Fin n)) :
    {w : Draw n // fits s w} ≃ (∀ i, {x : Fin n // x ∈ s i}) where
  toFun w i := ⟨w.1 i, w.2 i⟩
  invFun f := ⟨fun i => (f i).1, fun i => (f i).2⟩
  left_inv _ := rfl
  right_inv _ := funext (fun _ => Subtype.eta _ _)

lemma avg_fits {n : ℕ} (s : Fin (2 * n) → Finset (Fin n)) :
    avg n (fun w => ind (fits s w)) = (∏ i, ((s i).card : ℝ)) / (n : ℝ) ^ (2 * n) := by
  classical
  rw [avg_ind_eq_card, Nat.card_eq_fintype_card, Fintype.card_congr (fitsEquiv s)]
  simp [Fintype.card_pi]

lemma avg_avoid {n t : ℕ} (hn : 0 < n) (ht : t ≤ 2 * n) (S : Finset (Fin n)) :
    avg n (fun w => ind (Disjoint (seen w t) S)) = (1 - (S.card : ℝ) / n) ^ t := by
  classical
  let s (i : Fin (2 * n)) := if i ∈ firstDraws n t then univ \ S else univ
  have he (w : Draw n) : Disjoint (seen w t) S ↔ fits s w := by
    rw [Finset.disjoint_left]
    constructor
    · intro h i
      by_cases hi : i ∈ firstDraws n t
      · simp [s, hi, h (mem_image_of_mem w hi)]
      · simp [s, hi]
    · intro h j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      specialize h i
      simpa [s, hi] using h
  simp_rw [he, avg_fits]
  have hc : ∀ i, ((s i).card : ℝ) =
      if i ∈ firstDraws n t then (n : ℝ) - S.card else n := by
    intro i
    by_cases hi : i ∈ firstDraws n t
    · have hle : S.card ≤ n := by simpa using card_le_univ S
      simp [s, hi, card_sdiff, Nat.cast_sub hle]
    · simp [s, hi]
  have hp : (∏ i : Fin (2 * n), if i ∈ firstDraws n t then (n : ℝ) - S.card else n) =
      ((n : ℝ) - S.card) ^ t * n ^ (2 * n - t) := by
    have hff : (univ : Finset (Fin (2 * n))).filter (· ∈ firstDraws n t) = firstDraws n t := by
      ext i
      simp
    have hfn : ((univ : Finset (Fin (2 * n))).filter (· ∉ firstDraws n t)).card = 2 * n - t := by
      rw [filter_not, hff, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, firstDraws_card ht]
    rw [prod_ite, prod_const, prod_const, hff, firstDraws_card ht, hfn]
  simp_rw [hc]
  rw [hp]
  have hne : (n : ℝ) ≠ 0 := by positivity
  rw [show (1 - (S.card : ℝ) / n) = ((n : ℝ) - S.card) / n by field_simp,
    div_pow, div_eq_div_iff (pow_ne_zero _ hne) (pow_ne_zero _ hne)]
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ht]

def collisionEquiv {n : ℕ} (i j : Fin (2 * n)) (hij : i ≠ j) :
    {w : Draw n // w i = w j} ≃ ({k : Fin (2 * n) // k ≠ j} → Fin n) where
  toFun w k := w.1 k
  invFun f := ⟨fun k => if h : k = j then f ⟨i, hij⟩ else f ⟨k, h⟩, by simp [hij]⟩
  left_inv w := by
    apply Subtype.ext
    funext k
    by_cases hk : k = j
    · subst k
      simp [w.2]
    · simp [hk]
  right_inv f := by
    funext k
    simp [k.2]

lemma avg_collision {n : ℕ} (hn : 0 < n) {i j : Fin (2 * n)} (hij : i ≠ j) :
    avg n (fun w => ind (w i = w j)) = 1 / (n : ℝ) := by
  classical
  rw [avg_ind_eq_card, Nat.card_eq_fintype_card, Fintype.card_congr (collisionEquiv i j hij)]
  have hc : Fintype.card {k : Fin (2 * n) // k ≠ j} = 2 * n - 1 := by
    rw [Fintype.card_subtype]
    simp [Finset.filter_ne', card_erase_of_mem]
  simp only [Fintype.card_fun, Fintype.card_fin, hc, Nat.cast_pow]
  have hne : (n : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff (pow_ne_zero _ hne) hne, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * n), one_mul]

noncomputable def risk {n : ℕ} (w : Draw n) (T : ℕ) : ℝ :=
  ∑ j ∈ firstDraws n T, ∑ i ∈ firstDraws n j.val, (1 / ((j.val : ℝ) + 1)) * ind (w i = w j)

lemma risk_nonneg {n T : ℕ} (w : Draw n) : 0 ≤ risk w T := by
  exact sum_nonneg fun j _ => sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (ind_nonneg _)

lemma risk_avg {n T : ℕ} (hn : 0 < n) (hT : T ≤ 2 * n) :
    avg n (fun w => risk w T) ≤ (T : ℝ) / n := by
  unfold risk
  rw [avg_sum]
  calc
    _ ≤ ∑ _ ∈ firstDraws n T, (1 / (n : ℝ)) := by
      apply sum_le_sum
      intro j hj
      rw [avg_sum]
      have he (i : Fin (2 * n)) (hi : i ∈ firstDraws n j.val) :
          avg n (fun w => (1 / ((j.val : ℝ) + 1)) * ind (w i = w j)) =
            (1 / ((j.val : ℝ) + 1)) * (1 / (n : ℝ)) := by
        rw [avg_mul, avg_collision hn]
        intro h
        subst i
        exact (lt_irrefl _) (mem_firstDraws.mp hi)
      rw [sum_congr rfl he, sum_const, firstDraws_card j.isLt.le, nsmul_eq_mul]
      calc
        _ = ((j.val : ℝ) / (j.val + 1)) * (1 / (n : ℝ)) := by ring
        _ ≤ _ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity)).mpr (by linarith : (j.val : ℝ) ≤ j.val + 1))
            (show 0 ≤ 1 / (n : ℝ) by positivity)
    _ = _ := by rw [sum_const, firstDraws_card hT, nsmul_eq_mul]; ring

lemma risk_at_stop {n T : ℕ} (hn : 0 < n) (w : Draw n) (ht : stopTime w ≤ T) :
    (1 / 2 : ℝ) ≤ risk w T := by
  classical
  let t := stopTime w
  have hs := stop_spec hn w
  have hpos : 0 < (t : ℝ) := by exact_mod_cast hs.1.1
  have hsub : oldSet w t ⊆ firstDraws n T :=
    fun j hj => firstDraws_mono n ht (mem_filter.mp hj).1
  have hterm (j : Fin (2 * n)) (hj : j ∈ oldSet w t) :
      1 / (t : ℝ) ≤ ∑ i ∈ firstDraws n j.val, (1 / ((j.val : ℝ) + 1)) * ind (w i = w j) := by
    obtain ⟨hjt, i, hi, he⟩ := mem_filter.mp hj
    have hb : (j.val : ℝ) + 1 ≤ t := by
      exact_mod_cast Nat.succ_le_of_lt (mem_firstDraws.mp hjt)
    calc
      _ ≤ 1 / ((j.val : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hb
      _ = (1 / ((j.val : ℝ) + 1)) * ind (w i = w j) := by rw [ind_pos he, mul_one]
      _ ≤ _ := by
        apply single_le_sum _ (mem_firstDraws.mpr hi)
        intro k hk
        exact mul_nonneg (by positivity) (ind_nonneg _)
  have hcount := decomposition w hs.2
  have h2 : 2 * (oldSet w t).card = t := by
    change (oldSet w t).card + finalN w = t at hcount
    have ht : t = 2 * finalN w := hs.1.2
    omega
  have h2' : (2 : ℝ) * (oldSet w t).card = t := by exact_mod_cast h2
  calc
    _ = ∑ _ ∈ oldSet w t, 1 / (t : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
      field_simp [hpos.ne']
      linarith
    _ ≤ ∑ j ∈ oldSet w t, ∑ i ∈ firstDraws n j.val,
        (1 / ((j.val : ℝ) + 1)) * ind (w i = w j) := sum_le_sum hterm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => sum_nonneg fun i _ =>
      mul_nonneg (by positivity) (ind_nonneg _))

noncomputable def fracStop {n : ℕ} (w : Draw n) : ℝ := (stopTime w : ℝ) / n

lemma early_bound {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    avg n (fun w => ind (fracStop w < δ)) ≤ 2 * δ := by
  let T := ⌊δ * (n : ℝ)⌋₊
  have hn' : (0 : ℝ) < n := by positivity
  have hT : T ≤ 2 * n := Nat.floor_le_of_le (by push_cast; gcongr)
  have hf : (T : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  calc
    _ ≤ avg n (fun w => 2 * risk w T) := by
      apply avg_mono
      intro w
      by_cases hw : fracStop w < δ
      · rw [ind_pos hw]
        have hst : (stopTime w : ℝ) ≤ δ * n := ((div_lt_iff₀ hn').mp hw).le
        exact (by linarith [risk_at_stop hn w (Nat.le_floor hst)] )
      · rw [ind_neg hw]
        exact mul_nonneg (by norm_num) (risk_nonneg w)
    _ = 2 * avg n (fun w => risk w T) := avg_mul _ _ _
    _ ≤ 2 * δ := by
      gcongr
      exact (risk_avg hn hT).trans ((div_le_iff₀ hn').mpr hf)

noncomputable def q (n t : ℕ) : ℝ := (1 - 1 / (n : ℝ)) ^ t

lemma q_nonneg {n t : ℕ} (hn : 0 < n) : 0 ≤ q n t := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold q
  exact pow_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hn')) _

lemma q_le_one {n t : ℕ} (hn : 0 < n) : q n t ≤ 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold q
  exact pow_le_one₀ (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hn'))
    (sub_le_self _ (by positivity))

noncomputable def unseenInd {n : ℕ} (w : Draw n) (t : ℕ) (i : Fin n) :=
  ind (i ∉ seen w t)

lemma unseen_sum {n t : ℕ} (w : Draw n) :
    ∑ i : Fin n, unseenInd w t i = (n : ℝ) - distinctCount w t := by
  classical
  have he : (univ : Finset (Fin n)).filter (fun i => i ∉ seen w t) = univ \ seen w t := by
    ext i
    simp
  calc
    _ = ∑ _ ∈ (univ : Finset (Fin n)).filter (fun i => i ∉ seen w t), (1 : ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ seen w t <;> simp [unseenInd, ind, hi]
    _ = _ := by
      rw [he, sum_const, card_sdiff_of_subset (subset_univ _), nsmul_eq_mul, mul_one]
      simp [Nat.cast_sub, Fintype.card_fin, count_le w t, ← seen_card]

lemma avg_unseen {n t : ℕ} (hn : 0 < n) (ht : t ≤ 2 * n) (i : Fin n) :
    avg n (fun w => unseenInd w t i) = q n t := by
  simpa [unseenInd, q, Finset.disjoint_singleton_right] using avg_avoid hn ht {i}

lemma avg_unseen_pair {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ 2 * n) (i j : Fin n) :
    avg n (fun w => unseenInd w t i * unseenInd w t j) ≤ q n t ^ 2 + ind (i = j) := by
  classical
  have hn' : 0 < n := by omega
  by_cases hij : i = j
  · subst j
    have he (w : Draw n) : unseenInd w t i * unseenInd w t i = unseenInd w t i := by
      by_cases he : i ∉ seen w t <;> simp [unseenInd, ind, he]
    simp_rw [he]
    rw [avg_unseen hn' ht, ind_pos trivial]
    nlinarith [q_le_one (t := t) hn']
  · have he (w : Draw n) : unseenInd w t i * unseenInd w t j = ind (Disjoint (seen w t) {i, j}) := by
      by_cases hi : i ∈ seen w t <;> by_cases hj : j ∈ seen w t <;>
        simp [unseenInd, ind, hi, hj, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    have hcard : ({i, j} : Finset (Fin n)).card = 2 := by
      rw [card_insert_of_notMem (show i ∉ ({j} : Finset (Fin n)) by simpa using hij), card_singleton]
    simp_rw [he]
    rw [avg_avoid hn' ht, hcard, ind_neg hij, add_zero]
    push_cast
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hbase : 0 ≤ 1 - 2 / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr hn2)
    calc
      _ ≤ ((1 - 1 / (n : ℝ)) ^ 2) ^ t := by
        apply pow_le_pow_left₀ hbase
        have he : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
        rw [he]
        nlinarith only [sq_nonneg (1 / (n : ℝ))]
      _ = _ := by rw [q, ← pow_mul, ← pow_mul, mul_comm 2 t]

noncomputable def fracSeen {n : ℕ} (w : Draw n) (t : ℕ) : ℝ :=
  (distinctCount w t : ℝ) / n

noncomputable def fracUnseen {n : ℕ} (w : Draw n) (t : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, unseenInd w t i

lemma frac_unseen_eq {n t : ℕ} (hn : 0 < n) (w : Draw n) :
    fracUnseen w t = 1 - fracSeen w t := by
  have hne : (n : ℝ) ≠ 0 := by positivity
  rw [fracUnseen, unseen_sum, fracSeen]
  field_simp

lemma avg_frac_unseen {n t : ℕ} (hn : 0 < n) (ht : t ≤ 2 * n) :
    avg n (fun w => fracUnseen w t) = q n t := by
  have hne : (n : ℝ) ≠ 0 := by positivity
  simp_rw [fracUnseen, avg_mul, avg_sum, avg_unseen hn ht]
  simp [sum_const, nsmul_eq_mul, hne]

lemma avg_frac_unseen_sq {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ 2 * n) :
    avg n (fun w => fracUnseen w t ^ 2) ≤ q n t ^ 2 + 1 / n := by
  let a : ℝ := 1 / (n : ℝ)
  have hne : (n : ℝ) ≠ 0 := by positivity
  have he (w : Draw n) :
      fracUnseen w t ^ 2 =
        a ^ 2 * ∑ i : Fin n, ∑ j : Fin n, unseenInd w t i * unseenInd w t j := by
    rw [fracUnseen, mul_pow, pow_two (∑ i : Fin n, unseenInd w t i), sum_mul]
    simp_rw [mul_sum]
    rfl
  have hd (i : Fin n) : (∑ j : Fin n, ind (i = j)) = 1 := by
    classical
    rw [sum_eq_single i]
    · exact ind_pos rfl
    · intro j _ h
      exact ind_neg h.symm
    · simp
  simp_rw [he, avg_mul, avg_sum]
  calc
    _ ≤ a ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (q n t ^ 2 + ind (i = j)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun j _ =>
        avg_unseen_pair hn ht i j) (sq_nonneg a)
    _ = _ := by
      simp only [sum_add_distrib, hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [a]
      field_simp

lemma centered_sq {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ 2 * n) :
    avg n (fun w => (fracSeen w t - (1 - q n t)) ^ 2) ≤ 1 / n := by
  have hn' : 0 < n := by omega
  have he (w : Draw n) : (fracSeen w t - (1 - q n t)) ^ 2 =
      fracUnseen w t ^ 2 - (2 * q n t) * fracUnseen w t + q n t ^ 2 := by
    rw [frac_unseen_eq hn']
    ring
  simp_rw [he]
  rw [avg_add, avg_sub, avg_mul, avg_frac_unseen hn' ht, avg_const hn']
  linarith [avg_frac_unseen_sq hn ht]

open Filter Set

noncomputable def atTime (b : ℝ) (n : ℕ) : ℕ := ⌊b * (n : ℝ)⌋₊

noncomputable def curve (b : ℝ) : ℝ := 1 - Real.exp (-b)

lemma time_bound {b : ℝ} (hb : b ≤ 2) (n : ℕ) : atTime b n ≤ 2 * n :=
  Nat.floor_le_of_le (by push_cast; gcongr)

lemma time_ratio_limit {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => (atTime b n : ℝ) / n) atTop (𝓝 b) :=
  (tendsto_nat_floor_mul_div_atTop hb).comp tendsto_natCast_atTop_atTop

lemma q_at_time_limit {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => q n (atTime b n)) atTop (𝓝 (Real.exp (-b))) := by
  have hA : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-1))) := by
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-1)
  have hB := time_ratio_limit hb
  have hAB := hA.rpow hB (Or.inl (Real.exp_ne_zero _))
  rw [← Real.exp_mul, neg_one_mul] at hAB
  apply hAB.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hbase : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr hn')
  have hne : (n : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast (1 - 1 / (n : ℝ)) n, ← Real.rpow_mul hbase,
    show (n : ℝ) * ((atTime b n : ℝ) / n) = atTime b n by field_simp,
    Real.rpow_natCast, q]

lemma avg_div (n : ℕ) (f : Draw n → ℝ) (z : ℝ) :
    avg n (fun w => f w / z) = avg n f / z := by
  calc
    _ = avg n (fun w => z⁻¹ * f w) := by
      congr 1
      funext w
      rw [div_eq_mul_inv, mul_comm]
    _ = _ := by
      rw [avg_mul, div_eq_mul_inv, mul_comm]

lemma deviation_limit {b ε : ℝ} (hb : 0 ≤ b) (hb2 : b ≤ 2) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => avg n (fun w => ind (ε ≤ |fracSeen w (atTime b n) - curve b|)))
      atTop (𝓝 0) := by
  have hmean : Tendsto (fun n : ℕ => 1 - q n (atTime b n)) atTop (𝓝 (curve b)) :=
    tendsto_const_nhds.sub (q_at_time_limit hb)
  have hclose := (Metric.tendsto_nhds.mp hmean) (ε / 2) (by positivity)
  have hsmall : Tendsto (fun n : ℕ => (1 / (n : ℝ)) / (ε / 2) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const ((ε / 2) ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun n => avg_nonneg fun w => ind_nonneg _) ?_ hsmall
  filter_upwards [eventually_ge_atTop (2 : ℕ), hclose] with n hn hnear
  rw [Real.dist_eq] at hnear
  calc
    _ ≤ avg n (fun w => (fracSeen w (atTime b n) - (1 - q n (atTime b n))) ^ 2 /
        (ε / 2) ^ 2) := by
      apply avg_mono
      intro w
      by_cases hw : ε ≤ |fracSeen w (atTime b n) - curve b|
      · rw [ind_pos hw, le_div_iff₀ (by positivity), one_mul]
        have htri := abs_sub_le (fracSeen w (atTime b n)) (1 - q n (atTime b n)) (curve b)
        have herr : ε / 2 ≤ |fracSeen w (atTime b n) - (1 - q n (atTime b n))| := by linarith
        simpa only [sq_abs] using pow_le_pow_left₀ (show 0 ≤ ε / 2 by positivity) herr 2
      · rw [ind_neg hw]
        positivity
    _ ≤ _ := by
      rw [avg_div]
      exact div_le_div_of_nonneg_right (centered_sq hn (time_bound hb2 n)) (by positivity)

noncomputable def gap (b : ℝ) : ℝ := curve b - b / 2

lemma gap_cont : Continuous gap := by unfold gap curve; fun_prop

lemma gap_one : 0 < gap 1 := by
  have h : (2 : ℝ) < Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
  have hh := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) h
  unfold gap curve
  rw [Real.exp_neg, ← one_div]
  linarith

lemma gap_two : gap 2 < 0 := by
  unfold gap curve
  linarith [Real.exp_pos (-2)]

lemma root_exists : ∃ c : ℝ, 1 < c ∧ c < 2 ∧ gap c = 0 := by
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc' (show (1 : ℝ) ≤ 2 by norm_num)
    gap_cont.continuousOn (show 0 ∈ Icc (gap 2) (gap 1) from ⟨gap_two.le, gap_one.le⟩)
  have hc1 : 1 < c := lt_of_le_of_ne hc.1 (by intro h; rw [← h] at he; exact gap_one.ne' he)
  have hc2 : c < 2 := lt_of_le_of_ne hc.2 (by intro h; rw [h] at he; exact gap_two.ne he)
  exact ⟨c, hc1, hc2, he⟩

lemma gap_chord {x y : ℝ} (hy : 0 < y) (hyx : y < x) : (y / x) * gap x < gap y := by
  have hx := hy.trans hyx
  have ha : 0 < 1 - y / x := sub_pos.mpr ((div_lt_one hx).mpr hyx)
  have hb : 0 < y / x := div_pos hy hx
  have hmul : y / x * x = y := div_mul_cancel₀ _ hx.ne'
  have hz : (1 - y / x) • (0 : ℝ) + (y / x) • (-x) = -y := by
    simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, hmul]
  have hconv := strictConvexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-x))
    (show (0 : ℝ) ≠ -x by linarith) ha hb (show 1 - y / x + y / x = 1 by ring)
  rw [hz, Real.exp_zero] at hconv
  simp only [smul_eq_mul, mul_one] at hconv
  unfold gap curve
  nlinarith only [hconv, hmul]

lemma gap_before {c b : ℝ} (hc : gap c = 0) (hb : 0 < b) (hbc : b < c) :
    0 < gap b := by simpa [hc] using gap_chord hb hbc

lemma gap_after {c b : ℝ} (hc : gap c = 0) (hcpos : 0 < c) (hcb : c < b) :
    gap b < 0 := by
  have h := gap_chord hcpos hcb
  rw [hc] at h
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg (div_pos hcpos (hcpos.trans hcb)).le hn)) h

lemma fracStop_nonneg {n : ℕ} (w : Draw n) : 0 ≤ fracStop w := by
  unfold fracStop
  positivity

lemma fracStop_le_two {n : ℕ} (hn : 0 < n) (w : Draw n) : fracStop w ≤ 2 := by
  rw [fracStop, div_le_iff₀ (by positivity)]
  exact_mod_cast (stop_spec hn w).2

lemma fracStop_eq {n : ℕ} (hn : 0 < n) (w : Draw n) :
    fracStop w = 2 * fracSeen w (stopTime w) := by
  have ht : (stopTime w : ℝ) = 2 * distinctCount w (stopTime w) := by
    exact_mod_cast (stop_spec hn w).1.2
  rw [fracStop, fracSeen, ht, mul_div_assoc]

lemma mid_limit {δ a c : ℝ} (hδ : 0 < δ) (ha : a < c) (hc2 : c ≤ 2) (hc : gap c = 0) :
    Tendsto (fun n : ℕ => avg n (fun w => ind (fracStop w ∈ Icc δ a))) atTop (𝓝 0) := by
  classical
  let Idx := Ioo (0 : ℝ) c
  let U (b : Idx) := Ioo (b : ℝ) ((b : ℝ) / 2 + curve b)
  have hcover : Icc δ a ⊆ ⋃ b : Idx, U b := by
    intro t ht
    have htp := hδ.trans_le ht.1
    have htc := ht.2.trans_lt ha
    have hgt : t < t / 2 + curve t := by
      have := gap_before hc htp htc
      unfold gap at this
      linarith
    let H := {b : ℝ | t < b / 2 + curve b} ∩ Ioo (0 : ℝ) c
    have hcont : Continuous (fun b : ℝ => b / 2 + curve b) := by unfold curve; fun_prop
    have hopen : IsOpen H := (isOpen_lt continuous_const hcont).inter isOpen_Ioo
    have hmem : t ∈ H := ⟨hgt, htp, htc⟩
    obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hmem)
    obtain ⟨b, hlb, hbt⟩ := exists_between hlt
    have hb := hsub (show b ∈ Ioo l u from ⟨hlb, hbt.trans htu⟩)
    exact mem_iUnion.mpr ⟨⟨b, hb.2⟩, hbt, hb.1⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U (fun b => isOpen_Ioo) hcover
  let e (b : Idx) := gap b / 2
  have hpos (b : Idx) : 0 < e b := half_pos (gap_before hc b.2.1 b.2.2)
  have hterm (b : Idx) :
      Tendsto (fun n : ℕ => avg n (fun w => ind (e b ≤ |fracSeen w (atTime b n) - curve b|)))
        atTop (𝓝 0) := deviation_limit b.2.1.le (b.2.2.le.trans hc2) (hpos b)
  have hsum : Tendsto (fun n : ℕ => ∑ b ∈ F,
      avg n (fun w => ind (e b ≤ |fracSeen w (atTime b n) - curve b|))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum F (fun b _ => hterm b)
  refine squeeze_zero' (Eventually.of_forall fun n => avg_nonneg fun w => ind_nonneg _) ?_ hsum
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < n := by omega
  rw [← avg_sum]
  apply avg_mono
  intro w
  by_cases hw : fracStop w ∈ Icc δ a
  · obtain ⟨b, hbF, hbU⟩ := mem_iUnion₂.mp (hF hw)
    have hbU' : (b : ℝ) < fracStop w ∧ fracStop w < (b : ℝ) / 2 + curve b := hbU
    have ht : atTime b n ≤ stopTime w := Nat.floor_le_of_le
      ((lt_div_iff₀ (by positivity)).mp hbU'.1).le
    have hm : fracSeen w (atTime b n) ≤ fracSeen w (stopTime w) := by
      unfold fracSeen
      gcongr
      exact_mod_cast count_mono w ht
    have hstop := fracStop_eq hn' w
    have herr : e b ≤ |fracSeen w (atTime b n) - curve b| := by
      have h := neg_le_abs (fracSeen w (atTime b n) - curve b)
      dsimp [e, gap]
      linarith
    rw [ind_pos hw, ← ind_pos herr]
    apply single_le_sum _ hbF
    intro i _
    exact ind_nonneg _
  · rw [ind_neg hw]
    exact sum_nonneg fun _ _ => ind_nonneg _

lemma late_limit {b c : ℝ} (hcpos : 0 < c) (hcb : c < b) (hb2 : b ≤ 2) (hc : gap c = 0) :
    Tendsto (fun n : ℕ => avg n (fun w => ind (b < fracStop w))) atTop (𝓝 0) := by
  have hb := hcpos.trans hcb
  have hg := gap_after hc hcpos hcb
  unfold gap at hg
  let ε := (b - 2 * curve b) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hratio := time_ratio_limit hb.le
  have hclose : ∀ᶠ n in atTop, b - ε < (atTime b n : ℝ) / n :=
    (tendsto_order.mp hratio).1 _ (by linarith)
  have hεb : 0 < b - ε := by
    have hcurve : 0 ≤ curve b := by
      apply sub_nonneg.mpr
      simpa using Real.exp_le_exp.mpr (show -b ≤ 0 by linarith)
    dsimp [ε]
    linarith
  refine squeeze_zero' (Eventually.of_forall fun n => avg_nonneg fun w => ind_nonneg _) ?_
    (deviation_limit hb.le hb2 hε)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hclose] with n hn hnear
  have hn' : 0 < n := by omega
  apply avg_mono
  intro w
  by_cases hw : b < fracStop w
  · have htpos : 1 ≤ atTime b n := by
      by_contra! hh
      have he : atTime b n = 0 := by omega
      simp [he, not_lt_of_ge hεb.le] at hnear
    have herr : ε ≤ |fracSeen w (atTime b n) - curve b| := by
      by_contra! hh
      have hobs : fracSeen w (atTime b n) - curve b < ε := (abs_lt.mp hh).2
      have hdom : 2 * fracSeen w (atTime b n) ≤ (atTime b n : ℝ) / n := by
        dsimp [ε] at hobs hnear
        linarith
      have hdom' : 2 * distinctCount w (atTime b n) ≤ atTime b n := by
        unfold fracSeen at hdom
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)] at hdom
        exact_mod_cast hdom
      have hstop := (stop_member_le hn' w htpos hdom').2
      have hcast : (stopTime w : ℝ) ≤ atTime b n := by exact_mod_cast hstop
      have hupper : ((atTime b n : ℕ) : ℝ) / n ≤ b :=
        (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
      exact (not_lt_of_ge ((div_le_div_of_nonneg_right hcast (by positivity)).trans hupper)) hw
    rw [ind_pos hw, ind_pos herr]
  · rw [ind_neg hw]
    exact ind_nonneg _

lemma fracStop_avg_limit {c : ℝ} (hcpos : 0 < c) (hc2 : c < 2) (hc : gap c = 0) :
    Tendsto (fun n => avg n (fun w => fracStop w)) atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let a := c - min (η / 4) (c / 2)
  let b := c + min (η / 4) ((2 - c) / 2)
  have ha0 : 0 < a := by dsimp [a]; linarith [min_le_right (η / 4) (c / 2)]
  have hac : a < c := by dsimp [a]; linarith [lt_min (show 0 < η / 4 by positivity) (half_pos hcpos)]
  have hcb : c < b := by dsimp [b]; linarith [lt_min (show 0 < η / 4 by positivity) (half_pos (sub_pos.mpr hc2))]
  have hb2 : b ≤ 2 := by dsimp [b]; linarith [min_le_right (η / 4) ((2 - c) / 2)]
  let δ := min (a / 2) (η / 32)
  have hδ : 0 < δ := lt_min (half_pos ha0) (by positivity)
  have hδ2 : δ ≤ 2 := by have := min_le_left (a / 2) (η / 32); linarith
  have hm := (tendsto_order.mp (mid_limit hδ hac hc2.le hc)).2 (η / 16) (by positivity)
  have hl := (tendsto_order.mp (late_limit hcpos hcb hb2 hc)).2 (η / 16) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hm, hl] with n hn hmid hlate
  have hn' : 0 < n := by omega
  have hearly := early_bound hn' hδ hδ2
  have hηδ : δ ≤ η / 32 := min_le_right _ _
  have haη : c - η / 4 ≤ a := by dsimp [a]; linarith [min_le_left (η / 4) (c / 2)]
  have hbη : b ≤ c + η / 4 := by dsimp [b]; linarith [min_le_left (η / 4) ((2 - c) / 2)]
  have hpt (w : Draw n) : |fracStop w - c| ≤ η / 4 +
      2 * (ind (fracStop w < δ) + ind (fracStop w ∈ Icc δ a) + ind (b < fracStop w)) := by
    have hle : |fracStop w - c| ≤ 2 := abs_le.mpr
      ⟨by linarith [fracStop_nonneg w], by linarith [fracStop_le_two hn' w]⟩
    by_cases h₁ : fracStop w < δ
    · rw [ind_pos h₁]
      linarith [ind_nonneg (fracStop w ∈ Icc δ a), ind_nonneg (b < fracStop w)]
    by_cases h₂ : fracStop w ∈ Icc δ a
    · rw [ind_pos h₂]
      linarith [ind_nonneg (fracStop w < δ), ind_nonneg (b < fracStop w)]
    by_cases h₃ : b < fracStop w
    · rw [ind_pos h₃]
      linarith [ind_nonneg (fracStop w < δ), ind_nonneg (fracStop w ∈ Icc δ a)]
    have hat : a < fracStop w := by
      by_contra! h
      exact h₂ ⟨le_of_not_gt h₁, h⟩
    have hsmall : |fracStop w - c| ≤ η / 4 := abs_le.mpr
      ⟨by linarith, by linarith [le_of_not_gt h₃]⟩
    rw [ind_neg h₁, ind_neg h₂, ind_neg h₃, zero_add, zero_add, mul_zero, add_zero]
    exact hsmall
  have hh := avg_mono hpt
  rw [avg_add, avg_const hn', avg_mul, avg_add, avg_add] at hh
  rw [Real.dist_eq, ← avg_const hn' c, ← avg_sub]
  have habs : |avg n (fun w => fracStop w - c)| ≤ avg n (fun w => |fracStop w - c|) := by
    rw [avg, avg, abs_div, abs_of_nonneg (show 0 ≤ (n : ℝ) ^ (2 * n) by positivity)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
  linarith

end OMA.X_mo_456826

open OMA.X_mo_456826 OMA.S_mo_456826 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_456826.main := by
  obtain ⟨c, hc1, hc2, hc⟩ := root_exists
  have hc0 : 0 < c := by linarith
  refine ⟨c, hc0, ?_, ?_⟩
  · have he : curve c = c / 2 := sub_eq_zero.mp hc
    exact he
  · have ht := (fracStop_avg_limit hc0 hc2 hc).div_const 2
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < n := by omega
    have he (w : Draw n) : fracStop w = (2 : ℝ) * ((finalN w : ℝ) / n) :=
      fracStop_eq hn' w
    simp_rw [he, avg_mul, avg_div]
    rw [mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]
    rfl
